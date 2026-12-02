import Std

namespace PathThreshold

def dist (i j : Nat) := i - j + (j - i)

private instance existsFin (p : Fin n → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (∃ (i : Nat) (h : i<n), p ⟨i,h⟩)
    ⟨fun ⟨i,h,y⟩ => ⟨⟨i,h⟩,y⟩, fun ⟨⟨i,h⟩,y⟩ => ⟨i,h,y⟩⟩

/-- Path vertices are 0,...,n-1. The two labels are the radius and the part. -/
def Valid (n k t : Nat) (r g : Nat → Nat) : Prop :=
  (∀ i : Fin n, 0 < r i ∧ r i ≤ t ∧ g i < k) ∧
  (∀ i j : Fin n, i.val < j.val → r i = r j → i.val + r i < j.val) ∧
  (∀ x : Fin n, ∀ b : Fin k, ∃ i : Fin n, g i = b.val ∧ dist i x ≤ r i)

instance (n k t : Nat) (r g : Nat → Nat) : Decidable (Valid n k t r g) := by
  unfold Valid; infer_instance

def Admits (n k t : Nat) := ∃ r g, Valid n k t r g

theorem palette_mono {n k s t} (h : Admits n k s) (ht : s ≤ t) : Admits n k t := by
  obtain ⟨r,g,hv,hp,hc⟩ := h
  exact ⟨r,g,fun i => ⟨(hv i).1, Nat.le_trans (hv i).2.1 ht,(hv i).2.2⟩,hp,hc⟩

theorem subset_length {a b : List Nat} (ha : a.Nodup) (h : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    have xb := h (List.mem_cons_self ..)
    have sub : xs ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).2 (h (List.mem_cons_of_mem _ hy))
    have hh := ih hn sub
    have he := List.length_erase_of_mem xb
    have hb : 0 < b.length := List.length_pos_of_mem xb
    simp only [List.length_cons]
    omega

private theorem nodup_image {l : List Nat} {f : Nat → Nat} (hn : l.Nodup)
    (hi : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hxs (fun i a j b => hi i (by simp [a]) j (by simp [b]))⟩
    rintro ⟨y,hy,eq⟩
    have e := hi y (by simp [hy]) x (by simp) eq
    exact hx (e ▸ hy)

def heard (w : Nat) (r : Nat → Nat) (x : Nat) :=
  (List.range w).filter (fun i => decide (0 < r i ∧ dist i x ≤ r i))

/-- All k classes occur among any target's broadcasters. -/
theorem coverage_count {n k t} {r g} (v : Valid n k t r g) {x} (hx : x < n) :
    k ≤ (heard n r x).length := by
  have h : List.range k ⊆ (heard n r x).map g := by
    intro b hb
    obtain ⟨i,hi,hd⟩ := v.2.2 ⟨x,hx⟩ ⟨b,List.mem_range.mp hb⟩
    exact List.mem_map.mpr ⟨i,by simp [heard, i.isLt, (v.1 i).1, hd],hi⟩
  simpa using subset_length List.nodup_range h

private theorem endpoint_nodup {n k t} {r g} (v : Valid n k t r g)
    {e} (he : e = 0 ∨ e+1=n) : ((heard n r e).map r).Nodup := by
  apply nodup_image (List.Pairwise.filter _ List.nodup_range)
  intro i hi j hj hr
  simp only [heard, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hj
  have ord (a b : Nat) (ha : a<n) (hb : b<n) (ab : a<b) (eq : r a=r b) : a+r a<b :=
    v.2.1 ⟨a,ha⟩ ⟨b,hb⟩ ab eq
  by_cases h : i<j
  · have := ord _ _ hi.1 hj.1 h hr
    unfold dist at hi hj
    rcases he with h | h <;> omega
  · by_cases h' : j<i
    · have := ord _ _ hj.1 hi.1 h' hr.symm
      unfold dist at hi hj
      rcases he with h | h <;> omega
    · omega

private def palette (t : Nat) := (List.range t).map Nat.succ

private theorem mem_palette {c t} : c ∈ palette t ↔ 0<c ∧ c≤t := by
  simp only [palette, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩; omega
  · rintro ⟨hc,ht⟩; exact ⟨c-1,by omega,by omega⟩

private theorem endpoint_subset {n k t} {r g} (v : Valid n k t r g) (e : Nat) :
    (heard n r e).map r ⊆ palette t := by
  intro c h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  simp only [heard, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  exact mem_palette.mpr ⟨hi.2.1,(v.1 ⟨i,hi.1⟩).2.1⟩

theorem endpoint_lower {n k t} (hn : 0<n) (h : Admits n k t) : k ≤ t := by
  obtain ⟨r,g,v⟩ := h
  have h1 := coverage_count v (x:=0) hn
  have h2 := subset_length (endpoint_nodup v (Or.inl rfl : 0=0 ∨ 0+1=n)) (endpoint_subset v 0)
  simp [palette] at h2
  omega

theorem endpoint_color {n k} {r g} (v : Valid n k k r g) {e c}
    (hn : e<n) (he : e=0 ∨ e+1=n) (hc : 0<c) (hk : c≤k) :
    ∃ i ∈ heard n r e, r i = c := by
  by_cases yes : c ∈ (heard n r e).map r
  · exact List.mem_map.mp yes
  · have sub : (heard n r e).map r ⊆ (palette k).erase c := by
      intro a ha
      have ne : a ≠ c := fun eq => yes (eq ▸ ha)
      exact (List.mem_erase_of_ne ne).2 (endpoint_subset v e ha)
    have first := coverage_count v hn
    have second := subset_length (endpoint_nodup v he) sub
    rw [List.length_map, List.length_erase_of_mem (mem_palette.mpr ⟨hc,hk⟩)] at second
    simp [palette] at second
    omega

end PathThreshold
