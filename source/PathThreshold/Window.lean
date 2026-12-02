import PathThreshold.Model

namespace PathThreshold

def nearSites (w x : Nat) := (List.range w).filter (fun i => decide (dist i x ≤ 1))
def farSites (k w x : Nat) :=
  (List.range w).filter (fun i => decide (2 ≤ dist i x ∧ dist i x ≤ k))
def countPrefix (r : Nat → Nat) (k w x p : Nat) :=
  ((farSites k w x).take p).countP (fun i => decide (dist i x ≤ r i))
def need (k w x : Nat) := k - (nearSites w x).length
def solid (k w : Nat) (cut : Bool) := if cut then k else w
def target (w x : Nat) (cut : Bool) : Bool :=
  if cut then x==3 || x==5 else decide (x<w)
def endpoint (w e : Nat) (cut : Bool) : Bool :=
  e==0 || (!cut && e+1==w)

/-- Necessary conditions on a finite observation window. Zero denotes a missing site. -/
structure Window (k w : Nat) (cut : Bool) where
  r : Nat → Nat
  upper : ∀ i, i<w → r i ≤ k
  pos : ∀ i, i<solid k w cut → 0<r i
  packed : ∀ i j, i<j → j<w → 0<r i → r i=r j → i+r i<j
  endColor : ∀ e c, endpoint w e cut → 0<c → c≤k →
    ∃ i ∈ (List.range w).filter (fun i => decide (dist i e ≤ c)), r i=c
  depth : ∀ x, target w x cut → need k w x ≤ countPrefix r k w x (farSites k w x).length

theorem project {n k w : Nat} {cut : Bool} (h : Admits n k k)
    (hp : solid k w cut ≤ n)
    (ht : ∀ x, target w x cut → x<n ∧ (n≤w ∨ x+k<w))
    (he : ∀ e, endpoint w e cut → e<n ∧ (e=0 ∨ e+1=n) ∧ (n≤w ∨ e+k<w)) :
    Nonempty (Window k w cut) := by
  obtain ⟨f,g,v⟩ := h
  let r := fun i => if i<n then f i else 0
  have inside {i x} (hi : i<n) (hd : dist i x ≤ f i) (hw : n≤w ∨ x+k<w) : i<w := by
    have top : f i ≤ k := (v.1 ⟨i,hi⟩).2.1
    unfold dist at hd
    omega
  refine ⟨⟨r, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i _
    by_cases hi : i<n
    · simpa [r,hi] using (v.1 ⟨i,hi⟩).2.1
    · simp [r,hi]
  · intro i hi
    have ii := Nat.lt_of_lt_of_le hi hp
    simpa [r,ii] using (v.1 ⟨i,ii⟩).1
  · intro i j ij _ hpos eq
    have ii : i<n := by by_cases h' : i<n <;> simp_all [r]
    have jj : j<n := by by_cases h' : j<n <;> simp_all [r]
    simp only [r,if_pos ii,if_pos jj] at eq ⊢
    exact v.2.1 ⟨i,ii⟩ ⟨j,jj⟩ ij eq
  · intro e c eok cpos ck
    obtain ⟨en,ep,ew⟩ := he e eok
    obtain ⟨i,hi,eq⟩ := endpoint_color v en ep cpos ck
    simp only [heard,List.mem_filter,List.mem_range,decide_eq_true_eq] at hi
    have iw := inside hi.1 hi.2.2 ew
    exact ⟨i,by simp [iw,← eq,hi.2.2],by simpa [r,hi.1] using eq⟩
  · intro x hx
    obtain ⟨xn,xw⟩ := ht x hx
    let far := (farSites k w x).filter (fun i => decide (dist i x ≤ r i))
    have sub : heard n f x ⊆ nearSites w x ++ far := by
      intro i hi
      simp only [heard,List.mem_filter,List.mem_range,decide_eq_true_eq] at hi
      have iw := inside hi.1 hi.2.2 xw
      have fk : f i ≤ k := (v.1 ⟨i,hi.1⟩).2.1
      by_cases d : dist i x ≤ 1
      · exact List.mem_append_left _ (by simp [nearSites,iw,d])
      · apply List.mem_append_right
        simp [far,farSites,iw,r,hi.1,hi.2.2,show 2≤dist i x by omega,
          show dist i x ≤ k by omega]
    have s := subset_length (List.Pairwise.filter _ List.nodup_range) sub
    have d := coverage_count v xn
    simp only [List.length_append] at s
    change (heard n f x).length ≤ (nearSites w x).length + far.length at s
    simp only [countPrefix,List.take_length,List.countP_eq_length_filter,need]
    change k - (nearSites w x).length ≤ far.length
    omega

theorem full_window {n k} (hn : 0<n) (h : Admits n k k) : Nonempty (Window k n false) := by
  apply project h (by simp [solid])
  · intro x hx; exact ⟨by simpa [target] using hx,Or.inl (Nat.le_refl _)⟩
  · intro e he
    simp [endpoint] at he
    exact ⟨by omega,he,Or.inl (Nat.le_refl _)⟩

theorem twelve_window {n} (hn : 12≤n) (h : Admits n 12 12) : Nonempty (Window 12 18 true) := by
  apply project h (by simpa [solid] using hn)
  · intro x hx; simp [target] at hx; exact ⟨by omega,Or.inr (by omega)⟩
  · intro e he; simp [endpoint] at he; subst e; exact ⟨by omega,Or.inl rfl,Or.inr (by decide)⟩

end PathThreshold
