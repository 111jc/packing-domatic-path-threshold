import PathThreshold.Window

namespace PathThreshold

inductive Atom where
  | col (i c : Nat)
  | reaches (x i : Nat)
  | prefixCount (x p t : Nat)
  deriving Inhabited, Repr

def Atom.eval (v : Window k w cut) : Atom → Prop
  | .col i c => v.r i=c
  | .reaches x i => dist i x ≤ v.r i
  | .prefixCount x p t => t ≤ countPrefix v.r k w x p

abbrev Lit := Atom × Bool

/-- A clause as a curried contradiction from the complements of its literals. -/
def Denial (val : Atom → Prop) : List Lit → Prop
  | [] => False
  | (a,true)::l => (¬val a) → Denial val l
  | (a,false)::l => val a → Denial val l

def positive (L : List Nat) (f : Nat → Atom) := L.map (fun i => (f i,true))
private theorem denyPositive (v : Atom → Prop) (L : List Nat) (f : Nat → Atom)
    (h : ∃ i ∈ L, v (f i)) : Denial v (positive L f) := by
  induction L with
  | nil => simp at h
  | cons a l ih =>
    intro no
    obtain ⟨i,hi,hv⟩ := h
    rcases List.mem_cons.mp hi with e | m
    · subst i; exact (no hv).elim
    · exact ih ⟨_,m,hv⟩

inductive Rule where
  | row (i : Nat)
  | diff (i a b : Nat)
  | pack (i j c : Nat)
  | edge (e c : Nat)
  | link (x i : Nat)
  | enough (x : Nat)
  | short (x p t : Nat)
  | stepG (x p t : Nat)
  | stepS (x p t : Nat)
  deriving Inhabited

def site (k w x p : Nat) := (farSites k w x)[p-1]?.getD 0
def Rule.lits (k w : Nat) : Rule → List Lit
  | .row i => positive ((List.range k).map Nat.succ) (.col i)
  | .diff i a b => [(.col i a,false),(.col i b,false)]
  | .pack i j c => [(.col i c,false),(.col j c,false)]
  | .edge e c => positive ((List.range w).filter (fun i => decide (dist i e ≤ c))) (fun i => .col i c)
  | .link x i => (.reaches x i,false)::positive
      ((List.range (k+1)).filter (fun c => decide (dist i x ≤ c))) (.col i)
  | .enough x => [(.prefixCount x (farSites k w x).length (need k w x),true)]
  | .short x p t => [(.prefixCount x p t,false)]
  | .stepG x p t => [(.prefixCount x p t,false),(.prefixCount x (p-1) t,true),
      (.reaches x (site k w x p),true)]
  | .stepS x p t => [(.prefixCount x p t,false),(.prefixCount x (p-1) t,true),
      (.prefixCount x (p-1) (t-1),true)]

def Rule.ok (k w : Nat) (cut : Bool) : Rule → Bool
  | .row i => decide (i<solid k w cut ∧ i<w)
  | .diff _ a b => decide (a≠b)
  | .pack i j c => decide (i<j ∧ j<w ∧ j≤i+c ∧ 0<c)
  | .edge e c => endpoint w e cut && decide (0<c ∧ c≤k)
  | .link _ i => decide (i<w)
  | .enough x => target w x cut
  | .short _ p t => decide (p<t)
  | .stepG x p _ | .stepS x p _ => decide (0<p ∧ p≤(farSites k w x).length)

private theorem prefix_step (v : Window k w cut) {x p} (hp : 0<p) (hw : p≤(farSites k w x).length) :
    countPrefix v.r k w x p = countPrefix v.r k w x (p-1) +
      (if dist (site k w x p) x ≤ v.r (site k w x p) then 1 else 0) := by
  cases p with
  | zero => omega
  | succ p =>
    have hh : p < (farSites k w x).length := by omega
    simp only [countPrefix,Nat.succ_sub_one,List.take_succ_eq_append_getElem hh,List.countP_append,
      List.countP_cons,List.countP_nil,site,List.getElem?_eq_getElem hh,Option.getD_some]
    split <;> simp_all

theorem rule_sound (v : Window k w cut) (rule : Rule) (h : rule.ok k w cut = true) :
    Denial (Atom.eval v) (rule.lits k w) := by
  cases rule with
  | row i =>
    simp [Rule.ok] at h
    apply denyPositive
    have lo := v.pos _ h.1
    have hi := v.upper _ h.2
    exact ⟨v.r i,List.mem_map.mpr ⟨v.r i-1,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  | diff i a b =>
    simp [Rule.ok] at h
    intro ha hb
    exact h (ha.symm.trans hb)
  | pack i j c =>
    simp [Rule.ok] at h
    intro hi hj
    change v.r i = c at hi
    change v.r j = c at hj
    have := v.packed _ _ h.1 h.2.1 (by omega) (hi.trans hj.symm)
    omega
  | edge e c =>
    simp [Rule.ok] at h
    exact denyPositive _ _ _ (v.endColor _ _ h.1 h.2.1 h.2.2)
  | link x i =>
    simp [Rule.ok] at h
    intro reach
    change dist i x ≤ v.r i at reach
    apply denyPositive
    exact ⟨v.r i,by simp [reach,show v.r i < k+1 by have := v.upper _ h; omega],rfl⟩
  | enough x => exact fun no => no (v.depth x h)
  | short x p t =>
    simp [Rule.ok] at h
    intro yes
    change t ≤ ((farSites k w x).take p).countP _ at yes
    have l := List.countP_le_length (p := fun i => decide (dist i x ≤ v.r i)) (l := (farSites k w x).take p)
    simp only [List.length_take] at l
    omega
  | stepG x p t =>
    simp [Rule.ok] at h
    intro yes no absent
    change t ≤ countPrefix v.r k w x p at yes
    change ¬t ≤ countPrefix v.r k w x (p-1) at no
    change ¬dist (site k w x p) x ≤ v.r (site k w x p) at absent
    rw [prefix_step v h.1 h.2,if_neg absent,Nat.add_zero] at yes
    exact no yes
  | stepS x p t =>
    simp [Rule.ok] at h
    intro yes before smaller
    change t ≤ countPrefix v.r k w x p at yes
    change ¬t-1 ≤ countPrefix v.r k w x (p-1) at smaller
    rw [prefix_step v h.1 h.2] at yes
    split at yes <;> omega

end PathThreshold
