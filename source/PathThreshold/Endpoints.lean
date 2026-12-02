import PathThreshold.Model

namespace PathThreshold

/-- Each small radius at the right endpoint contributes a transmitter outside
    the left endpoint's transmitter set. -/
theorem two_end_count {n k a : Nat} (ha : a≤k) (hs : 2*a+1<n)
    (h : Admits n k k) : k+a≤n := by
  obtain ⟨r,g,v⟩ := h
  let left := heard n r 0
  let right := (heard n r (n-1)).filter (fun i => decide (r i≤a))
  have lc : k ≤ left.length := coverage_count v (by omega)
  have sub : List.range a ⊆ right.map (fun i => r i-1) := by
    intro c hc
    have ca := List.mem_range.mp hc
    obtain ⟨i,hi,eq⟩ := endpoint_color v (e:=n-1) (c:=c+1) (by omega)
      (Or.inr (by omega)) (by omega) (by omega)
    exact List.mem_map.mpr ⟨i, by simp [right,hi,eq,show c+1≤a by omega],by omega⟩
  have rc := subset_length List.nodup_range sub
  simp only [List.length_range,List.length_map] at rc
  have nd : (left++right).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.filter _ List.nodup_range,
      List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range),?_⟩
    intro i hi j hj eq
    subst j
    simp only [left,right,heard,List.mem_filter,List.mem_range,decide_eq_true_eq, dist] at hi hj
    omega
  have incl : left++right ⊆ List.range n := by
    intro i hi
    rcases List.mem_append.mp hi with l | r'
    · exact (List.mem_filter.mp l).1
    · exact (List.mem_filter.mp (List.mem_filter.mp r').1).1
  have all := subset_length nd incl
  simp only [List.length_append,List.length_range] at all
  omega

theorem order_bound {n k : Nat} (hk : k≤n) (h : Admits n k k) : 2*k ≤ n+3 := by
  by_cases done : 2*k≤n+3
  · exact done
  · have := two_end_count (a:=n-k+1) (by omega) (by omega) h
    omega

end PathThreshold
