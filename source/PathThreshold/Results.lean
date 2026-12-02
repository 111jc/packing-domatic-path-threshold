import PathThreshold.K4
import PathThreshold.K5
import PathThreshold.K6
import PathThreshold.K7
import PathThreshold.K8
import PathThreshold.K9
import PathThreshold.K10
import PathThreshold.K11
import PathThreshold.K12
import PathThreshold.Witnesses

namespace PathThreshold

/-- Exact least palette, formulated without an arbitrary value on infeasible inputs. -/
def MinimumPalette (n k t : Nat) := Admits n k t ∧ ∀ s, Admits n k s → t ≤ s

/-- Every path in the question's range requires a palette strictly larger than k. -/
def AlwaysMore (k : Nat) := ∀ n, k ≤ n → ∀ t, Admits n k t → k < t

def firstOrder : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 8
  | 6 => 10
  | 7 => 12
  | 8 => 14
  | 9 => 27
  | 10 => 32
  | 11 => 35
  | _ => 0

private theorem least1 {n : Nat} (h : 1≤n) (_a : Admits n 1 1) : 1≤n := by
  exact h

private theorem least2 {n : Nat} (h : 2≤n) (_a : Admits n 2 2) : 2≤n := by
  exact h

private theorem least3 {n : Nat} (h : 3≤n) (_a : Admits n 3 3) : 3≤n := by
  exact h

private theorem least4 {n : Nat} (h : 4≤n) (a : Admits n 4 4) : 5≤n := by
  by_cases good : 5≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=4 := by omega
    rcases cases with rfl
    · exact (no4_4 v).elim

private theorem least5 {n : Nat} (h : 5≤n) (a : Admits n 5 5) : 8≤n := by
  by_cases good : 8≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=5 ∨ n=6 ∨ n=7 := by omega
    rcases cases with rfl | rfl | rfl
    · exact (no5_5 v).elim
    · exact (no5_6 v).elim
    · exact (no5_7 v).elim

private theorem least6 {n : Nat} (h : 6≤n) (a : Admits n 6 6) : 10≤n := by
  by_cases good : 10≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact (no6_6 v).elim
    · exact (no6_7 v).elim
    · exact (no6_8 v).elim
    · exact (no6_9 v).elim

private theorem least7 {n : Nat} (h : 7≤n) (a : Admits n 7 7) : 12≤n := by
  by_cases good : 12≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact (no7_7 v).elim
    · exact (no7_8 v).elim
    · exact (no7_9 v).elim
    · exact (no7_10 v).elim
    · exact (no7_11 v).elim

private theorem least8 {n : Nat} (h : 8≤n) (a : Admits n 8 8) : 14≤n := by
  by_cases good : 14≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (no8_8 v).elim
    · exact (no8_9 v).elim
    · exact (no8_10 v).elim
    · exact (no8_11 v).elim
    · exact (no8_12 v).elim
    · exact (no8_13 v).elim

private theorem least9 {n : Nat} (h : 9≤n) (a : Admits n 9 9) : 27≤n := by
  by_cases good : 27≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 ∨ n=26 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (no9_9 v).elim
    · exact (no9_10 v).elim
    · exact (no9_11 v).elim
    · exact (no9_12 v).elim
    · exact (no9_13 v).elim
    · exact (no9_14 v).elim
    · exact (no9_15 v).elim
    · exact (no9_16 v).elim
    · exact (no9_17 v).elim
    · exact (no9_18 v).elim
    · exact (no9_19 v).elim
    · exact (no9_20 v).elim
    · exact (no9_21 v).elim
    · exact (no9_22 v).elim
    · exact (no9_23 v).elim
    · exact (no9_24 v).elim
    · exact (no9_25 v).elim
    · exact (no9_26 v).elim

private theorem least10 {n : Nat} (h : 10≤n) (a : Admits n 10 10) : 32≤n := by
  by_cases good : 32≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (no10_10 v).elim
    · exact (no10_11 v).elim
    · exact (no10_12 v).elim
    · exact (no10_13 v).elim
    · exact (no10_14 v).elim
    · exact (no10_15 v).elim
    · exact (no10_16 v).elim
    · exact (no10_17 v).elim
    · exact (no10_18 v).elim
    · exact (no10_19 v).elim
    · exact (no10_20 v).elim
    · exact (no10_21 v).elim
    · exact (no10_22 v).elim
    · exact (no10_23 v).elim
    · exact (no10_24 v).elim
    · exact (no10_25 v).elim
    · exact (no10_26 v).elim
    · exact (no10_27 v).elim
    · exact (no10_28 v).elim
    · exact (no10_29 v).elim
    · exact (no10_30 v).elim
    · exact (no10_31 v).elim

private theorem least11 {n : Nat} (h : 11≤n) (a : Admits n 11 11) : 35≤n := by
  by_cases good : 35≤n
  · exact good
  · obtain ⟨v⟩ := full_window (by omega) a
    have cases : n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 ∨ n=32 ∨ n=33 ∨ n=34 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (no11_11 v).elim
    · exact (no11_12 v).elim
    · exact (no11_13 v).elim
    · exact (no11_14 v).elim
    · exact (no11_15 v).elim
    · exact (no11_16 v).elim
    · exact (no11_17 v).elim
    · exact (no11_18 v).elim
    · exact (no11_19 v).elim
    · exact (no11_20 v).elim
    · exact (no11_21 v).elim
    · exact (no11_22 v).elim
    · exact (no11_23 v).elim
    · exact (no11_24 v).elim
    · exact (no11_25 v).elim
    · exact (no11_26 v).elim
    · exact (no11_27 v).elim
    · exact (no11_28 v).elim
    · exact (no11_29 v).elim
    · exact (no11_30 v).elim
    · exact (no11_31 v).elim
    · exact (no11_32 v).elim
    · exact (no11_33 v).elim
    · exact (no11_34 v).elim

/-- Exact first orders for all positive subcritical class counts. -/
theorem first_orders {k : Nat} (hp : 0<k) (hb : k<12) :
    k≤firstOrder k ∧ MinimumPalette (firstOrder k) k k ∧
    ∀ n, k≤n → Admits n k k → firstOrder k≤n := by
  have cases : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, ⟨yes1, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least1⟩
  · exact ⟨by decide, ⟨yes2, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least2⟩
  · exact ⟨by decide, ⟨yes3, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least3⟩
  · exact ⟨by decide, ⟨yes4, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least4⟩
  · exact ⟨by decide, ⟨yes5, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least5⟩
  · exact ⟨by decide, ⟨yes6, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least6⟩
  · exact ⟨by decide, ⟨yes7, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least7⟩
  · exact ⟨by decide, ⟨yes8, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least8⟩
  · exact ⟨by decide, ⟨yes9, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least9⟩
  · exact ⟨by decide, ⟨yes10, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least10⟩
  · exact ⟨by decide, ⟨yes11, fun _ a => endpoint_lower (by decide) a⟩, fun _ => least11⟩

/-- This uses only the first 18 (possibly padded) sites, at every order n ≥ 12. -/
theorem twelve_obstruction : AlwaysMore 12 := by
  intro n hn t a
  by_cases le : t≤12
  · obtain ⟨v⟩ := twelve_window hn (palette_mono a le)
    exact (no12_18 v).elim
  · omega

/-- The least positive class count in Problem 1 of Brešar, Ferme and Hu. -/
theorem first_jump : AlwaysMore 12 ∧ ∀ k, 0<k → AlwaysMore k → 12≤k := by
  refine ⟨twelve_obstruction, ?_⟩
  intro k hp hm
  by_cases h : k<12
  · obtain ⟨hk,⟨a,_⟩,_⟩ := first_orders hp h
    have := hm _ hk _ a
    omega
  · omega

end PathThreshold
