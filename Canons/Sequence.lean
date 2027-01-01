import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The sequence `seq n`: closed form and recurrence

`count n j = ∑ k, C(j + k + 1 - n k, k + 1)`, the subtraction being truncated at 0, and
`seq n j` is its class modulo 2. This is the coefficient of `x ^ j` in
`∑ k, x ^ (n k) / (1 - x) ^ (k + 2)`. We prove here the recurrence
`seq n (j + 1) = seq n j + 1 + seq n (j + 1 - n)` (the last term absent if `j + 1 < n`), which
is that of the greedy algorithm: see `Greedy`.
-/

namespace Canons

open Finset

/-- Closed form, in `ℕ`. The terms `k > j` are zero (`count_eq_sum`). -/
def count (n j : ℕ) : ℕ := ∑ k ∈ range (j + 1), (j + k + 1 - n * k).choose (k + 1)

/-- The 0-1 sequence that encodes the entries of the canon with pattern `{0, 1, n}` (`Greedy`). -/
def seq (n j : ℕ) : ZMod 2 := count n j

variable {n : ℕ}

theorem term_eq_zero (hn : 2 ≤ n) {j k : ℕ} (hk : j < k) :
    (j + k + 1 - n * k).choose (k + 1) = 0 := by
  apply Nat.choose_eq_zero_of_lt
  have : 2 * k ≤ n * k := Nat.mul_le_mul_right k hn
  omega

theorem count_eq_sum (hn : 2 ≤ n) {j K : ℕ} (hK : j + 1 ≤ K) :
    count n j = ∑ k ∈ range K, (j + k + 1 - n * k).choose (k + 1) :=
  sum_subset (range_subset_range.mpr hK) fun k _ hk =>
    term_eq_zero hn (by simpa using hk)

theorem count_zero : count n 0 = 1 := by simp [count]

theorem count_succ (hn : 2 ≤ n) (j : ℕ) :
    count n (j + 1) = count n j + 1 + if n ≤ j + 1 then count n (j + 1 - n) else 0 := by
  have hP : ∀ k, (j + 1 + k + 1 - n * k).choose (k + 1) =
      (j + k + 1 - n * k).choose (k + 1) + (j + k + 1 - n * k).choose k := by
    intro k
    rcases Nat.lt_or_ge (j + k + 1) (n * k) with h | h
    · have h1 : j + 1 + k + 1 - n * k = 0 := by omega
      have h2 : j + k + 1 - n * k = 0 := by omega
      rw [h1, h2]
      cases k with
      | zero => simp at h
      | succ k => simp
    · have h1 : j + 1 + k + 1 - n * k = (j + k + 1 - n * k) + 1 := by omega
      rw [h1, Nat.choose_succ_succ, add_comm]
  have hS : ∑ k ∈ range (j + 1 + 1), (j + k + 1 - n * k).choose k =
      1 + if n ≤ j + 1 then count n (j + 1 - n) else 0 := by
    rw [sum_range_succ', add_comm 1]
    congr 1
    · simp only [Nat.mul_succ]
      split_ifs with h
      · rw [count_eq_sum hn (by omega : j + 1 - n + 1 ≤ j + 1)]
        refine sum_congr rfl fun k _ => ?_
        congr 1
        omega
      · refine sum_eq_zero fun k _ => ?_
        have : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
        rw [show j + (k + 1) + 1 - (n * k + n) = 0 by omega]
        simp
  rw [count, sum_congr rfl fun k _ => hP k, sum_add_distrib,
    ← count_eq_sum hn (by omega : j + 1 ≤ j + 1 + 1), hS, add_assoc]

theorem seq_zero : seq n 0 = 1 := by simp [seq, count_zero]

theorem seq_succ (hn : 2 ≤ n) (j : ℕ) :
    seq n (j + 1) = seq n j + 1 + if n ≤ j + 1 then seq n (j + 1 - n) else 0 := by
  simp only [seq, count_succ hn j]
  split_ifs <;> simp

theorem seq_succ_of_lt (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 < n) :
    seq n (j + 1) = seq n j + 1 := by
  rw [seq_succ hn, ite_eq_right (by omega), add_zero]

theorem seq_add_self (hn : 2 ≤ n) (j : ℕ) :
    seq n (j + n) = seq n (j + n - 1) + 1 + seq n j := by
  have h := seq_succ hn (j + n - 1)
  rwa [show j + n - 1 + 1 = j + n by omega, ite_eq_left (by omega), Nat.add_sub_cancel] at h

/-- In `ZMod 2`, what is not 1 is 0. -/
theorem eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  revert x; decide

end Canons
