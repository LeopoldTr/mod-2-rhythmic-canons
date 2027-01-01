import Mathlib.Data.Fintype.Pigeonhole
import Canons.Sequence

/-!
# The sequence `seq n` contains `n` consecutive zeros

This is what stops the greedy algorithm. The blocks of `n` consecutive values are finitely
many, so two of them are equal; the recurrence can be run backwards, so the first block comes
back at a rank `N > 0` (`exists_period`). The `n` values just before rank `N` are then zero
(`zeros_before_period`), and the last entry before them is followed by `n` zeros
(`exists_end`).
-/

namespace Canons

variable {n : ℕ}

/-- The recurrence runs backwards: two equal blocks have equal predecessors. -/
theorem block_pred (hn : 2 ≤ n) {a b : ℕ}
    (h : ∀ i < n, seq n (a + 1 + i) = seq n (b + 1 + i)) :
    ∀ i < n, seq n (a + i) = seq n (b + i) := by
  intro i hi
  rcases i with _ | i
  · have ha := seq_add_self hn a
    have hb := seq_add_self hn b
    have h1 := h (n - 1) (by omega)
    have h2 := h (n - 2) (by omega)
    rw [show a + 1 + (n - 1) = a + n by omega, show b + 1 + (n - 1) = b + n by omega] at h1
    rw [show a + 1 + (n - 2) = a + n - 1 by omega,
      show b + 1 + (n - 2) = b + n - 1 by omega] at h2
    rw [ha, hb, h2] at h1
    simpa using h1
  · have h1 := h i (by omega)
    rwa [show a + 1 + i = a + (i + 1) by omega, show b + 1 + i = b + (i + 1) by omega] at h1

theorem block_zero (hn : 2 ≤ n) (c : ℕ) :
    ∀ a, (∀ i < n, seq n (a + i) = seq n (a + c + i)) →
      ∀ i < n, seq n i = seq n (c + i)
  | 0, h => by simpa using h
  | a + 1, h => by
    refine block_zero hn c a (block_pred hn fun i hi => ?_)
    have h1 := h i hi
    rwa [show a + 1 + c + i = a + c + 1 + i by omega] at h1

/-- The first block of `n` values comes back at a rank `N > 0`. -/
theorem exists_period (hn : 2 ≤ n) : ∃ N, 0 < N ∧ ∀ i < n, seq n (N + i) = seq n i := by
  obtain ⟨x, y, hxy, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun (j : ℕ) (i : Fin n) => seq n (j + i)
  have key : ∀ a b : ℕ, a < b → (∀ i < n, seq n (a + i) = seq n (b + i)) →
      ∃ N, 0 < N ∧ ∀ i < n, seq n (N + i) = seq n i := by
    intro a b hab hs
    refine ⟨b - a, by omega, fun i hi => (block_zero hn (b - a) a (fun i hi => ?_) i hi).symm⟩
    rw [show a + (b - a) + i = b + i by omega]
    exact hs i hi
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · exact key x y hlt fun i hi => congrFun h ⟨i, hi⟩
  · exact key y x hlt fun i hi => (congrFun h ⟨i, hi⟩).symm

/-- A period of the first block is at least `n`. -/
theorem le_period (hn : 2 ≤ n) {N : ℕ} (hN : 0 < N)
    (hP : ∀ i < n, seq n (N + i) = seq n i) : n ≤ N := by
  by_contra hlt
  have h1 := hP (n - N) (by omega)
  have h2 := hP (n - N - 1) (by omega)
  have h3 := seq_add_self hn 0
  have h4 := seq_succ_of_lt hn (show n - N - 1 + 1 < n by omega)
  rw [show N + (n - N) = n by omega, show n - N = n - N - 1 + 1 by omega, h4] at h1
  rw [show N + (n - N - 1) = n - 1 by omega] at h2
  rw [Nat.zero_add, seq_zero, h1, h2] at h3
  revert h3
  generalize seq n (n - N - 1) = x
  revert x
  decide

/-- The `n` values just before a period `N` of the first block are zero. -/
theorem zeros_before_period (hn : 2 ≤ n) {N : ℕ} (hN : 0 < N)
    (hP : ∀ i < n, seq n (N + i) = seq n i) :
    ∀ j, N - n ≤ j → j < N → seq n j = 0 := by
  have hnN := le_period hn hN hP
  -- zeros from `N - n + 1` to `N - 1`
  have hz : ∀ i, 1 ≤ i → i < n → seq n (N + i - n) = 0 := by
    intro i hi1 hin
    have h1 := seq_succ hn (N + i - 1)
    have e2 := hP (i - 1) (by omega)
    have e3 := seq_succ_of_lt hn (show i - 1 + 1 < n by omega)
    rw [show N + i - 1 + 1 = N + i by omega, ite_eq_left (by omega), hP i hin,
      show N + i - 1 = N + (i - 1) by omega, e2] at h1
    rw [show i - 1 + 1 = i by omega] at e3
    rw [e3] at h1
    revert h1
    generalize seq n (i - 1) = x
    generalize seq n (N + i - n) = y
    revert x y
    decide
  -- zero at `N - n`
  have hz0 : seq n (N - n) = 0 := by
    have h1 := seq_succ hn (N - 1)
    have h2 := hz (n - 1) (by omega) (by omega)
    have h3 := hP 0 (by omega)
    rw [show N + (n - 1) - n = N - 1 by omega] at h2
    rw [show N - 1 + 1 = N by omega, ite_eq_left hnN, h2] at h1
    rw [Nat.add_zero, seq_zero, h1] at h3
    revert h3
    generalize seq n (N - n) = x
    revert x
    decide
  intro j hj1 hj2
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
  · exact hz0
  · have := hz (j + n - N) (by omega) (by omega)
    rwa [show N + (j + n - N) - n = j by omega] at this

/-- Before a run of zeros that starts at rank `p` and ends at rank `N - 1`, there is a last
entry. -/
theorem exists_last_entry {N : ℕ} (hN : 0 < N) :
    ∀ p, (∀ j, p ≤ j → j < N → seq n j = 0) →
      ∃ e, e < p ∧ seq n e = 1 ∧ ∀ j, e < j → j < N → seq n j = 0
  | 0, h => by
    have := h 0 le_rfl hN
    rw [seq_zero] at this
    exact absurd this (by decide)
  | p + 1, h => by
    by_cases hp : seq n p = 1
    · exact ⟨p, by omega, hp, fun j hj => h j (by omega)⟩
    · obtain ⟨e, he, h1, h2⟩ := exists_last_entry hN p fun j hj hjN => by
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact eq_zero_of_ne_one hp
        · exact h j (by omega) hjN
      exact ⟨e, by omega, h1, h2⟩

/-- There is an entry followed by `n` zeros. -/
theorem exists_end (hn : 2 ≤ n) :
    ∃ e, seq n e = 1 ∧ ∀ j, e < j → j ≤ e + n → seq n j = 0 := by
  obtain ⟨N, hN, hP⟩ := exists_period hn
  obtain ⟨e, he, h1, h2⟩ :=
    exists_last_entry hN (N - n) (zeros_before_period hn hN hP)
  exact ⟨e, h1, fun j hj hje => h2 j hj (by have := le_period hn hN hP; omega)⟩

end Canons
