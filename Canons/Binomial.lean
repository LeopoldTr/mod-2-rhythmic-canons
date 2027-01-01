import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Binomial coefficients modulo 2

Three facts about column `c` of Pascal's triangle modulo 2, read from top to bottom, all drawn
from `(1 + X) ^ 2 ^ a = 1 + X ^ 2 ^ a` over `ZMod 2`:

* `choose_add_mul_two_pow`: it is periodic with period `2 ^ a` as soon as `c < 2 ^ a`;
* `choose_add_mul_two_pow_self`: column `2 ^ a` changes value at every step of `2 ^ a`;
* `sum_range_choose_two_pow`: over one period, column `c` has an odd number of `1`s if and only
  if `c + 1 = 2 ^ a`.

The first fact is classical: the minimum period of `t ↦ C(t, c)` modulo 2 is `2 ^ b` for
`2 ^ (b - 1) ≤ c < 2 ^ b`. This is a theorem of Zabek (*Sur la périodicité modulo m des suites
de nombres C(n, k)*, Ann. Univ. Mariae Curie-Skłodowska, Sect. A, 10, 1956), which we know
through Kwong (*Minimum periods of binomial coefficients modulo M*, Fibonacci Quarterly 27-4,
1989, Corollary 3.4). Only what is needed is reproved here.
-/

namespace Canons

open Finset Polynomial

/-- Going down `2 ^ a` rows in Pascal's triangle modulo 2. -/
theorem choose_add_two_pow (a t c : ℕ) :
    (((t + 2 ^ a).choose c : ℕ) : ZMod 2) =
      (t.choose c : ZMod 2) + if 2 ^ a ≤ c then (t.choose (c - 2 ^ a) : ZMod 2) else 0 := by
  have h : ((1 + X : (ZMod 2)[X]) ^ (t + 2 ^ a)) = (1 + X) ^ t + (1 + X) ^ t * X ^ 2 ^ a := by
    rw [pow_add, add_pow_char_pow, one_pow, mul_add, mul_one]
  have h' := congrArg (fun p => p.coeff c) h
  simpa [coeff_one_add_X_pow, coeff_mul_X_pow'] using h'

/-- Column `c < 2 ^ a` is periodic with period `2 ^ a`. -/
theorem choose_add_mul_two_pow {a c : ℕ} (hc : c < 2 ^ a) (t q : ℕ) :
    (((t + q * 2 ^ a).choose c : ℕ) : ZMod 2) = (t.choose c : ZMod 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, choose_add_two_pow, ite_eq_right (by omega), add_zero, ih]

/-- Column `2 ^ a` changes value at every step of `2 ^ a`. -/
theorem choose_add_mul_two_pow_self (a t q : ℕ) :
    (((t + q * 2 ^ a).choose (2 ^ a) : ℕ) : ZMod 2) = (t.choose (2 ^ a) : ZMod 2) + q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, choose_add_two_pow, ite_eq_left le_rfl, ih]
    simp [add_assoc]

/-- Sum of a column of Pascal's triangle over `m` consecutive rows. -/
theorem sum_range_choose_add (t c m : ℕ) :
    ∑ i ∈ range m, (t + i).choose c + t.choose (c + 1) = (t + m).choose (c + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc, Nat.choose_succ_succ, ← ih]
    ring

/-- Over one period, column `c` has an odd number of `1`s if and only if
`c + 1 = 2 ^ a`. -/
theorem sum_range_choose_two_pow {a c : ℕ} (hc : c < 2 ^ a) (t : ℕ) :
    ∑ i ∈ range (2 ^ a), ((t + i).choose c : ZMod 2) = if c + 1 = 2 ^ a then 1 else 0 := by
  have h := congrArg (Nat.cast : ℕ → ZMod 2) (sum_range_choose_add t c (2 ^ a))
  rw [Nat.cast_add, Nat.cast_sum, choose_add_two_pow] at h
  have h2 : ∀ x y z : ZMod 2, x + y = y + z → x = z := by decide
  rw [h2 _ _ _ h]
  by_cases hc' : c + 1 = 2 ^ a
  · simp [hc']
  · rw [ite_eq_right (by omega), ite_eq_right hc']

end Canons
