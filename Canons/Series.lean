import Mathlib.RingTheory.PowerSeries.Basic
import Canons.Sequence

/-!
# The link with the formal power series

`seq n` is the sequence of coefficients of `1 / ((1 + X) (1 + X + X ^ n))` over `ZMod 2`
(`series_seq`). With `Greedy`, this is the link between the greedy algorithm and this series;
it is not used by the proofs of the conjectures, which go through the closed form of
`Sequence`.
-/

namespace Canons

open PowerSeries

variable {n : ℕ}

theorem series_seq (hn : 2 ≤ n) :
    PowerSeries.mk (seq n) * ((1 + X) * (1 + X + X ^ n)) = 1 := by
  have h1 : PowerSeries.mk (seq n) * (1 + X + X ^ n) = PowerSeries.mk fun _ => (1 : ZMod 2) := by
    ext j
    rcases j with _ | j
    · simp [mul_add, seq_zero, show n ≠ 0 by omega]
    · simp only [mul_add, mul_one, map_add, coeff_mk, coeff_succ_mul_X, coeff_mul_X_pow',
        seq_succ hn j]
      generalize (if n ≤ j + 1 then seq n (j + 1 - n) else 0) = y
      generalize seq n j = x
      revert x y
      decide
  have h2 : (PowerSeries.mk fun _ => (1 : ZMod 2)) * (1 + X) = 1 := by
    ext j
    rcases j with _ | j
    · simp [mul_add]
    · simp only [mul_add, mul_one, map_add, coeff_mk, coeff_succ_mul_X, coeff_one]
      simp
      decide
  rw [mul_comm (1 + X), ← mul_assoc, h1, h2]

end Canons
