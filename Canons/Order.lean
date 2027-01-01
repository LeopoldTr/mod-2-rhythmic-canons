import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Canons.Greedy

/-!
# The table `T(n)` has at least `n - 1` rows

If `1 + X + X ^ n` divides `X ^ N - 1` over `ZMod 2`, with `N > 0`, then `N > n (n - 1)`
(`order_trinomial`). Now the canon with pattern `{0, 1, n}`, with last entry `e`, gives such a
divisibility for `N = e + n + 1` (`trinomial_dvd`). So `e ≥ n ^ 2 - 2 n`, and the table has at
least `n - 1` rows, for both widths (`pred_le_rows`, `pred_le_rowsN`). For `n < m`, row
`d(m, n) + 1` therefore exists in the table of `m` (`d_succ_le_rows`, `d_succ_le_rowsN`).

The lower bound `order_trinomial` is a known result: it is Theorem 1 of G. D. Nguyen, *The
periods of infinitely many trinomials over GF(2)*, arXiv:2408.14820 (the period `e` of
`x ^ h + x + 1` satisfies `e ≥ h ^ 2 - h + 1`), with the same proof through `i = q h + r`. It is
reproved here because Mathlib does not have it.
-/

namespace Canons

open Polynomial Finset

variable {n : ℕ}

theorem natDegree_trinomial (hn : 2 ≤ n) : (1 + X + X ^ n : (ZMod 2)[X]).natDegree = n := by
  have h1 : (1 + X : (ZMod 2)[X]).natDegree < (X ^ n : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow, add_comm, ← C_1, natDegree_X_add_C]
    omega
  rw [natDegree_add_eq_right_of_natDegree_lt h1, natDegree_X_pow]

/-- In the quotient by the trinomial, `x ^ n = 1 + x`. -/
theorem root_pow_trinomial (n : ℕ) :
    (AdjoinRoot.root (1 + X + X ^ n : (ZMod 2)[X])) ^ n = 1 + AdjoinRoot.root (1 + X + X ^ n) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have h1 : AdjoinRoot.mk (1 + X + X ^ n : (ZMod 2)[X]) (X ^ n - (1 + X)) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr ⟨1, by linear_combination (-(1 + X)) * h2⟩
  simpa [sub_eq_zero] using h1

/-- A polynomial of degree `< n` that vanishes modulo the trinomial is zero; in particular
its value at 1 is 0. -/
theorem eval_one_of_mk_trinomial (hn : 2 ≤ n) {Q : (ZMod 2)[X]} (hQ : Q.natDegree < n)
    (h : AdjoinRoot.mk (1 + X + X ^ n : (ZMod 2)[X]) Q = 0) : Q.eval 1 = 0 := by
  rw [eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp h)
    (by rwa [natDegree_trinomial hn]), eval_zero]

/-- Lower bound on the order of `X` modulo the trinomial `1 + X + X ^ n`. -/
theorem order_trinomial (hn : 2 ≤ n) {N : ℕ} (hN : 0 < N)
    (h : (1 + X + X ^ n : (ZMod 2)[X]) ∣ X ^ N - 1) : n * (n - 1) < N := by
  by_contra hle
  rw [not_lt] at hle
  set P : (ZMod 2)[X] := 1 + X + X ^ n
  have hα : (AdjoinRoot.root P) ^ n = 1 + AdjoinRoot.root P := root_pow_trinomial n
  have hαN : (AdjoinRoot.root P) ^ N = 1 := by
    have h1 : AdjoinRoot.mk P (X ^ N - 1) = 0 := AdjoinRoot.mk_eq_zero.mpr h
    simpa [sub_eq_zero] using h1
  have hdiv := Nat.div_add_mod N n
  have hq : N / n ≤ n - 1 := Nat.div_le_of_le_mul hle
  rw [← hdiv, pow_add, pow_mul, hα] at hαN
  rcases Nat.eq_zero_or_pos (N % n) with hr | hr
  · rw [hr, pow_zero, mul_one] at hαN
    have h1 : AdjoinRoot.mk P ((1 + X) ^ (N / n) - 1) = 0 := by simpa [sub_eq_zero] using hαN
    have h4 := eval_one_of_mk_trinomial hn (by
      have : ((1 + X : (ZMod 2)[X]) ^ (N / n) - 1).natDegree ≤ N / n := by compute_degree
      omega) h1
    have hq0 : N / n ≠ 0 := by
      intro h0
      rw [h0, hr] at hdiv
      omega
    simp [hq0, show (1 + 1 : ZMod 2) = 0 by decide] at h4
  · have hq' : N / n + 1 ≤ n - 1 := by
      by_contra hlt
      have : N / n = n - 1 := by omega
      rw [this] at hdiv
      omega
    have hlt := Nat.mod_lt N (show 0 < n by omega)
    have h5 : (1 + AdjoinRoot.root P) ^ (N / n + 1) = (AdjoinRoot.root P) ^ (n - N % n) := by
      have h6 : (AdjoinRoot.root P) ^ n =
          (AdjoinRoot.root P) ^ (N % n) * (AdjoinRoot.root P) ^ (n - N % n) := by
        rw [← pow_add]
        congr 1
        omega
      calc (1 + AdjoinRoot.root P) ^ (N / n + 1)
          = (1 + AdjoinRoot.root P) ^ (N / n) * (AdjoinRoot.root P) ^ n := by rw [pow_succ, hα]
        _ = (1 + AdjoinRoot.root P) ^ (N / n) * (AdjoinRoot.root P) ^ (N % n) *
            (AdjoinRoot.root P) ^ (n - N % n) := by rw [h6, mul_assoc]
        _ = (AdjoinRoot.root P) ^ (n - N % n) := by rw [hαN, one_mul]
    have h1 : AdjoinRoot.mk P ((1 + X) ^ (N / n + 1) - X ^ (n - N % n)) = 0 := by
      simpa [sub_eq_zero] using h5
    have h4 := eval_one_of_mk_trinomial hn (by
      have : ((1 + X : (ZMod 2)[X]) ^ (N / n + 1) - X ^ (n - N % n)).natDegree ≤
          max (N / n + 1) (n - N % n) := by compute_degree
      omega) h1
    simp [show (1 + 1 : ZMod 2) = 0 by decide] at h4

/-- The canon tiles: the trinomial divides `X ^ (e + n + 1) - 1` as soon as the entry of rank
`e` is followed by `n` zeros. -/
theorem trinomial_dvd (hn : 2 ≤ n) {e : ℕ} (hz : ∀ j, e < j → j ≤ e + n → seq n j = 0) :
    (1 + X + X ^ n : (ZMod 2)[X]) ∣ X ^ (e + n + 1) - 1 := by
  set B : (ZMod 2)[X] := ∑ j ∈ range (e + 1), C (seq n j) * X ^ j with hB
  have hc : ∀ i, B.coeff i = if i ≤ e then seq n i else 0 := by
    intro i
    rw [hB, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    simp only [mem_range, Nat.lt_succ_iff]
  have hc' : ∀ i, i ≤ e + n → B.coeff i = seq n i := by
    intro i hi
    rw [hc]
    split_ifs with h
    · rfl
    · exact (hz i (by omega) hi).symm
  have key : B * (1 + X + X ^ n) = ∑ k ∈ range (e + n + 1), X ^ k := by
    ext i
    rw [finsetSum_coeff]
    simp only [coeff_X_pow, mul_add, mul_one, coeff_add, coeff_mul_X_pow']
    rw [sum_ite_eq]
    rcases i with _ | i
    · simp [hc, seq_zero, show n ≠ 0 by omega]
    · rw [coeff_mul_X]
      by_cases h : i + 1 ≤ e + n
      · rw [hc' _ h, hc' i (by omega), ite_eq_left (mem_range.mpr (by omega)), seq_succ hn i]
        split_ifs with hni
        · rw [hc' _ (by omega)]
          generalize seq n (i + 1 - n) = y
          generalize seq n i = x
          revert x y
          decide
        · generalize seq n i = x
          revert x
          decide
      · have a1 : B.coeff (i + 1) = 0 := by rw [hc, ite_eq_right (by omega)]
        have a2 : B.coeff i = 0 := by rw [hc, ite_eq_right (by omega)]
        have a3 : (if n ≤ i + 1 then B.coeff (i + 1 - n) else 0) = 0 := by
          split_ifs
          · rw [hc, ite_eq_right (by omega)]
          · rfl
        rw [a1, a2, a3, ite_eq_right (fun hm => h (by have := mem_range.mp hm; omega))]
        simp
  exact ⟨(X - 1) * B, by rw [← mul_geom_sum, ← key]; ring⟩

/-- Written on `w ≤ n` columns, the word `b(n)` takes at least `n - 1` rows. -/
theorem pred_le_sup_div (hn : 2 ≤ n) {w : ℕ} (hw0 : 0 < w) (hw : w ≤ n) :
    n - 1 ≤ (entries n).sup id / w + 1 := by
  obtain ⟨e, he, h1, hz⟩ := entries_spec hn
  have h := order_trinomial hn (Nat.succ_pos _) (trinomial_dvd hn hz)
  rw [he, sup_upTo h1]
  have h3 : n - 2 ≤ e / w := by
    rw [Nat.le_div_iff_mul_le hw0]
    have h4 : (n - 2) * w ≤ (n - 2) * n := Nat.mul_le_mul_left _ hw
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at h4 ⊢
    have h5 : (k + 2) * (k + 2 - 1) = k * (k + 2) + (k + 2) := by
      rw [show k + 2 - 1 = k + 1 by omega]
      ring
    omega
  omega

/-- The table `T(n)` has at least `n - 1` rows. -/
theorem pred_le_rows (hn : 2 ≤ n) : n - 1 ≤ rows n :=
  pred_le_sup_div hn (width_pos hn) (width_le n)

/-- Written on `n` columns, the table has at least `n - 1` rows. -/
theorem pred_le_rowsN (hn : 2 ≤ n) : n - 1 ≤ rowsN n :=
  pred_le_sup_div hn (by omega) le_rfl

theorem d_le_sub {m : ℕ} (hnm : n < m) : d m n ≤ m - n :=
  Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 (m - n))

/-- For `2 ≤ n < m`, row `d(m, n) + 1` exists in `T(m)`. -/
theorem d_succ_le_rows (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) : d m n + 1 ≤ rows m := by
  have h1 := d_le_sub hnm
  have h2 := pred_le_rows (show 2 ≤ m by omega)
  omega

/-- For `2 ≤ n < m`, row `d(m, n) + 1` exists in the table with `m` columns of `m`. -/
theorem d_succ_le_rowsN (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) : d m n + 1 ≤ rowsN m := by
  have h1 := d_le_sub hnm
  have h2 := pred_le_rowsN (show 2 ≤ m by omega)
  omega

end Canons
