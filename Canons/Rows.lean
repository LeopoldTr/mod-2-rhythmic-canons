import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Canons.Binomial
import Canons.Greedy

/-!
# The rows of the infinite table

Write `seq n` on `w` columns, without stopping it: row `L`, counted from 0, is
`i ↦ seq n (L * w + i)`. The width `w` is `n - 1` or `n`: this covers `width n`
(Definition 7.1.18) and `n` columns for every `n` (Appendix 9.2.2). Each entry is a sum of
`L + 1` binomial coefficients modulo 2 (`seq_row`), hence:

* `seq_add_two_pow`: row `L` is periodic with period `2 ^ a` as soon as `L + 1 < 2 ^ a`;
* `sum_seq_two_pow`: the parity of the number of 1s over such a period;
* `row_mod_template`, `odd_card_row`: the same facts for the period `G(L + 1)`, in the form of
  Conjectures 7.4.12 and 7.4.11;
* `seq_eq_of_lt_d`: the rows `L < d(m, n)` of `n` and of `m` agree;
* `seq_d`: if the widths differ by `m - n`, the rows `d(m, n)` of `n` and of `m` are opposite.

The period `2 ^ a` of column `c < 2 ^ a` of Pascal's triangle modulo 2, which carries
everything, is Zabek's theorem (1956); see `Binomial`.

The passage to the finite table `T(n)` is in `Conjectures` and `Columns`.
-/

namespace Canons

open Finset

variable {n w : ℕ}

theorem pos_le (hn : 2 ≤ n) (hw : n - 1 ≤ w) {L k : ℕ} (hk : k ≤ L) : n * k ≤ L * w + k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : n' * k ≤ n' * L := Nat.mul_le_mul_left _ hk
  have h2 : L * n' ≤ L * w := Nat.mul_le_mul_left L (by omega)
  rw [Nat.succ_mul]
  rw [Nat.mul_comm n' L] at h1
  omega

/-- Entry `i` of row `L`: a sum of `L + 1` binomial coefficients modulo 2. -/
theorem seq_row (hn : 2 ≤ n) (hw : n - 1 ≤ w) (hw' : w ≤ n) (L : ℕ) {i : ℕ} (hi : i < w) :
    seq n (L * w + i) = ∑ k ∈ range (L + 1),
      (((L * w + i + k + 1 - n * k).choose (k + 1) : ℕ) : ZMod 2) := by
  have hL : L ≤ L * w := Nat.le_mul_of_pos_right L (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hn) hw)
  rw [seq, count, Nat.cast_sum]
  symm
  refine sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => ?_
  have hk' : L + 1 ≤ k := by simpa using hk
  have h1 : n * (L + 1) ≤ n * k := Nat.mul_le_mul_left n hk'
  have h2 : L * w ≤ L * n := Nat.mul_le_mul_left L hw'
  rw [Nat.mul_succ, Nat.mul_comm n L] at h1
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Row `L` is periodic with period `2 ^ a` as soon as `L + 1 < 2 ^ a`. -/
theorem seq_add_two_pow (hn : 2 ≤ n) (hw : n - 1 ≤ w) (hw' : w ≤ n) {L a i : ℕ}
    (ha : L + 1 < 2 ^ a) (hi : i + 2 ^ a < w) :
    seq n (L * w + (i + 2 ^ a)) = seq n (L * w + i) := by
  rw [seq_row hn hw hw' L hi, seq_row hn hw hw' L (by omega : i < w)]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h := pos_le hn hw hk'
  have h1 := choose_add_mul_two_pow (by omega : k + 1 < 2 ^ a)
    (L * w + i + k + 1 - n * k) 1
  rw [one_mul] at h1
  rw [← h1]
  congr 2
  omega

/-- Over a period `2 ^ a ≤ w` of row `L`, the number of 1s is odd if and only if
`L + 2 = 2 ^ a`. -/
theorem sum_seq_two_pow (hn : 2 ≤ n) (hw : n - 1 ≤ w) (hw' : w ≤ n) {L a : ℕ}
    (ha : L + 1 < 2 ^ a) (hG : 2 ^ a ≤ w) :
    ∑ i ∈ range (2 ^ a), seq n (L * w + i) = if L + 2 = 2 ^ a then 1 else 0 := by
  rw [sum_congr rfl fun i hi => seq_row hn hw hw' L (lt_of_lt_of_le (mem_range.mp hi) hG),
    sum_comm]
  have key : ∀ k ∈ range (L + 1), ∑ i ∈ range (2 ^ a),
      (((L * w + i + k + 1 - n * k).choose (k + 1) : ℕ) : ZMod 2) =
        if k + 2 = 2 ^ a then 1 else 0 := by
    intro k hk
    have hk' : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h := pos_le hn hw hk'
    have e : ∀ i, L * w + i + k + 1 - n * k = (L * w + k + 1 - n * k) + i :=
      fun i => by omega
    simp only [e]
    exact sum_range_choose_two_pow (by omega) _
  rw [sum_congr rfl key]
  by_cases h : L + 2 = 2 ^ a
  · rw [ite_eq_left h, sum_eq_single L]
    · rw [ite_eq_left h]
    · intro k hk hne
      have := mem_range.mp hk
      rw [ite_eq_right (by omega)]
    · intro hL
      exact absurd (mem_range.mpr (Nat.lt_succ_self L)) hL
  · rw [ite_eq_right h]
    refine sum_eq_zero fun k hk => ?_
    have := mem_range.mp hk
    rw [ite_eq_right (by omega)]

theorem template_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : template ℓ = 2 ^ (Nat.log 2 ℓ + 1) := by
  rw [template, ite_eq_right (by omega)]

theorem lt_template (L : ℕ) : L + 1 < 2 ^ (Nat.log 2 (L + 1) + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- Row `L`, numbered `L + 1` in the thesis, is the repetition of its prefix of size
`G(L + 1)`. -/
theorem row_mod_template (hn : 2 ≤ n) (hw : n - 1 ≤ w) (hw' : w ≤ n) (L : ℕ) :
    ∀ {i : ℕ}, i < w → seq n (L * w + i) = seq n (L * w + i % template (L + 1)) := by
  rw [template_eq (Nat.succ_pos L)]
  have ha := lt_template L
  generalize Nat.log 2 (L + 1) + 1 = a at ha
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos _
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.lt_or_ge i (2 ^ a) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h1 := seq_add_two_pow hn hw hw' ha (i := i - 2 ^ a) (by omega)
      rw [show i - 2 ^ a + 2 ^ a = i by omega] at h1
      rw [Nat.mod_eq_sub_mod h, ← ih (i - 2 ^ a) (by omega) (by omega), h1]

/-- The prefix of size `G(L + 1)` of row `L`, numbered `L + 1` in the thesis, has an odd
number of 1s if and only if `L + 1` is of the form `2 ^ k - 1` with `k ≥ 1`. -/
theorem odd_card_row (hn : 2 ≤ n) (hw : n - 1 ≤ w) (hw' : w ≤ n) {L : ℕ}
    (hG : template (L + 1) ≤ w) :
    Odd ((range (template (L + 1))).filter fun i => seq n (L * w + i) = 1).card ↔
      ∃ k, 1 ≤ k ∧ L + 1 = 2 ^ k - 1 := by
  rw [template_eq (Nat.succ_pos L)] at hG ⊢
  rw [← ZMod.natCast_eq_one_iff_odd, natCast_card_filter,
    sum_congr rfl fun i _ => ite_eq_self (seq n (L * w + i)),
    sum_seq_two_pow hn hw hw' (lt_template L) hG]
  constructor
  · intro h
    refine ⟨Nat.log 2 (L + 1) + 1, by omega, ?_⟩
    by_contra hne
    rw [ite_eq_right (by omega)] at h
    exact absurd h (by decide)
  · rintro ⟨k, hk, h⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos _
    have hlog' : Nat.log 2 (L + 1) = k :=
      Nat.log_eq_of_pow_le_of_lt_pow (by rw [h, pow_succ]; omega) (by rw [h]; omega)
    rw [hlog', ite_eq_left (by rw [pow_succ] at h ⊢; omega)]

theorem pos_add (hn : 2 ≤ n) (hw : n - 1 ≤ w) {L k : ℕ} (hk : k ≤ L) (D i : ℕ) :
    L * (w + D) + i + k + 1 - (n + D) * k =
      (L * w + i + k + 1 - n * k) + D * (L - k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := pos_le hn hw hk
  have e1 : (k + r) * (w + D) = (k + r) * w + D * k + D * r := by ring
  have e2 : (n + D) * k = n * k + D * k := by ring
  rw [Nat.add_sub_cancel_left, e1, e2]
  omega

/-- `d (n + D) n` is a power of 2 that divides `D`, with odd quotient. -/
theorem d_spec {D : ℕ} (hD : 0 < D) : ∃ ν q, d (n + D) n = 2 ^ ν ∧ D = q * 2 ^ ν ∧ Odd q := by
  obtain ⟨q, hq⟩ := pow_multiplicity_dvd 2 D
  refine ⟨multiplicity 2 D, q, by rw [d, Nat.add_sub_cancel_left], by rw [mul_comm]; exact hq, ?_⟩
  rw [← Nat.not_even_iff_odd]
  rintro ⟨r, rfl⟩
  have h2 : 2 ^ (multiplicity 2 D + 1) ∣ D := ⟨r, by rw [pow_succ]; linarith⟩
  have := (multiplicity_dvd_iff_le (by omega : D ≠ 0)).mp h2
  omega

/-- The rows `L < d(m, n)` of `n` and of `m` agree on the width of `n`. The widths `w` and
`w'` are arbitrary between `n - 1` and `n`, between `m - 1` and `m`; it is enough that they
differ by `m - n` when `m - n` is even. -/
theorem seq_eq_of_lt_d (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) {w' : ℕ} (hw : n - 1 ≤ w)
    (hw' : w ≤ n) (hm : m - 1 ≤ w') (hm' : w' ≤ m) (hww : 2 ∣ m - n → w' = w + (m - n))
    {L i : ℕ} (hL : L < d m n) (hi : i < w) :
    seq m (L * w' + i) = seq n (L * w + i) := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
  rw [Nat.add_sub_cancel_left] at hww
  have hD : 0 < D := by omega
  obtain ⟨ν, q, hd, hDq, -⟩ := d_spec (n := n) hD
  rw [hd] at hL
  rw [seq_row (by omega) hm hm' L (by omega), seq_row hn hw hw' L hi]
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · obtain rfl : L = 0 := by simpa using hL
    simp
  · rw [hww (hDq ▸ Dvd.dvd.mul_left (dvd_pow_self 2 hν.ne') q)]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [pos_add hn hw hk']
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · simp
    · rw [hDq, show q * 2 ^ ν * (L - k) = q * (L - k) * 2 ^ ν by ring]
      exact choose_add_mul_two_pow (by omega) _ _

/-- If the widths differ by `m - n`, the rows `d(m, n)` of `n` and of `m` are opposite on the
width of `n`. -/
theorem seq_d (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) {w' : ℕ} (hw : n - 1 ≤ w) (hw' : w ≤ n)
    (hww : w' = w + (m - n)) {i : ℕ} (hi : i < w) :
    seq m (d m n * w' + i) = seq n (d m n * w + i) + 1 := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
  rw [Nat.add_sub_cancel_left] at hww
  have hD : 0 < D := by omega
  obtain ⟨ν, q, hd, hDq, hq⟩ := d_spec (n := n) hD
  have hpos : 0 < 2 ^ ν := Nat.two_pow_pos ν
  rw [hd, seq_row (by omega) (by omega) (by omega) _ (by omega : i < w'),
    seq_row hn hw hw' _ hi, hww]
  have key : ∀ k ∈ range (2 ^ ν + 1),
      (((2 ^ ν * (w + D) + i + k + 1 - (n + D) * k).choose (k + 1) : ℕ) : ZMod 2) =
        (((2 ^ ν * w + i + k + 1 - n * k).choose (k + 1) : ℕ) : ZMod 2) +
          if k + 1 = 2 ^ ν then 1 else 0 := by
    intro k hk
    have hk' : k ≤ 2 ^ ν := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [pos_add hn hw hk']
    by_cases h1 : k + 1 = 2 ^ ν
    · rw [ite_eq_left h1, h1, show D * (2 ^ ν - k) = q * 2 ^ ν by
          rw [show 2 ^ ν - k = 1 by omega, mul_one, hDq],
        choose_add_mul_two_pow_self, ZMod.natCast_eq_one_iff_odd.mpr hq]
    · rw [ite_eq_right h1, add_zero]
      rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
      · simp
      · rw [show D * (2 ^ ν - k) = q * (2 ^ ν - k) * 2 ^ ν by rw [hDq]; ring]
        exact choose_add_mul_two_pow (by omega) _ _
  rw [sum_congr rfl key, sum_add_distrib]
  congr 1
  rw [sum_eq_single (2 ^ ν - 1)]
  · rw [ite_eq_left (by omega)]
  · intro k _ hne
    rw [ite_eq_right (by omega)]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

end Canons
