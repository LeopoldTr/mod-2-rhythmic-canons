import Canons.Rows
import Canons.Order

/-!
# Conjectures 7.4.11, 7.4.12, 7.4.16 and 7.4.18 of Caure's thesis

Entry point. The thesis: Hélianthe Caure, *Canons rythmiques et pavages modulaires*, Université
Pierre et Marie Curie, 2016 (HAL tel-01338353), section 7.4. It states four conjectures on the
tables `T(n)` of the rhythmic canons modulo 2 with pattern `{0, 1, n}`.

The thesis sketches proofs of 7.4.12, 7.4.16 and 7.4.18 assuming 7.4.11, and keeps the word
"conjecture" for all four. Here the four are proved directly, without going through 7.4.11.

## Two table widths

For even `n`, `T(n)` has `n` columns. For odd `n`, the thesis gives two widths: `n - 1` in
Remark 7.1.17 and Definition 7.1.18, and `n` if the code of Appendix 9.2.2 is read that way (it
takes row `r` from position `(r - 1) * max A`). The introduction announces the conjectures only
for the tables `T(2n)`, where the two widths agree. This file follows Definition 7.1.18
(`table`, `rows`); the file `Columns` follows the reading with `n` columns for every `n`
(`tableN`, `rowsN`).

## The results

| Statement of the thesis | Definition 7.1.18                | `n` columns for every `n`   |
|-------------------------|----------------------------------|-----------------------------|
| Conjecture 7.4.11       | `conjecture_7_4_11`              | `conjecture_7_4_11_columns` |
| Conjecture 7.4.12       | `conjecture_7_4_12`              | `conjecture_7_4_12_columns` |
| Conjecture 7.4.16       | `conjecture_7_4_16`              | `conjecture_7_4_16_columns` |
| Conjecture 7.4.18       | `conjecture_7_4_18_even`         | `conjecture_7_4_18_columns` |
|                         | `conjecture_7_4_18_mixed_parity` |                             |
|                         | `conjecture_7_4_18_four_five`    |                             |

Conjectures 7.4.11, 7.4.12 and 7.4.16 hold for both widths. Conjecture 7.4.18 holds with `n`
columns for every `n`. With Definition 7.1.18 it holds when `m - n` is even
(`conjecture_7_4_18_even`) and fails when `n` and `m` have different parities: then
`d(m, n) = 1`, and rows 2 of `T(n)` and `T(m)` have the same entry in column 1
(`conjecture_7_4_18_mixed_parity`); example `(n, m) = (4, 5)` (`conjecture_7_4_18_four_five`).

Each theorem recalls the original statement and says what was added, and why.

Two hypotheses come back everywhere. `1 ≤ ℓ` and `ℓ ≤ rows n`: row `ℓ` exists in `T(n)`. The
thesis does not say it, but a finite table has no other row. For two tables `T(n)` and `T(m)`
with `n < m`, this is assumed for `T(n)` only: the table `T(m)` has at least `m - 1` rows
(`pred_le_rows`), hence every row up to `d(m, n) + 1` (`d_succ_le_rows`). For `T(n)` the
hypothesis is needed: `d(10, 2) = 8` and `T(2)` has a single row.

## Where to read

* Definitions: `Defs` (Algorithm 1, `entries`, `word`, `table`, `template`, `d`).
* The algorithm produces `seq n` and stops: `Sequence`, `Period`, `Greedy`.
* Pascal's triangle modulo 2: `Binomial`. Rows of the infinite table, of width `n - 1` or `n`:
  `Rows`. The four proofs are done there once for both widths.
* Number of rows of `T(n)`, through the order of the trinomial `1 + X + X ^ n`: `Order`.
* `n` columns for every `n`: `Columns`.
* Formal power series: `Series`. Checks on `T(4)` and axioms: `Check`.
-/

namespace Canons

open Finset

variable {n : ℕ}

/-- **Conjecture 7.4.12, true.** "Pour tout `n ≥ 2`, et `m ∈ ℕ*`, le mot sur la ligne `m` du
tableau `T(n)` est la concaténation autant de fois que nécessaire pour remplir la ligne de son
préfixe de taille `G(m)`." (The word on row `m` of `T(n)` is its prefix of size `G(m)`,
repeated as many times as needed to fill the row.)

The row is `ℓ` here. Added: `ℓ ≤ rows n` (the row exists). If `G(ℓ)` exceeds the width, the
statement is empty, as in the proof of Theorem 7.4.8 of the thesis. -/
theorem conjecture_7_4_12 (hn : 2 ≤ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ rows n) {i : ℕ}
    (hi : i < width n) : table n ℓ i = table n ℓ (i % template ℓ) := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  rw [table_eq_seq hn hℓ' hi, table_eq_seq hn hℓ' (lt_of_le_of_lt (Nat.mod_le _ _) hi)]
  exact row_mod_template hn (pred_le_width n) (width_le n) L hi

/-- **Conjecture 7.4.11, true.** "Pour tout `n ≥ 2` et tout `k ∈ ℕ*`, le mot préfixe de taille
`G(m)` écrit sur la ligne `m` du tableau `T(n)` a un nombre pair de 1 si `m ≠ 2 ^ k - 1` et un
nombre impair sinon." (The prefix of size `G(m)` of row `m` of `T(n)` has an even number of 1s
if `m ≠ 2 ^ k - 1`, and an odd number otherwise.)

The row is `ℓ` here. Read as: the number of 1s is odd if and only if `ℓ` is of the form
`2 ^ k - 1` with `k ≥ 1`. Added: `ℓ ≤ rows n` (the row exists) and `template ℓ ≤ width n` (the
row has a prefix of size `G(ℓ)`). -/
theorem conjecture_7_4_11 (hn : 2 ≤ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ rows n)
    (hG : template ℓ ≤ width n) :
    Odd ((range (template ℓ)).filter fun i => table n ℓ i = 1).card ↔
      ∃ k, 1 ≤ k ∧ ℓ = 2 ^ k - 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  have e : ∀ i ∈ range (template (L + 1)),
      table n (L + 1) i = 1 ↔ seq n (L * width n + i) = 1 := fun i hi => by
    rw [table_eq_seq hn hℓ' (lt_of_lt_of_le (mem_range.mp hi) hG)]
  rw [filter_congr e]
  exact odd_card_row hn (pred_le_width n) (width_le n) hG

/-- **Conjecture 7.4.16, true.** "Soient `m, n ∈ ℕ` tels que `m ≥ n ≥ 2`, alors les `d(m, n)`
premières lignes du tableau `T(n)` sont des préfixes des `d(m, n)` premières lignes du tableau
`T(m)`." (The first `d(m, n)` rows of `T(n)` are prefixes of the first `d(m, n)` rows of
`T(m)`.)

Added: `n < m`, because `d(n, n)` is not defined in the thesis (`ν₂(0) = ∞`) and the statement
is then a tautology; row `ℓ` exists in `T(n)`. It then exists in `T(m)`. -/
theorem conjecture_7_4_16 (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ℓ ≤ d m n) (hℓn : ℓ ≤ rows n) {i : ℕ} (hi : i < width n) :
    table n ℓ i = table m ℓ i := by
  have hℓm : ℓ ≤ rows m := le_trans (by omega) (d_succ_le_rows hn hnm)
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  have him : i < width m := by unfold width at *; omega
  rw [table_eq_seq hn hℓn hi, table_eq_seq (by omega) hℓm him,
    seq_eq_of_lt_d hn hnm (pred_le_width n) (width_le n) (pred_le_width m)
      (width_le m) (fun h => by unfold width; omega) (by omega) hi]

/-- **Conjecture 7.4.18 with Definition 7.1.18, true if `m - n` is even.** "Soient
`m, n ∈ ℕ` tels que `m ≥ n ≥ 2`, alors la ligne `d(m, n) + 1` du tableau `T(n)` contient un mot
dont le conjugué est un préfixe du mot sur la ligne `d(m, n) + 1` du tableau `T(m)`." (Row
`d(m, n) + 1` of `T(n)` contains a word whose conjugate is a prefix of the word on row
`d(m, n) + 1` of `T(m)`.) The conjugate swaps the 0s and the 1s (Example 7.4.19).

Added: `2 ∣ m - n`, without which the statement fails with Definition 7.1.18
(`conjecture_7_4_18_mixed_parity`), whereas it holds with `n` columns for every `n`
(`conjecture_7_4_18_columns`); `n < m`, because `d(n, n)` is not defined in the thesis; row
`d(m, n) + 1` exists in `T(n)`. This row may be missing in `T(n)`: for `n = 2` and `m = 4`,
`d = 2` and `T(2)` has a single row. It always exists in `T(m)`. -/
theorem conjecture_7_4_18_even (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) (hpar : 2 ∣ m - n)
    (hℓn : d m n + 1 ≤ rows n) {i : ℕ} (hi : i < width n) :
    table m (d m n + 1) i = table n (d m n + 1) i + 1 := by
  have hℓm := d_succ_le_rows hn hnm
  have him : i < width m := by unfold width at *; omega
  rw [table_eq_seq hn hℓn hi, table_eq_seq (by omega) hℓm him,
    seq_d hn hnm (pred_le_width n) (width_le n) (by unfold width; omega) hi]

theorem seq_four : seq 4 2 = 1 ∧ seq 4 5 = 1 := by decide

theorem seq_five : seq 5 2 = 1 ∧ seq 5 5 = 1 := by decide

theorem d_five_four : d 5 4 = 1 := by simp [d]

/-- The tables `T(4)` and `T(5)` have at least two rows. -/
theorem two_le_rows : 2 ≤ rows 4 ∧ 2 ≤ rows 5 := by
  have h4 : 4 < (entries 4).sup id := lt_sup_entries (by norm_num) fun e he => by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · exact ⟨2, by norm_num, by norm_num, seq_four.1⟩
    · exact ⟨5, by omega, by omega, seq_four.2⟩
  have h5 : 4 < (entries 5).sup id := lt_sup_entries (by norm_num) fun e he => by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · exact ⟨2, by norm_num, by norm_num, seq_five.1⟩
    · exact ⟨5, by omega, by omega, seq_five.2⟩
  have e4 : width 4 = 4 := by decide
  have e5 : width 5 = 4 := by decide
  rw [rows, rows, e4, e5]
  omega

/-- The entry in column 1 of row 2 of the infinite table is 1, for every `n ≥ 2`. -/
theorem seq_row_two (hn : 2 ≤ n) : seq n (1 * width n + 1) = 1 := by
  rw [seq_row hn (pred_le_width n) (width_le n) 1 (by unfold width; omega),
    sum_range_succ, sum_range_one, ← Nat.cast_add, ZMod.natCast_eq_one_iff_odd]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [show 1 * width (2 * q) + 1 + 0 + 1 - 2 * q * 0 = 2 * q + 2 by unfold width; omega,
      show 1 * width (2 * q) + 1 + 1 + 1 - 2 * q * 1 = 3 by unfold width; omega]
    exact ⟨q + 2, by simp [Nat.choose]; omega⟩
  · rw [show 1 * width (2 * q + 1) + 1 + 0 + 1 - (2 * q + 1) * 0 = 2 * q + 2 by
        unfold width; omega,
      show 1 * width (2 * q + 1) + 1 + 1 + 1 - (2 * q + 1) * 1 = 2 by unfold width; omega]
    exact ⟨q + 1, by simp [Nat.choose]; omega⟩

/-- **Conjecture 7.4.18 with Definition 7.1.18, when `n` and `m` have different parities: it
fails.** If `m - n` is odd, then `d(m, n) = 1` and, as soon as `T(n)` has a row 2, rows 2 of
`T(n)` and of `T(m)` have the same entry in column 1: they are not conjugate. Column 1 exists
(`width n ≥ 2`) and row 2 exists in `T(m)`. -/
theorem conjecture_7_4_18_mixed_parity (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) (hpar : ¬2 ∣ m - n)
    (hℓn : d m n + 1 ≤ rows n) :
    d m n = 1 ∧ 1 < width n ∧ d m n + 1 ≤ rows m ∧
      table m (d m n + 1) 1 = table n (d m n + 1) 1 := by
  have hd : d m n = 1 := by rw [d, multiplicity_eq_zero_of_not_dvd hpar, pow_zero]
  have hℓm := d_succ_le_rows hn hnm
  have hw : 1 < width n := by unfold width; omega
  have hwm : 1 < width m := by unfold width; omega
  refine ⟨hd, hw, hℓm, ?_⟩
  rw [hd] at hℓn hℓm ⊢
  rw [table_eq_seq hn hℓn hw, table_eq_seq (by omega) hℓm hwm, seq_row_two hn,
    seq_row_two (by omega)]

/-- **Conjecture 7.4.18 with Definition 7.1.18, when `n` and `m` have different parities: the
example `(4, 5)`.** Here `d(5, 4) = 1`, both tables have a row 2, and the entry in column 1 is 1
in both: row 2 of `T(4)` is `0110`, row 2 of `T(5)` is `1100`. -/
theorem conjecture_7_4_18_four_five :
    d 5 4 + 1 ≤ rows 4 ∧ d 5 4 + 1 ≤ rows 5 ∧
      ¬∀ i < width 4, table 5 (d 5 4 + 1) i = table 4 (d 5 4 + 1) i + 1 := by
  rw [d_five_four]
  refine ⟨two_le_rows.1, two_le_rows.2, fun h => ?_⟩
  have h1 := h 1 (by decide)
  rw [table_eq_seq (by norm_num) two_le_rows.1 (by decide),
    table_eq_seq (by norm_num) two_le_rows.2 (by decide)] at h1
  have e4 : 1 * width 4 + 1 = 5 := by decide
  have e5 : 1 * width 5 + 1 = 5 := by decide
  rw [e4, e5, seq_four.2, seq_five.2] at h1
  exact absurd h1 (by decide)

end Canons
