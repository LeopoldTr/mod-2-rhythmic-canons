import Canons.Conjectures

/-!
# The four conjectures with `n` columns for every `n`

For odd `n`, Definition 7.1.18 of Caure's thesis gives `T(n)` `n - 1` columns (`table`, file
`Conjectures`). Here the table has `n` columns for every `n` (`tableN`). This is a reading, not
a definition of the thesis: that of the code of Appendix 9.2.2, which takes row `r` from
position `(r - 1) * max A`, and that of the introduction, which announces the conjectures only
for the tables `T(2n)`, where the two widths agree (`tableN_eq_table`).

With `n` columns for every `n`, Conjectures 7.4.11 and 7.4.12 hold under the same hypotheses as
with Definition 7.1.18 (`conjecture_7_4_11_columns`, `conjecture_7_4_12_columns`), and
Conjectures 7.4.16 and 7.4.18 hold with no parity hypothesis (`conjecture_7_4_16_columns`,
`conjecture_7_4_18_columns`). The example `(4, 5)` of `conjecture_7_4_18_four_five` is therefore
specific to Definition 7.1.18.

For 7.4.16 and 7.4.18, the only added hypothesis, besides `n < m`: the row exists in the table
of `n`. It then exists in the table of `m` (`d_succ_le_rowsN`).
-/

namespace Canons

open Finset

variable {n : ℕ}

/-- **Conjecture 7.4.12 with `n` columns for every `n`, true.** Row `ℓ` is the repetition of
its prefix of size `G(ℓ)`. Added, as for `conjecture_7_4_12`: `ℓ ≤ rowsN n` (the row
exists). -/
theorem conjecture_7_4_12_columns (hn : 2 ≤ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ rowsN n)
    {i : ℕ} (hi : i < n) : tableN n ℓ i = tableN n ℓ (i % template ℓ) := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  rw [tableN_eq_seq hn hℓ' hi, tableN_eq_seq hn hℓ' (lt_of_le_of_lt (Nat.mod_le _ _) hi)]
  exact row_mod_template hn (Nat.sub_le n 1) le_rfl L hi

/-- **Conjecture 7.4.11 with `n` columns for every `n`, true.** The prefix of size `G(ℓ)` of
row `ℓ` has an odd number of 1s if and only if `ℓ` is of the form `2 ^ k - 1` with `k ≥ 1`.
Added, as for `conjecture_7_4_11`: `ℓ ≤ rowsN n` (the row exists) and `template ℓ ≤ n` (the row
has a prefix of size `G(ℓ)`). -/
theorem conjecture_7_4_11_columns (hn : 2 ≤ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ rowsN n)
    (hG : template ℓ ≤ n) :
    Odd ((range (template ℓ)).filter fun i => tableN n ℓ i = 1).card ↔
      ∃ k, 1 ≤ k ∧ ℓ = 2 ^ k - 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  have e : ∀ i ∈ range (template (L + 1)),
      tableN n (L + 1) i = 1 ↔ seq n (L * n + i) = 1 := fun i hi => by
    rw [tableN_eq_seq hn hℓ' (lt_of_lt_of_le (mem_range.mp hi) hG)]
  rw [filter_congr e]
  exact odd_card_row hn (Nat.sub_le n 1) le_rfl hG

/-- **Conjecture 7.4.16 with `n` columns for every `n`, true.** The first `d(m, n)` rows of
the table of `n` are prefixes of those of the table of `m`, whatever the parities. Added:
`n < m`; row `ℓ` exists in the table of `n`. -/
theorem conjecture_7_4_16_columns (hn : 2 ≤ n) {m : ℕ} (hnm : n < m) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ℓ ≤ d m n) (hℓn : ℓ ≤ rowsN n) {i : ℕ} (hi : i < n) :
    tableN n ℓ i = tableN m ℓ i := by
  have hℓm : ℓ ≤ rowsN m := le_trans (by omega) (d_succ_le_rowsN hn hnm)
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  rw [tableN_eq_seq hn hℓn hi, tableN_eq_seq (by omega) hℓm (by omega),
    seq_eq_of_lt_d hn hnm (Nat.sub_le n 1) le_rfl (Nat.sub_le m 1) le_rfl
      (fun _ => by omega) (by omega) hi]

/-- **Conjecture 7.4.18 with `n` columns for every `n`, true.** Row `d(m, n) + 1` of the table
of `n` is the opposite, entry by entry, of the beginning of row `d(m, n) + 1` of the table of
`m`, whatever the parities. Added: `n < m`; row `d(m, n) + 1` exists in the table of `n`. -/
theorem conjecture_7_4_18_columns (hn : 2 ≤ n) {m : ℕ} (hnm : n < m)
    (hℓn : d m n + 1 ≤ rowsN n) {i : ℕ} (hi : i < n) :
    tableN m (d m n + 1) i = tableN n (d m n + 1) i + 1 := by
  rw [tableN_eq_seq hn hℓn hi,
    tableN_eq_seq (by omega) (d_succ_le_rowsN hn hnm) (by omega),
    seq_d hn hnm (Nat.sub_le n 1) le_rfl (by omega) hi]

/-- For even `n`, the two widths give the same table. -/
theorem tableN_eq_table (h : 2 ∣ n) (ℓ i : ℕ) : tableN n ℓ i = table n ℓ i := by
  rw [tableN, table, show width n = n by unfold width; omega]

end Canons
