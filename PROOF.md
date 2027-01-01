# Paper proof

This is the proof that the Lean files follow, step by step. Each statement names the Lean lemma
that formalises it. Nothing here is needed to trust the results: the Lean kernel checks them. The
text was written with AI assistance and has not been reviewed by a mathematician.

It can be read without Lean. Sections 2, 5 and 6 carry the argument: the greedy algorithm
produces a sequence given by binomial coefficients, each row of the table is a sum of columns of
Pascal's triangle, and these columns are periodic modulo 2. The tools are elementary and known.

Numbers such as 7.4.11 refer to the thesis: H. Caure, *Canons rythmiques et pavages modulaires*,
Université Pierre et Marie Curie, 2016, HAL tel-01338353.

## 0. Setting

All computations on 0s and 1s are modulo 2. `C(t, c)` is the binomial coefficient, with
`C(t, c) = 0` when `t < c`. Fix an integer `n ≥ 2`.

**The algorithm (Algorithm 1 of the thesis, §4.2, for `p = 2`).** The rhythmic pattern is
`A = {0, 1, n}`. A set `B` of entries being given, the **cover** of a beat `i` is the number of
pairs `(a, b)` in `A × B` with `a + b = i`, modulo 2: the parity of the number of notes on beat
`i` when the pattern is played from each entry. Start with `B = {0}` and repeat: let `i` be the
first beat whose cover is not 1; if `i = max B + max A + 1`, stop; otherwise add `i` to `B`.
The result is `B(n)`. Lean: `cover`, `firstGap`, `step`, `Stops`, `entries` in `Defs.lean`.

**The word and the table.** `b(n)` is the word of length `max B(n) + 1` whose letter `j` is 1 if
`j` is an entry and 0 otherwise. The table `T(n)` is `b(n)` written from left to right, then
from top to bottom, on `w` columns, the last row being completed with 0s (as in Example 7.1.19,
where `T(2) = (1 0)` while `b(2) = 1`). Rows are numbered from 1, as in the thesis. Two widths
are considered:

- `w = 2⌊n/2⌋`, that is `n` for even `n` and `n − 1` for odd `n` (Remark 7.1.17,
  Definition 7.1.18). Lean: `width`, `rows`, `table`.
- `w = n` for every `n` (one reading of the code of Appendix 9.2.2). Lean: `rowsN`, `tableN`.

All that the proofs use is `n − 1 ≤ w ≤ n`.

**Template and `d`.** `G(ℓ) = 2^(⌊log₂ ℓ⌋ + 1)` is the smallest power of 2 greater than `ℓ`
(Definition 7.4.1, the *gabarit*; Lean: `template`). For `n < m`, `d(m, n) = 2^ν`, where `2^ν`
is the largest power of 2 dividing `m − n` (Definition 7.4.15; Lean: `d`).

## 1. A sequence with a closed form (`Sequence.lean`)

Define, for `j ≥ 0`,

> `s(j) = Σ_{k ≥ 0} C(j + k + 1 − nk, k + 1)  mod 2`,

where a negative `j + k + 1 − nk` is replaced by 0. The terms with `k > j` are zero, so the sum
is finite (`term_eq_zero`). This is the coefficient of `x^j` in `Σ_k x^{nk} / (1 − x)^{k+2}`,
and modulo 2 the coefficient of `x^j` in `1 / ((1 + x)(1 + x + x^n))` (`series_seq` in
`Series.lean`; the proofs below do not use it). Lean: `count` (in `ℕ`) and `seq` (modulo 2).

**1.1 Recurrence (`count_succ`, `seq_succ`).** `s(0) = 1` and

> `s(j + 1) = s(j) + 1 + s(j + 1 − n)`,

the last term being absent when `j + 1 < n`. This holds already in `ℕ`, before reducing modulo
2. By Pascal's rule, term by term,
`C(j + k + 2 − nk, k + 1) = C(j + k + 1 − nk, k + 1) + C(j + k + 1 − nk, k)`; when the
subtraction is truncated both sides are 0, because then `k ≥ 1`. The sum of the first terms is
`s(j)`. In the sum of the second terms, `k = 0` gives 1, and `k ≥ 1` gives, after replacing `k`
by `k + 1`, `Σ_k C((j + 1 − n) + k + 1 − nk, k + 1)`, which is `s(j + 1 − n)` if `j + 1 ≥ n`
and 0 otherwise.

In particular `s(j + n) = s(j + n − 1) + 1 + s(j)` (`seq_add_self`), which also reads
`s(j) = s(j + n) + s(j + n − 1) + 1`: the recurrence can be run backwards.

## 2. The greedy algorithm produces `s` (`Greedy.lean`)

Call **initial segment up to `e`** the set of `j ≤ e` with `s(j) = 1` (Lean: `upTo`).

**2.1 (`cover_pattern`, `cover_upTo`).** For any `B`, the cover of beat `i` is
`[i ∈ B] + [i − 1 ∈ B] + [i − n ∈ B]`. Let `B` be the initial segment up to `e`, and suppose
`s(j) = 0` for `e < j < i`. Then the cover of `i` is 1 if `i ≤ e`, and `s(i) + 1` if `i > e`.
Indeed, for the beats `j < i`, being in `B` is the same as `s(j) = 1`. If `i ≤ e`, the cover is
`s(i) + s(i − 1) + s(i − n)`, which is 1 by the recurrence. If `i > e`, the cover is
`s(i − 1) + s(i − n)`, which is `s(i) + 1` by the recurrence.

**2.2 (`firstGap_upTo`, `step_eq_upTo`, `exists_step_eq_upTo`).** So the first beat whose
cover is not 1, after the initial segment up to `e`, is the next `i > e` with `s(i) = 1`. There
is always one (`exists_next`): if `s` were 0 after `e`, the recurrence at `j = e + 1` would give
`0 = 0 + 1 + 0`. By induction, every state of the algorithm is an initial segment of `s` ending
with an entry, and every initial segment of `s` is a state of the algorithm.

**2.3 The stopping condition (`stops_iff`).** In a state that is the initial segment up to an
entry `e`, the algorithm stops if and only if the next entry is `e + n + 1`, that is,
`s(j) = 0` for `e < j ≤ e + n`. One direction is 2.2. For the other, if `s(e + 1) = … =
s(e + n) = 0`, the recurrence gives `s(e + n + 1) = 0 + 1 + 0 = 1`.

## 3. The algorithm stops (`Period.lean`, `stops_entries`)

We need an entry followed by `n` zeros of `s`.

**3.1 (`exists_period`).** The blocks `(s(j), …, s(j + n − 1))` take finitely many values, so two
of them, at ranks `a < b`, are equal. Since the recurrence runs backwards (1.1), the blocks at
ranks `a − 1` and `b − 1` are equal too (`block_pred`), and so on down to rank 0: the first
block comes back at rank `N = b − a > 0`, that is, `s(N + i) = s(i)` for `0 ≤ i < n`.

**3.2 (`le_period`).** `N ≥ n`. Otherwise `n − N` and `n − N − 1` are in `[0, n)`, so
`s(n) = s(n − N)` and `s(n − 1) = s(n − N − 1)`. Below `n` the recurrence is `s(j + 1) = s(j) +
1`, so `s(n − N) = s(n − N − 1) + 1`, hence `s(n) = s(n − 1) + 1`. But the recurrence at `n`
says `s(n) = s(n − 1) + 1 + s(0) = s(n − 1)`.

**3.3 (`zeros_before_period`).** `s(N − n) = … = s(N − 1) = 0`. For `1 ≤ i < n`, compare the
recurrence at rank `N + i`, which is `s(N + i) = s(N + i − 1) + 1 + s(N + i − n)`, with the one
at rank `i`, which is `s(i) = s(i − 1) + 1`. Since `s(N + i) = s(i)` and `s(N + i − 1) =
s(i − 1)`, we get `s(N + i − n) = 0`. For `i = 0`: `s(N) = s(N − 1) + 1 + s(N − n)`, with
`s(N) = s(0) = 1` and `s(N − 1) = 0`, so `s(N − n) = 0`.

**3.4 (`exists_last_entry`, `exists_end`).** Since `s(0) = 1`, there is a last entry `e` before
`N − n`. It is followed by zeros up to `N − 1`, and `N − 1 ≥ e + n`. By 2.2 and 2.3 the
algorithm reaches the initial segment up to `e` and its stopping condition holds there, so the
algorithm stops, at the first state where the condition holds. Hence (`entries_spec`):

> `B(n)` is the initial segment of `s` up to an entry `e`, and `s(j) = 0` for `e < j ≤ e + n`.

## 4. The finite table is the top of an infinite one (`getD_word`, `table_eq_seq`)

Write the whole sequence `s` on `w` columns: row `L`, counted from 0, is
`i ↦ s(Lw + i)`, `0 ≤ i < w`. The finite table `T(n)` is the top of this infinite table. For a
position `p ≤ e` this is the definition of `b(n)`. The 0s added to complete the last row are at
positions `p` with `e < p ≤ e + w − 1 ≤ e + n`, where `s(p) = 0` by section 3. So:

> for every row `ℓ ≥ 1` that exists in the finite table, and every `i < w`, the entry of row
> `ℓ` and column `i` is `s((ℓ − 1)w + i)`.

This deals at once with the end of the canon and with the incomplete last row. From now on we
work in the infinite table, where no hypothesis on the existence of rows is needed.

## 5. A row is a sum of columns of Pascal's triangle (`seq_row`)

For `0 ≤ i < w` and `n − 1 ≤ w ≤ n`,

> `s(Lw + i) = Σ_{k=0}^{L} C(Lw + i + k + 1 − nk, k + 1)`,

with no truncation. Indeed, for `k ≤ L`, `nk ≤ Lw + k` because `(n − 1)k ≤ (n − 1)L ≤ wL`
(`pos_le`); and for `k ≥ L + 1` the term is 0, because `Lw + i + k + 1 − nk < k + 1` (use
`w ≤ n` and `i < w`).

So the term `k` of row `L` is column `k + 1` of Pascal's triangle, read at the heights
`t_k + i`, where `t_k = Lw + k + 1 − nk`, as `i` runs along the row. Nothing special happens for
odd `n`: the width only shifts the heights.

## 6. Columns of Pascal's triangle modulo 2 (`Binomial.lean`)

Modulo 2, `(1 + X)^{2^a} = 1 + X^{2^a}`. Multiplying by `(1 + X)^t` and reading the coefficient
of `X^c` (`choose_add_two_pow`):

> `C(t + 2^a, c) ≡ C(t, c) + [2^a ≤ c] · C(t, c − 2^a)  (mod 2)`.

Hence three facts.

- **(a) (`choose_add_mul_two_pow`).** If `c < 2^a`, column `c` has period `2^a`:
  `C(t + q·2^a, c) ≡ C(t, c)`.
- **(b) (`choose_add_mul_two_pow_self`).** Column `2^a` changes value at every step of `2^a`:
  `C(t + q·2^a, 2^a) ≡ C(t, 2^a) + q`, since `C(t, 0) = 1`.
- **(c) (`sum_range_choose_two_pow`).** If `c < 2^a`, the sum of column `c` over one period is
  `Σ_{i < 2^a} C(t + i, c) ≡ [c + 1 = 2^a]`. Indeed the sum is `C(t + 2^a, c + 1) − C(t, c + 1)`
  (`sum_range_choose_add`), and by the displayed formula this is `[2^a ≤ c + 1] · C(t, c + 1 −
  2^a)`; as `c + 1 ≤ 2^a`, it is `C(t, 0) = 1` if `c + 1 = 2^a` and 0 otherwise.

Fact (a) is classical. The minimum period of `t ↦ C(t, c)` modulo 2 is `2^b` for
`2^(b−1) ≤ c < 2^b`; this is a theorem of Zabek (1956), which we know through Kwong (1989,
Corollary 3.4).

## 7. Conjecture 7.4.12 (`seq_add_two_pow`, `row_mod_template`)

Take row `ℓ = L + 1` and `2^a = G(ℓ) > ℓ`. The columns involved in section 5 are
`c = k + 1 ≤ L + 1 < 2^a`. By (a) each term is unchanged when `i` is replaced by `i + 2^a`, as
long as `i + 2^a < w`. So the row is its prefix of size `G(ℓ)` repeated: entry `i` equals entry
`i mod G(ℓ)`. If `G(ℓ) ≥ w` there is nothing to prove.

## 8. Conjecture 7.4.11 (`sum_seq_two_pow`, `odd_card_row`)

Take row `ℓ = L + 1` and `2^a = G(ℓ)`, and suppose `G(ℓ) ≤ w`, so that the row has a prefix of
size `G(ℓ)`. The number of 1s in this prefix is, modulo 2,

> `Σ_{k=0}^{L} Σ_{i < 2^a} C(t_k + i, k + 1)`,

and by (c) the inner sum is `[k + 2 = 2^a]`. Since `k + 2 ≤ L + 2 ≤ 2^a`, only `k = L` can
contribute, and it does if and only if `L + 2 = 2^a`, that is, `ℓ + 1 = G(ℓ)`. This happens
exactly when `ℓ = 2^j − 1` for some `j ≥ 1`.

## 9. Conjecture 7.4.16 (`seq_eq_of_lt_d`)

Let `m = n + D` with `D > 0`, and write `D = q·2^ν` with `q` odd, so `d(m, n) = 2^ν` (`d_spec`).
Let `w` be the width for `n` and `w'` the width for `m`. We compare the rows `L < 2^ν` (numbered
`ℓ = L + 1 ≤ d`) of the two infinite tables, on the first `w` columns.

If `ν = 0`, only `L = 0` is concerned, and row 0 is `s(i) = C(i + 1, 1) = i + 1` whatever `n`.

If `ν ≥ 1`, `D` is even and `w' = w + D`: for Definition 7.1.18 because `n` and `m` have the
same parity, and for `n` columns always. Then the height of term `k` in row `L` becomes
(`pos_add`)

> `L(w + D) + i + k + 1 − (n + D)k = (Lw + i + k + 1 − nk) + D(L − k)`,

so it moves by `D(L − k) = q(L − k)·2^ν`. The term `k = L` does not move. A term `k < L` is in
column `k + 1 ≤ L < 2^ν`, which has period `2^ν` by (a), so its value does not change. The two
rows agree.

## 10. Conjecture 7.4.18 when the widths differ by `m − n` (`seq_d`)

Same notation, with `w' = w + D`: this holds for Definition 7.1.18 when `m − n` is even, and for
`n` columns always. Take row `L = 2^ν` (numbered `d + 1`). Heights move by `q(2^ν − k)·2^ν`, as
above.

- The term `k = 2^ν` does not move.
- A term `k ≤ 2^ν − 2` is in a column `k + 1 < 2^ν`: unchanged by (a).
- The term `k = 2^ν − 1` is in column `2^ν` and its height moves by `q·2^ν` with `q` odd: its
  value changes by (b).

So exactly one term changes, in every column `i < w`: the row of `m` is, on the first `w`
columns, the row of `n` with 0s and 1s swapped.

## 11. Conjecture 7.4.18 with Definition 7.1.18 and different parities (`seq_row_two`)

If `m − n` is odd, `d(m, n) = 1` and the conjecture compares rows 2. With Definition 7.1.18 the
widths of `T(n)` and `T(m)` then differ by `m − n ± 1`, not by `m − n`, and section 10 does not
apply. In fact the statement fails: by section 5, the entry in row 2 (`L = 1`) and column 1 is

> `s(w + 1) = C(w + 2, 1) + C(w + 3 − n, 2)`,

which is `(n + 2) + 3` for even `n` (`w = n`) and `(n + 1) + 1` for odd `n` (`w = n − 1`): odd in
both cases. So the entry is 1 in every table, and rows 2 of `T(n)` and `T(m)` are never
opposite in column 1 (`conjecture_7_4_18_mixed_parity`). Example: row 2 of `T(4)` is `0110` and
row 2 of `T(5)`, on 4 columns, is `1100` (`conjecture_7_4_18_four_five`). On 5 columns, row 2 of
the table of 5 is `10011`, whose first four letters are the opposite of `0110`, as section 10
says.

## 12. How many rows the table has (`Order.lean`)

The statements on two tables speak of row `d(m, n) + 1` of `T(m)`. It always exists.

**12.1 The canon gives a divisibility (`trinomial_dvd`).** Let `e` be the last entry and
`B(x) = Σ_{j ≤ e} s(j) x^j` over the field with two elements. Then

> `B(x)·(1 + x + x^n) = 1 + x + … + x^{e+n}`.

Coefficient by coefficient this is the recurrence of 1.1 for the ranks up to `e + n` (where
`s` vanishes after `e`, by section 3), and 0 beyond. This is the statement that the canon
tiles: every beat from 0 to `e + n` has cover 1. Multiplying by `x − 1`, the trinomial
`1 + x + x^n` divides `x^N − 1` with `N = e + n + 1`.

**12.2 A lower bound on the order (`order_trinomial`).** If `P = 1 + x + x^n` divides `x^N − 1`
over the field with two elements, with `N ≥ 1`, then `N ≥ n² − n + 1`. This is Theorem 1 of
G. D. Nguyen (arXiv:2408.14820), with the same proof; it is reproved in Lean because Mathlib
does not have it. Modulo `P`, `x^n = 1 + x`. Write `N = qn + r` with `0 ≤ r < n`, and suppose
`N ≤ n(n − 1)`. Then `q ≤ n − 1`, and `q ≤ n − 2` if `r > 0`.

- If `r = 0`: `(1 + x)^q = 1` modulo `P`. Both sides have degree `< n`, so they are equal as
  polynomials. At `x = 1` this forces `q = 0`, so `N = 0`.
- If `r > 0`: `(1 + x)^q x^r = 1` modulo `P`; multiplying by `x^{n−r}` gives
  `(1 + x)^{q+1} = x^{n−r}` modulo `P`. Both sides have degree `≤ n − 1`, so they are equal as
  polynomials. At `x = 1` this reads `0 = 1`.

**12.3 (`pred_le_sup_div`, `pred_le_rows`, `d_succ_le_rows`).** So `e + n + 1 ≥ n² − n + 1`,
that is `e ≥ (n − 2)n ≥ (n − 2)w`, and the table of `n` has `⌊e/w⌋ + 1 ≥ n − 1` rows, for both
widths. For `n < m`, `d(m, n) ≤ m − n ≤ m − 2`, so `d(m, n) + 1 ≤ m − 1`: row `d(m, n) + 1`
exists in the table of `m`.

The same row may be missing in the table of `n`: `T(2)` has one row, and `d(4, 2) + 1 = 3`. This
is why the statements assume that the row exists in `T(n)`.

## 13. The statements on finite tables

Sections 4 and 12 turn the statements of sections 7 to 11 on the infinite table into statements
on `T(n)`, for each of the two widths:

| Section | Definition 7.1.18 | `n` columns for every `n` |
|---|---|---|
| 8 | `conjecture_7_4_11` | `conjecture_7_4_11_columns` |
| 7 | `conjecture_7_4_12` | `conjecture_7_4_12_columns` |
| 9 | `conjecture_7_4_16` | `conjecture_7_4_16_columns` |
| 10 | `conjecture_7_4_18_even` (`m − n` even) | `conjecture_7_4_18_columns` |
| 11 | `conjecture_7_4_18_mixed_parity`, `conjecture_7_4_18_four_five` | |

Small cases need no separate treatment: `n = 2` (`T(2) = (1 0)`, one row) and `n = 3` (two rows)
are covered by the general argument. For `m = n` the thesis does not define `d`; the Lean
statements on two tables assume `n < m`.
