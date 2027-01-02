# Four conjectures on rhythmic canons modulo 2, in Lean 4

The proofs and the code were produced with AI agents (Claude) and checked by Lean. No mathematician has reviewed them.

Lean 4 proofs of the four conjectures that close chapter 7 of Hélianthe Caure's PhD thesis
*Canons rythmiques et pavages modulaires* (Université Pierre et Marie Curie, 2016,
[HAL tel-01338353](https://theses.hal.science/tel-01338353)): Conjectures 7.4.11, 7.4.12, 7.4.16
and 7.4.18, on the tables `T(n)` of the rhythmic canons modulo 2 with pattern `{0, 1, n}`.

The thesis gives two widths for the table `T(n)` when `n` is odd. Conjectures 7.4.11, 7.4.12 and
7.4.16 hold for both. Conjecture 7.4.18 holds for one of them; for the other it holds when
`m − n` is even. The result is elementary and the tools are known: the periods of the columns
of Pascal's triangle modulo 2, and a lower bound on the order of a trinomial.

## The question, in plain words

A **rhythmic pattern** is a set of beats on which a voice plays a note. Take `A = {0, 1, 4}`: a
note on the beat where the voice enters, one on the next beat, one three beats later. A
**canon** is made of several voices that play the same pattern, each entering on its own beat.
The set `B` of these beats is the pattern of **entries**.

In a canon **modulo 2**, every beat must carry an odd number of notes. The thesis builds such a
canon with a greedy algorithm (its Algorithm 1): the first voice enters on beat 0; then, again
and again, look for the first beat that does not carry an odd number of notes and let a voice
enter there. Stop when that beat comes just after the last note of the last voice.

**The example.** For `A = {0, 1, 4}` the algorithm returns `B = {0, 2, 5, 6, 8, 9, 10}`, and the
15 beats from 0 to 14 carry 1 or 3 notes each:

```
beat       0  1  2  3  4  5  6  7  8  9 10 11 12 13 14
entry 0    x  x  .  .  x
entry 2          x  x  .  .  x
entry 5                   x  x  .  .  x
entry 6                      x  x  .  .  x
entry 8                            x  x  .  .  x
entry 9                               x  x  .  .  x
entry 10                                 x  x  .  .  x
notes      1  1  1  1  1  1  3  1  1  3  3  1  1  1  1
```

Write a 1 on each beat where a voice enters and a 0 elsewhere: this is the word
`b(4) = 10100110111`. Now write this word on 4 columns, completing the last row with a 0:

```
T(4) =  1 0 1 0
        0 1 1 0
        1 1 1 0
```

The same can be done for every pattern `A(n) = {0, 1, n}`, `n ≥ 2`. The canons get long (32 767
beats for `n = 15`), but their tables `T(n)` show regularities, and the thesis states four of
them as conjectures. On `T(4)`:

- each row is a short word repeated: `10` in row 1, and the whole row in rows 2 and 3. The
  length of this word for row `ℓ` is `G(ℓ)`, the smallest power of 2 greater than `ℓ`
  (Conjecture 7.4.12);
- this short word has an odd number of 1s exactly in the rows 1, 3, 7, 15, …: here `10` and
  `1110` have an odd number of 1s, and `0110` an even number (Conjecture 7.4.11);
- the tables of two different patterns start with the same rows: the first `d` rows of `T(n)`
  begin the first `d` rows of `T(m)`, where `d` is the largest power of 2 dividing `m − n`
  (Conjecture 7.4.16);
- and in row `d + 1` they are opposite: every 0 of `T(n)` faces a 1 of `T(m)` and every 1 a 0
  (Conjecture 7.4.18).

## The conjectures as they were stated

The definitions used, from the thesis:

> **Définition 7.4.1.** Le gabarit est la fonction G : ℕ* → ℕ* définie par
> G(n) = 2^(⌊log₂(n)⌋+1). On prolonge par convention la fonction à 0 par G(0) = 1.

> **Définition 7.4.15.** Soient m, n ∈ ℕ tels que m ≥ n ≥ 2, on note d(m, n) = 2^(ν₂(m−n)) où
> ν₂ est la valuation 2-adique […].

The four conjectures, in the order of the thesis, each followed by our translation:

> **Conjecture 7.4.11.** Pour tout n ≥ 2 et tout k ∈ ℕ*, le mot préfixe de taille G(m) écrit sur
> la ligne m du tableau T(n) a un nombre pair de 1 si m ≠ 2^k − 1 et un nombre impair sinon.

*For all n ≥ 2 and all k ∈ ℕ\*, the prefix of size G(m) of the word written on row m of the
table T(n) has an even number of 1s if m ≠ 2^k − 1 and an odd number otherwise.*

> **Conjecture 7.4.12.** Pour tout n ≥ 2, et m ∈ ℕ*, le mot sur la ligne m du tableau T(n) est
> la concaténation autant de fois que nécessaire pour remplir la ligne de son préfixe de taille
> G(m).

*For all n ≥ 2 and m ∈ ℕ\*, the word on row m of the table T(n) is the concatenation, as many
times as needed to fill the row, of its prefix of size G(m).*

> **Conjecture 7.4.16.** Soient m, n ∈ ℕ tels que m ≥ n ≥ 2, alors les d(m, n) premières lignes
> du tableau T(n) sont des préfixes des d(m, n) premières lignes du tableau T(m).

*Let m, n ∈ ℕ with m ≥ n ≥ 2; then the first d(m, n) rows of the table T(n) are prefixes of the
first d(m, n) rows of the table T(m).*

> **Conjecture 7.4.18.** Soient m, n ∈ ℕ tels que m ≥ n ≥ 2, alors la ligne d(m, n) + 1 du
> tableau T(n) contient un mot dont le conjugué est un préfixe du mot sur la ligne d(m, n) + 1
> du tableau T(m).

*Let m, n ∈ ℕ with m ≥ n ≥ 2; then row d(m, n) + 1 of the table T(n) contains a word whose
conjugate is a prefix of the word on row d(m, n) + 1 of the table T(m).* The conjugate of a word
swaps its 0s and 1s (Example 7.4.19 of the thesis).

The thesis proves the statement of 7.4.12 for the tables `T(2^k)` (its Theorem 7.4.8). For
general `n` it sketches proofs of 7.4.12, 7.4.16 and 7.4.18 assuming 7.4.11, and keeps the word
"conjecture" for all four. Here the four are proved directly; 7.4.11 is not used as a lemma for
the others.

## Results

| Statement of the thesis | Table of Definition 7.1.18 | Table with `n` columns for every `n` |
|---|---|---|
| Conjecture 7.4.11 | true: [`conjecture_7_4_11`](Canons/Conjectures.lean#L86) | true: [`conjecture_7_4_11_columns`](Canons/Columns.lean#L41) |
| Conjecture 7.4.12 | true: [`conjecture_7_4_12`](Canons/Conjectures.lean#L72) | true: [`conjecture_7_4_12_columns`](Canons/Columns.lean#L31) |
| Conjecture 7.4.16 | true: [`conjecture_7_4_16`](Canons/Conjectures.lean#L104) | true: [`conjecture_7_4_16_columns`](Canons/Columns.lean#L55) |
| Conjecture 7.4.18 | true when `m − n` is even: [`conjecture_7_4_18_even`](Canons/Conjectures.lean#L125); fails when `m − n` is odd: [`conjecture_7_4_18_mixed_parity`](Canons/Conjectures.lean#L171), example [`conjecture_7_4_18_four_five`](Canons/Conjectures.lean#L187) | true: [`conjecture_7_4_18_columns`](Canons/Columns.lean#L67) |

For instance, with `n` columns for every `n`:

```lean
theorem conjecture_7_4_11_columns (hn : 2 ≤ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ rowsN n)
    (hG : template ℓ ≤ n) :
    Odd ((range (template ℓ)).filter fun i => tableN n ℓ i = 1).card ↔
      ∃ k, 1 ≤ k ∧ ℓ = 2 ^ k - 1

theorem conjecture_7_4_18_columns (hn : 2 ≤ n) {m : ℕ} (hnm : n < m)
    (hℓn : d m n + 1 ≤ rowsN n) {i : ℕ} (hi : i < n) :
    tableN m (d m n + 1) i = tableN n (d m n + 1) i + 1
```

The entries of the tables are in `ZMod 2`, so `+ 1` swaps 0 and 1.

The definitions are in [`Defs.lean`](Canons/Defs.lean), 88 lines. They follow the thesis and use
no formula: [`cover`](Canons/Defs.lean#L27), [`firstGap`](Canons/Defs.lean#L31),
[`step`](Canons/Defs.lean#L36) and [`Stops`](Canons/Defs.lean#L42) are the lines of
Algorithm 1, [`entries`](Canons/Defs.lean#L48) is the set `B(n)` it returns,
[`word`](Canons/Defs.lean#L52) is `b(n)`, [`table`](Canons/Defs.lean#L66) and
[`tableN`](Canons/Defs.lean#L76) are the two tables, [`template`](Canons/Defs.lean#L81)
is `G` (the *gabarit*) and [`d`](Canons/Defs.lean#L86) is `d(m, n)`. That Algorithm 1 stops for
these patterns is a theorem ([`stops_entries`](Canons/Greedy.lean#L180)).
[`Check.lean`](Canons/Check.lean) checks the definitions against the example of the thesis
(`B(4)`, `b(4)` and `T(4)` above). The entry point is
[`Canons/Conjectures.lean`](Canons/Conjectures.lean).

## The two table widths, and Conjecture 7.4.18

For even `n`, `T(n)` has `n` columns. For odd `n`, the thesis gives two widths:

- **`n − 1` columns.** Remark 7.1.17 sets `m = 2⌊n/2⌋` and writes `b(n)` "dans un tableau T(n)
  ayant m colonnes", and Definition 7.1.18 defines `T(n)` with these `m` columns.
- **`n` columns.** The code of Appendix 9.2.2, which returns the prefix of size `G(r)` of row
  `r`, takes the row from position `(r − 1)·max A = (r − 1)·n` of `b(n)`. This is our reading of
  that code, not a definition of the thesis. Remark 7.4.13, on 7.4.12 for "n quelconque", also
  divides `n` itself by `G(m)`. The introduction announces the conjectures for the tables
  `T(2n)` only, where the two widths agree.

We formalised both, and all four conjectures in both:

- Conjectures 7.4.11, 7.4.12 and 7.4.16 hold for both widths.
- **Conjecture 7.4.18 holds with `n` columns for every `n`**, for all `m > n ≥ 2`.
- With the `n − 1` columns of Definition 7.1.18, it holds when `m − n` is even. When `m − n` is
  odd, `d(m, n) = 1` and the statement compares rows 2; these two rows have the same entry, a 1,
  in column 1, for all such `n` and `m`, so they are not opposite. Example: row 2 of `T(4)` is
  `0110`, row 2 of `T(5)` on 4 columns is `1100`. On 5 columns, row 2 of the table of 5 is
  `10011`, which starts with `1001`, the opposite of `0110`.

So the statement of 7.4.18 is true as written for one of the two widths found in the thesis.

## Added hypotheses, and why

The Lean statements add a few hypotheses to the text of the conjectures. Each docstring says
which, next to the original statement.

- **The row exists.** `1 ≤ ℓ` and `ℓ ≤ rows n`: a finite table has no other row. The thesis does
  not say it. For two tables `T(n)` and `T(m)` with `n < m`, this is assumed for `T(n)` only:
  `T(m)` has at least `m − 1` rows ([`pred_le_rows`](Canons/Order.lean#L164)), hence
  every row up to `d(m, n) + 1` ([`d_succ_le_rows`](Canons/Order.lean#L175)). For
  `T(n)` the hypothesis cannot be removed: `d(10, 2) = 8` and `T(2)` has one row.
- **The last row is completed with 0s**, as in the examples of the thesis (`T(2) = (1 0)` while
  `b(2) = 1`). The conjectures are proved for the completed rows.
- **7.4.11: the prefix exists.** `template ℓ ≤ width n`, that is `G(ℓ)` is at most the number of
  columns; otherwise the row has no prefix of size `G(ℓ)`. We read "a un nombre pair de 1 si
  m ≠ 2^k − 1 et un nombre impair sinon" as: the number of 1s is odd if and only if `m` is of
  the form `2^k − 1` with `k ≥ 1`.
- **7.4.12** needs nothing else: when `G(ℓ)` exceeds the width the statement is empty, as in the
  proof of Theorem 7.4.8 of the thesis.
- **7.4.16 and 7.4.18: `n < m`.** The thesis allows `m = n`, but `d(n, n)` is not defined there
  (`ν₂(0) = ∞`).
- **7.4.18 with Definition 7.1.18: `m − n` even**, see the previous section.

## Idea of the proof

Let `s(j) = Σ_k C(j + k + 1 − nk, k + 1) mod 2`, a sum of binomial coefficients (the
coefficient of `x^j` in `1 / ((1 + x)(1 + x + x^n))` modulo 2).

1. **The greedy algorithm writes `s`.** By Pascal's rule, `s(j + 1) = s(j) + 1 + s(j + 1 − n)`,
   and this is exactly the rule by which the algorithm chooses the next entry. The sequence `s`
   contains `n` consecutive zeros after an entry (a pigeonhole argument), and the algorithm
   stops at the first such place. So the finite table, with its last row completed by 0s, is
   the top of the infinite table of `s`.
2. **A row is a sum of columns of Pascal's triangle.** The entry in column `i` of row `L + 1`
   is `Σ_{k ≤ L} C(t_k + i, k + 1)` for some heights `t_k`: the sum of the columns `1, …, L + 1`
   of Pascal's triangle, each read from its own height.
3. **These columns are periodic modulo 2.** Column `c` has period `2^a` as soon as `c < 2^a`,
   because `(1 + X)^(2^a) = 1 + X^(2^a)` modulo 2. This gives 7.4.12; summing over a period
   gives 7.4.11. Replacing `n` by `m` moves the height of term `k` by a multiple of `m − n`,
   hence by a multiple of the period for the first `d` rows (7.4.16), and by an odd number of
   half-periods for exactly one term of row `d + 1` (7.4.18).
4. **The rows exist.** The canon shows that `1 + x + x^n` divides `x^N − 1` modulo 2, where `N`
   is the length of the canon; a lower bound `N ≥ n² − n + 1` gives at least `n − 1` rows.

The full argument, readable without Lean, is in [PROOF.md](PROOF.md).

## What this does and does not say

- **Only the patterns `{0, 1, n}` and only modulo 2**, as in section 7.4 of the thesis. Nothing
  is said about the patterns `{0, 1, …, k, n}` or about other moduli.
- **The result is elementary.** Once the closed form `s` is written down, each conjecture is a
  few lines on Pascal's triangle modulo 2. The periodicity of its columns is a theorem of
  Zabek (1956), which we know through Kwong (1989); the bound on the order of the trinomial is
  Theorem 1 of Nguyen (2024). See [Related work](#related-work).
- **The thesis is not contradicted.** It states these four statements as conjectures and gives
  two widths for `T(n)` when `n` is odd; 7.4.18 is true as written for one of them, and the
  other three for both. The conditional proofs sketched in the thesis were not checked here.
- **The length of the canon is not determined.** It is governed by the order of `x` modulo
  `1 + x + x^n`; only the lower bound above is proved.
- **We did not find these proofs in the literature, and the search was incomplete.** See
  [Related work](#related-work) for what we read and what we could not read.

## What is proved, and what is only computed

- **Proved in Lean for all `n ≥ 2`:** everything in the table of results, that Algorithm 1
  stops, the link with the power series ([`series_seq`](Canons/Series.lean#L19)), and
  the number of rows. The statements on the infinite table
  ([`Rows.lean`](Canons/Rows.lean)) need no hypothesis on the existence of rows.
- **Proved in Lean by finite computation:** that the definitions give `B(2)`, `B(4)`, `b(4)` and
  `T(4)` as printed in the thesis ([`Check.lean`](Canons/Check.lean)), and the example `(4, 5)`.
  No `native_decide`.
- **Only computed, not proved in Lean:** `scripts/check_tables.py` runs the greedy algorithm for
  `2 ≤ n ≤ 16` and tests the statements on every existing row, for both widths. In particular,
  with Definition 7.1.18, 7.4.18 fails for each of the 49 pairs `n < m ≤ 16` of different
  parities where row 2 exists in `T(n)`; Lean proves this for all such pairs, the script only
  confirms it.

Every final theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Lean guarantees that the formal statements are proved; whether they say what the thesis means is for
the reader to judge. The definitions are short, and the question of the width of the table shows
that this judgement matters.

## Checking it yourself

```
lake exe cache get      # Mathlib binaries
lake build              # compiles everything and prints the axioms of the final theorems
python3 scripts/check_tables.py     # the tables, without Lean, a few seconds
```

Lean `v4.36.0` and Mathlib `v4.36.0` are pinned by `lean-toolchain` and `lake-manifest.json`.
`Canons/Check.lean` gathers the `#print axioms` lines and the example `T(4)`.
`scripts/check_tables.py` shares no code with the Lean files: it runs Algorithm 1 as written in
the thesis, builds the tables for both widths and tests the four statements row by row.

## Related work

We did not find a proof of these four conjectures in the literature. Our search was limited;
what we could not read is listed below.

- **The thesis.** H. Caure, *Canons rythmiques et pavages modulaires*, 2016
  ([HAL tel-01338353](https://theses.hal.science/tel-01338353)), chapter 7. We read chapter 7
  in full, and Algorithm 1 (§4.2) and Appendix 9.2.2, in a public archived copy. We did not
  look for a later erratum.
- **The article.** H. Caure, *From covering to tiling modulus p (Modulus p Vuza canons:
  generalities and resolution of the case {0, 1, 2^k} with p = 2)*
  ([arXiv:1505.06930](https://arxiv.org/abs/1505.06930)). It treats the patterns `{0, 1, 2^k}`;
  it has no statement for general `n`.
- **Pascal's triangle modulo 2.** Y. H. H. Kwong, *Minimum periods of binomial coefficients
  modulo M*, Fibonacci Quarterly 27-4 (1989), 348–351
  ([PDF](https://www.fq.math.ca/Scanned/27-4/kwong.pdf)), Corollary 3.4: the minimum period of
  `C(n, k)` modulo `p^N` is `p^(N+b−1)` for `p^(b−1) ≤ k < p^b`. Kwong attributes the result to
  S. Zabek, *Sur la périodicité modulo m des suites de nombres C(n, k)*, Ann. Univ. Mariae
  Curie-Skłodowska Sect. A 10 (1956). We use the case `p = 2`, `N = 1`, and reprove in Lean the
  part we need.
- **The order of the trinomial.** G. D. Nguyen, *The periods of infinitely many trinomials over
  GF(2)* ([arXiv:2408.14820](https://arxiv.org/abs/2408.14820)), Theorem 1: the period `e` of
  `x^h + x + 1` satisfies `e ≥ h² − h + 1`. Our [`order_trinomial`](Canons/Order.lean#L52)
  is this statement, with the same proof, redone in Lean because Mathlib does not have it.
- **Three later theses on neighbouring subjects**, searched by keyword in their extracted text,
  not read page by page: R. C. Gilblas, 2024
  ([tel-04634143](https://theses.hal.science/tel-04634143), periodic sequences and binomial
  coefficients modulo `p^ℓ`; a scanned copy, read through OCR); G. Lanzarotto, *Extended Vuza
  canons*, 2022 ([tel-03843916](https://theses.hal.science/tel-03843916)); M. Fernandez
  Rosales, 2025 ([tel-05626240](https://theses.hal.science/tel-05626240)). We found no mention
  of these conjectures in them.

**Not consulted:** M. Andreatta, *Tiling Canons as a key to approach open Mathematical
Conjectures?*, in *Mathemusical Conversations*
([hal-01461227](https://hal.science/hal-01461227)), of which we found no freely accessible
copy; Zabek's 1956 paper itself, cited here through Kwong; Google Scholar and Semantic Scholar.
The works citing the thesis were looked up in one citation index (OpenAlex) only. This list is
not complete.

Built on [Mathlib](https://github.com/leanprover-community/mathlib4).

## License

Apache-2.0, see [LICENSE](LICENSE). Copyright 2027 LeopoldTr.
