import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Multiplicity

/-!
# Rhythmic canons modulo 2 with pattern `{0, 1, n}`: definitions

Source: Hélianthe Caure, *Canons rythmiques et pavages modulaires*, PhD thesis, Université
Pierre et Marie Curie, 2016 (HAL tel-01338353), Algorithm 1 (§4.2) and chapter 7.

The definitions follow the thesis: the greedy algorithm as it is written, then the word `b(n)`
and the table `T(n)` drawn from it. No formal power series here: the link with the series
`1 / ((1 + x) (1 + x + x ^ n))` is a theorem (`Greedy`, `Series`).
-/

namespace Canons

open Finset

/-- Rhythmic pattern `A(n) = {0, 1, n}` (Definition 7.1.3). -/
def pattern (n : ℕ) : Finset ℕ := {0, 1, n}

/-- Number of notes, modulo 2, on beat `i` when the pattern `A` is played at each entry of
`B`: the number of pairs `(a, b)` of `A × B` such that `a + b = i`. This is letter `i` of the
word `c₂` of the thesis. -/
def cover (A B : Finset ℕ) (i : ℕ) : ZMod 2 :=
  ∑ a ∈ A, if a ≤ i ∧ i - a ∈ B then 1 else 0

/-- Line 4 of Algorithm 1: the first index `i` such that `c[i] ≠ 1` modulo 2. -/
noncomputable def firstGap (A B : Finset ℕ) : ℕ :=
  sInf {i | cover A B i ≠ 1}

/-- The pattern of entries after `t` passes through the loop of Algorithm 1, stopping
condition aside: start from `B = {0}` (line 1), and each pass adds the first gap (line 6). -/
noncomputable def step (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 => insert (firstGap A (step A t)) (step A t)

/-- Line 5 of Algorithm 1: after `t` passes, the first gap is `max B + max A + 1`, and the
algorithm stops. -/
def Stops (A : Finset ℕ) (t : ℕ) : Prop :=
  firstGap A (step A t) = (step A t).sup id + A.sup id + 1

/-- The pattern of entries `B(n)` returned by Algorithm 1 for `A(n)` (Definition 7.1.3): the
state at the first pass where the stopping condition holds. The algorithm does stop:
`stops_entries`. -/
noncomputable def entries (n : ℕ) : Finset ℕ :=
  step (pattern n) (sInf {t | Stops (pattern n) t})

/-- The word `b(n)`: letter `j` is 1 if `j` is an entry, for `j` from 0 to `max B(n)`. -/
noncomputable def word (n : ℕ) : List (ZMod 2) :=
  (List.range ((entries n).sup id + 1)).map fun j => if j ∈ entries n then 1 else 0

/-- Number of columns of the table `T(n)`: `n` if `n` is even, `n - 1` otherwise
(Remark 7.1.17). -/
def width (n : ℕ) : ℕ := 2 * (n / 2)

/-- Number of rows of the table `T(n)`; the last one may be incomplete. -/
noncomputable def rows (n : ℕ) : ℕ := (entries n).sup id / width n + 1

/-- The table `T(n)` (Definition 7.1.18): the word `b(n)` written from left to right, then
from top to bottom, on `width n` columns. `table n ℓ i` is the entry of row `ℓ`, counted from 1
as in the thesis, and of column `i`, counted from 0. The last row is completed with 0s, as in
Example 7.1.19 (`T(2) = (1 0)`, last row `1 1 1 0` of `T(4)`). -/
noncomputable def table (n ℓ i : ℕ) : ZMod 2 :=
  (word n).getD ((ℓ - 1) * width n + i) 0

/-- Variant: number of rows when `b(n)` is written on `n` columns for every `n`, one reading
of the code of Appendix 9.2.2 of the thesis (`gabarit`, which takes row `r` from position
`(r - 1) * max A`). For even `n` this is `rows n`. -/
noncomputable def rowsN (n : ℕ) : ℕ := (entries n).sup id / n + 1

/-- Variant: the table with `n` columns for every `n` (Appendix 9.2.2), completed with 0s.
For even `n` this is `table n`. -/
noncomputable def tableN (n ℓ i : ℕ) : ZMod 2 :=
  (word n).getD ((ℓ - 1) * n + i) 0

/-- The template (*gabarit*) `G(ℓ) = 2 ^ (⌊log₂ ℓ⌋ + 1)`, with `G(0) = 1`
(Definition 7.4.1). -/
def template (ℓ : ℕ) : ℕ := if ℓ = 0 then 1 else 2 ^ (Nat.log 2 ℓ + 1)

/-- `d(m, n) = 2 ^ ν₂(m - n)` (Definition 7.4.15), where `ν₂` is the 2-adic valuation, here
`multiplicity 2`. The thesis sets `ν₂(0) = ∞`, so `d(n, n)` has no value there; here
`d n n = 2`, a conventional value, and the statements that use `d` assume `n < m`. -/
noncomputable def d (m n : ℕ) : ℕ := 2 ^ multiplicity 2 (m - n)

end Canons
