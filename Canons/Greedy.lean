import Mathlib.Data.List.GetD
import Canons.Defs
import Canons.Period

/-!
# The greedy algorithm produces the sequence `seq n`

For `n ≥ 2`, the states of Algorithm 1 are the initial segments of `seq n` (`step_eq_upTo`),
the algorithm stops (`stops_entries`), and it stops on an entry followed by `n` zeros of the
sequence (`entries_spec`). The entries of the table `T(n)`, including those added to complete
the last row, are therefore values of the sequence (`getD_word`, `table_eq_seq`,
`tableN_eq_seq`).
-/

namespace Canons

open Finset

variable {n : ℕ}

/-- The entries of rank at most `e`: the `j ≤ e` such that `seq n j = 1`. -/
def upTo (n e : ℕ) : Finset ℕ := (range (e + 1)).filter fun j => seq n j = 1

theorem mem_upTo {e j : ℕ} : j ∈ upTo n e ↔ j ≤ e ∧ seq n j = 1 := by
  simp [upTo]

theorem ite_eq_self (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  revert x; decide

theorem ite_mem_upTo {e j : ℕ} (h : j ≤ e ∨ seq n j = 0) :
    (if j ∈ upTo n e then (1 : ZMod 2) else 0) = seq n j := by
  rcases h with h | h
  · simp only [mem_upTo, h, true_and, ite_eq_self]
  · simp [mem_upTo, h]

theorem cover_pattern (hn : 2 ≤ n) (B : Finset ℕ) (i : ℕ) :
    cover (pattern n) B i = (if i ∈ B then 1 else 0) +
      ((if 1 ≤ i ∧ i - 1 ∈ B then 1 else 0) + if n ≤ i ∧ i - n ∈ B then 1 else 0) := by
  unfold cover pattern
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
  simp

/-- The cover by an initial segment of the sequence: 1 up to rank `e`, then, as long as only
zeros of the sequence are met, `seq n i + 1`. -/
theorem cover_upTo (hn : 2 ≤ n) {e i : ℕ} (h0 : ∀ j, e < j → j < i → seq n j = 0) :
    cover (pattern n) (upTo n e) i = if i ≤ e then 1 else seq n i + 1 := by
  have hind : ∀ j < i, (if j ∈ upTo n e then (1 : ZMod 2) else 0) = seq n j := by
    intro j hj
    rcases Nat.lt_or_ge e j with h | h
    · exact ite_mem_upTo (Or.inr (h0 j h hj))
    · exact ite_mem_upTo (Or.inl h)
  rw [cover_pattern hn]
  rcases i with _ | i
  · simp [mem_upTo, seq_zero, show ¬n ≤ 0 by omega]
  · have h2 : (if 1 ≤ i + 1 ∧ i + 1 - 1 ∈ upTo n e then (1 : ZMod 2) else 0) = seq n i := by
      simpa using hind i (by omega)
    have h3 : (if n ≤ i + 1 ∧ i + 1 - n ∈ upTo n e then (1 : ZMod 2) else 0) =
        if n ≤ i + 1 then seq n (i + 1 - n) else 0 := by
      by_cases hni : n ≤ i + 1
      · simpa [hni] using hind (i + 1 - n) (by omega)
      · simp [hni]
    rw [h2, h3]
    by_cases hie : i + 1 ≤ e
    · rw [ite_mem_upTo (Or.inl hie), ite_eq_left hie, seq_succ hn i]
      generalize (if n ≤ i + 1 then seq n (i + 1 - n) else 0) = y
      generalize seq n i = x
      revert x y
      decide
    · rw [ite_eq_right fun h => hie (mem_upTo.mp h).1, ite_eq_right hie, seq_succ hn i]
      generalize (if n ≤ i + 1 then seq n (i + 1 - n) else 0) = y
      generalize seq n i = x
      revert x y
      decide

/-- The first gap after an initial segment of the sequence is the next entry. -/
theorem firstGap_upTo (hn : 2 ≤ n) {e i : ℕ} (hei : e < i) (hi : seq n i = 1)
    (h0 : ∀ j, e < j → j < i → seq n j = 0) : firstGap (pattern n) (upTo n e) = i := by
  refine IsLeast.csInf_eq ⟨?_, fun j hj => ?_⟩
  · show cover _ _ i ≠ 1
    rw [cover_upTo hn h0, ite_eq_right (by omega), hi]
    decide
  · by_contra hlt
    refine hj ?_
    rw [cover_upTo hn fun k hk hkj => h0 k hk (by omega)]
    split_ifs with hje
    · rfl
    · rw [h0 j (by omega) (by omega), zero_add]

theorem insert_upTo {e i : ℕ} (hei : e < i) (hi : seq n i = 1)
    (h0 : ∀ j, e < j → j < i → seq n j = 0) : insert i (upTo n e) = upTo n i := by
  ext j
  simp only [mem_insert, mem_upTo]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_rfl, hi⟩
    · exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, h2⟩
      by_contra hje
      rw [h0 j (by omega) hlt] at h2
      exact absurd h2 (by decide)

/-- After every rank there is an entry, and the first one is preceded by zeros. -/
theorem exists_next (hn : 2 ≤ n) (e : ℕ) :
    ∃ i, e < i ∧ seq n i = 1 ∧ ∀ j, e < j → j < i → seq n j = 0 := by
  have hex : ∃ i, e < i ∧ seq n i = 1 := by
    by_contra h
    have h' : ∀ i, e < i → seq n i = 0 := fun i hi =>
      eq_zero_of_ne_one fun h1 => h ⟨i, hi, h1⟩
    have h1 := seq_add_self hn (e + 1)
    rw [h' _ (by omega), h' _ (by omega), h' _ (by omega)] at h1
    exact absurd h1 (by decide)
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hlt => ?_⟩
  exact eq_zero_of_ne_one fun h1 => Nat.find_min hex hlt ⟨hj, h1⟩

theorem upTo_zero : upTo n 0 = {0} := by
  ext j
  simp only [mem_upTo, mem_singleton, Nat.le_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ seq_zero⟩⟩

/-- Each state of Algorithm 1 is an initial segment of the sequence, ending with an entry. -/
theorem step_eq_upTo (hn : 2 ≤ n) :
    ∀ t, ∃ e, step (pattern n) t = upTo n e ∧ seq n e = 1
  | 0 => ⟨0, upTo_zero.symm, seq_zero⟩
  | t + 1 => by
    obtain ⟨e, he, -⟩ := step_eq_upTo hn t
    obtain ⟨i, hei, hi, h0⟩ := exists_next hn e
    exact ⟨i, by rw [step, he, firstGap_upTo hn hei hi h0, insert_upTo hei hi h0], hi⟩

/-- Each initial segment of the sequence is a state of Algorithm 1. -/
theorem exists_step_eq_upTo (hn : 2 ≤ n) : ∀ e, ∃ t, step (pattern n) t = upTo n e
  | 0 => ⟨0, upTo_zero.symm⟩
  | e + 1 => by
    obtain ⟨t, ht⟩ := exists_step_eq_upTo hn e
    by_cases h : seq n (e + 1) = 1
    · refine ⟨t + 1, ?_⟩
      rw [step, ht, firstGap_upTo hn (Nat.lt_succ_self e) h (fun j h1 h2 => by omega),
        insert_upTo (Nat.lt_succ_self e) h (fun j h1 h2 => by omega)]
    · refine ⟨t, ht.trans ?_⟩
      ext j
      simp only [mem_upTo]
      refine ⟨fun h1 => ⟨by omega, h1.2⟩, fun h1 => ⟨?_, h1.2⟩⟩
      rcases Nat.eq_or_lt_of_le h1.1 with rfl | hlt
      · exact absurd h1.2 h
      · omega

theorem sup_upTo {e : ℕ} (he : seq n e = 1) : (upTo n e).sup id = e :=
  le_antisymm (Finset.sup_le fun _ hj => (mem_upTo.mp hj).1)
    (Finset.le_sup (f := id) (mem_upTo.mpr ⟨le_rfl, he⟩))

theorem sup_pattern (hn : 2 ≤ n) : (pattern n).sup id = n := by
  simp only [pattern, sup_insert, sup_singleton, id]
  show max 0 (max 1 n) = n
  omega

/-- The stopping condition: the entry `e` is followed by `n` zeros of the sequence. -/
theorem stops_iff (hn : 2 ≤ n) {t e : ℕ} (he : step (pattern n) t = upTo n e)
    (h1 : seq n e = 1) :
    Stops (pattern n) t ↔ ∀ j, e < j → j ≤ e + n → seq n j = 0 := by
  obtain ⟨i, hei, hi, h0⟩ := exists_next hn e
  rw [Stops, he, firstGap_upTo hn hei hi h0, sup_upTo h1, sup_pattern hn]
  constructor
  · rintro rfl j hj hjn
    exact h0 j hj (by omega)
  · intro hz
    have h2 := seq_add_self hn (e + 1)
    rw [show e + 1 + n - 1 = e + n by omega, hz (e + n) (by omega) le_rfl,
      hz (e + 1) (by omega) (by omega)] at h2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [hz i hei (by omega)] at hi
      exact absurd hi (by decide)
    · rw [h0 (e + 1 + n) (by omega) (by omega)] at h2
      exact absurd h2 (by decide)

/-- Algorithm 1 stops for the pattern `{0, 1, n}`. -/
theorem stops_entries (hn : 2 ≤ n) : Stops (pattern n) (sInf {t | Stops (pattern n) t}) := by
  obtain ⟨e, h1, hz⟩ := exists_end hn
  obtain ⟨t, ht⟩ := exists_step_eq_upTo hn e
  exact Nat.sInf_mem (s := {t | Stops (pattern n) t}) ⟨t, (stops_iff hn ht h1).mpr hz⟩

/-- The entries `B(n)`: the initial segment of the sequence up to an entry `e` followed by
`n` zeros. -/
theorem entries_spec (hn : 2 ≤ n) :
    ∃ e, entries n = upTo n e ∧ seq n e = 1 ∧ ∀ j, e < j → j ≤ e + n → seq n j = 0 := by
  obtain ⟨e, he, h1⟩ := step_eq_upTo hn (sInf {t | Stops (pattern n) t})
  exact ⟨e, he, h1, (stops_iff hn he h1).mp (stops_entries hn)⟩

theorem step_subset (A : Finset ℕ) {t t' : ℕ} (h : t ≤ t') : step A t ⊆ step A t' := by
  induction t', h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t' _ ih => exact ih.trans (subset_insert _ _)

/-- The entries `B(n)` stop at the first entry followed by `n` zeros. -/
theorem entries_eq_upTo (hn : 2 ≤ n) {e : ℕ} (h1 : seq n e = 1)
    (hz : ∀ j, e < j → j ≤ e + n → seq n j = 0)
    (hmin : ∀ e' < e, seq n e' = 1 → ∃ j, e' < j ∧ j ≤ e' + n ∧ seq n j = 1) :
    entries n = upTo n e := by
  obtain ⟨e', he', h1', hz'⟩ := entries_spec hn
  obtain ⟨t, ht⟩ := exists_step_eq_upTo hn e
  have hsub : upTo n e' ⊆ upTo n e := by
    rw [← he', ← ht]
    exact step_subset _ (Nat.sInf_le ((stops_iff hn ht h1).mpr hz))
  have hle : e' ≤ e := (mem_upTo.mp (hsub (mem_upTo.mpr ⟨le_rfl, h1'⟩))).1
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact he'
  · obtain ⟨j, hj1, hj2, hj3⟩ := hmin e' hlt h1'
    rw [hz' j hj1 hj2] at hj3
    exact absurd hj3 (by decide)

/-- If every rank `e ≤ p` is followed, within distance `n`, by an entry, the canon goes
beyond rank `p`. -/
theorem lt_sup_entries (hn : 2 ≤ n) {p : ℕ}
    (h : ∀ e ≤ p, ∃ j, e < j ∧ j ≤ e + n ∧ seq n j = 1) : p < (entries n).sup id := by
  obtain ⟨e, he, h1, hz⟩ := entries_spec hn
  rw [he, sup_upTo h1]
  by_contra hle
  obtain ⟨j, hj1, hj2, hj3⟩ := h e (by omega)
  rw [hz j hj1 hj2] at hj3
  exact absurd hj3 (by decide)

theorem width_le (n : ℕ) : width n ≤ n := by unfold width; omega

theorem width_pos (hn : 2 ≤ n) : 0 < width n := by unfold width; omega

theorem pred_le_width (n : ℕ) : n - 1 ≤ width n := by unfold width; omega

/-- The word `b(n)` written on `w ≤ n` columns and completed with 0s: each entry of a row
that is present is a value of the sequence. -/
theorem getD_word (hn : 2 ≤ n) {w ℓ i : ℕ} (hw : w ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ (entries n).sup id / w + 1) (hi : i < w) :
    (word n).getD ((ℓ - 1) * w + i) 0 = seq n ((ℓ - 1) * w + i) := by
  obtain ⟨e, he, h1, hz⟩ := entries_spec hn
  have hp : (ℓ - 1) * w + i ≤ e + n := by
    have h2 : (ℓ - 1) * w ≤ e / w * w := by
      refine Nat.mul_le_mul_right _ ?_
      rw [he, sup_upTo h1] at hℓ'
      omega
    have h3 := Nat.div_mul_le_self e w
    omega
  rw [word, he, sup_upTo h1]
  generalize (ℓ - 1) * w + i = p at hp ⊢
  rcases Nat.lt_or_ge e p with h | h
  · rw [List.getD_eq_default _ _ (by simpa using h), hz p h hp]
  · rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le h)]
    simpa using ite_mem_upTo (Or.inl h)

/-- The entries of the table `T(n)` are values of the sequence. -/
theorem table_eq_seq (hn : 2 ≤ n) {ℓ i : ℕ} (hℓ : ℓ + 1 ≤ rows n) (hi : i < width n) :
    table n (ℓ + 1) i = seq n (ℓ * width n + i) :=
  getD_word hn (width_le n) (by omega) hℓ hi

/-- The entries of the table with `n` columns are values of the sequence. -/
theorem tableN_eq_seq (hn : 2 ≤ n) {ℓ i : ℕ} (hℓ : ℓ + 1 ≤ rowsN n) (hi : i < n) :
    tableN n (ℓ + 1) i = seq n (ℓ * n + i) :=
  getD_word hn le_rfl (by omega) hℓ hi

end Canons
