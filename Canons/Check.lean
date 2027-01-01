import Canons.Conjectures
import Canons.Columns
import Canons.Series

/-!
# Canons with pattern `{0, 1, n}`: checks

Two checks, gathered here.

* The definitions give back the examples of the thesis: `B(2) = {0}`, and for `n = 4`
  (Remark 4.2.4 and Example 7.1.19) `B(4) = {0, 2, 5, 6, 8, 9, 10}`, `b(4) = 10100110111`, and
  the table `T(4)` with rows `1010`, `0110`, `1110`.
* The axioms of the results: `propext`, `Classical.choice` and `Quot.sound`, nothing else.
-/

namespace Canons

theorem entries_two : entries 2 = {0} := by
  rw [entries_eq_upTo (e := 0) (by norm_num) (by decide)
    (fun j h1 h2 => by interval_cases j <;> decide) (fun e' he' => by omega)]
  decide

theorem entries_four : entries 4 = {0, 2, 5, 6, 8, 9, 10} := by
  rw [entries_eq_upTo (e := 10) (by norm_num) (by decide)
    (fun j h1 h2 => by interval_cases j <;> decide) (fun e' he' => ?_)]
  · decide
  · interval_cases e'
    · exact fun _ => ⟨2, by decide⟩
    · exact fun h => absurd h (by decide)
    · exact fun _ => ⟨5, by decide⟩
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
    · exact fun _ => ⟨6, by decide⟩
    · exact fun _ => ⟨8, by decide⟩
    · exact fun h => absurd h (by decide)
    · exact fun _ => ⟨9, by decide⟩
    · exact fun _ => ⟨10, by decide⟩

theorem word_four : word 4 = [1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1] := by
  rw [word, entries_four]
  decide

theorem rows_four : rows 4 = 3 := by
  rw [rows, entries_four]
  decide

/-- The table `T(4)` of Example 7.1.19. -/
theorem table_four :
    (List.range 4).map (table 4 1) = [1, 0, 1, 0] ∧
      (List.range 4).map (table 4 2) = [0, 1, 1, 0] ∧
      (List.range 4).map (table 4 3) = [1, 1, 1, 0] := by
  have h : table 4 = fun ℓ i =>
      ([1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1] : List (ZMod 2)).getD ((ℓ - 1) * width 4 + i) 0 := by
    funext ℓ i
    rw [table, word_four]
  rw [h]
  decide

end Canons

#print axioms Canons.conjecture_7_4_11
#print axioms Canons.conjecture_7_4_12
#print axioms Canons.conjecture_7_4_16
#print axioms Canons.conjecture_7_4_18_even
#print axioms Canons.conjecture_7_4_18_mixed_parity
#print axioms Canons.conjecture_7_4_18_four_five
#print axioms Canons.conjecture_7_4_11_columns
#print axioms Canons.conjecture_7_4_12_columns
#print axioms Canons.conjecture_7_4_16_columns
#print axioms Canons.conjecture_7_4_18_columns
#print axioms Canons.pred_le_rows
#print axioms Canons.stops_entries
#print axioms Canons.series_seq
#print axioms Canons.table_four
