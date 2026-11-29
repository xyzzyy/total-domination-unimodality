import SmallOrderCertificate.Shapes

open Finset

namespace TotalDomination.SmallOrder

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem map_headD' (f : V → Bool) (xs : List V) (a : V) :
    (xs.map f).headD (f a) = f (xs.headD a) := by cases xs <;> rfl

private theorem pair_allowed (T : Finset V) (x y : V) :
    Bool.not (decide (x ∈ T) && decide (y ∈ T)) = true ↔ ¬ ({x, y} : Finset V) ⊆ T := by
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [insert_subset_iff, hx, hy]

theorem pathAllowed_iff_rows (T : Finset V) (a b : V) (xs : List V) :
    pathAllowed (decide (a ∈ T)) (xs.map (fun v => decide (v ∈ T))) (decide (b ∈ T)) = true ↔
      ∀ row ∈ pathRows a xs b, ¬ row.2 ⊆ T := by
  induction xs generalizing a with
  | nil => simp [pathAllowed, pathRows]
  | cons x xs ih =>
    simp only [List.map_cons, pathAllowed, map_headD', Bool.and_eq_true, pair_allowed,
      pathRows, List.forall_mem_cons, ih]

theorem cycleAllowed_iff_rows (T : Finset V) (a : V) (xs : List V) :
    cycleAllowed ((a :: xs).map (fun v => decide (v ∈ T))) = true ↔
      ∀ row ∈ (Piece.cycle a xs).rows, ¬ row.2 ⊆ T := by
  simp only [List.map_cons, cycleAllowed, map_headD', List.getLastD_map, Bool.and_eq_true,
    pair_allowed, Piece.rows, List.forall_mem_cons, pathAllowed_iff_rows]

theorem realizedPairs_cons_avoids (T : Finset (Fin 12)) (start : ℕ)
    (s : Shape) (ss : List Shape) :
    (∀ A ∈ (realizedPairs start (s :: ss)).toFinset, ¬ A ⊆ T) ↔
      (∀ row ∈ (s.realize start).rows, ¬ row.2 ⊆ T) ∧
        (∀ A ∈ (realizedPairs (start + s.length) ss).toFinset, ¬ A ⊆ T) := by
  simp [realizedPairs, or_imp, forall_and]
  intro _
  exact ⟨fun h a b hab => h b a hab, fun h b a hab => h a b hab⟩

end TotalDomination.SmallOrder
