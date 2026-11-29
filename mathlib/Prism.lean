import TotalDomination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Path

/-!
# Latheeshkumar's prism identity

For every finite simple bipartite graph `H`, the total domination polynomial of the prism
`K₂ □ H` is the square of the (ordinary) domination polynomial of `H`:

  `D_t(K₂ □ H, x) = D(H, x)²`

(A. R. Latheeshkumar, PhD thesis, University of Calicut, 2017, Thm 5.2.1).

Proof: fix a proper 2-colouring `c` of `H`.  For a set `S` of prism vertices and `b : Fin 2`
put `T_b(S) = {u | (b + c u, u) ∈ S}`.  The neighbours of `(i, v)` in the prism all lie in
"twisted layer" `b = i + 1 + c v` and project onto the closed neighbourhood `N_H[v]`, so `S`
is total dominating iff `T₀(S)` and `T₁(S)` are both dominating sets of `H`.  Since
`S ↦ (T₀(S), T₁(S))` is a bijection with `|S| = |T₀(S)| + |T₁(S)|`, the identity follows.
-/

open scoped BigOperators
open Finset Polynomial

namespace TotalDomination.Prism

variable {V : Type*}

/-- The number of size-`k` subsets that dominate `G` (every vertex is in `S` or has a
neighbour in `S`). -/
noncomputable def domCoeff [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V =>
    (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u) ∧ S.card = k).card

/-- The (ordinary) domination polynomial of a finite simple graph. -/
noncomputable def domPoly [Fintype V] (G : SimpleGraph V) : Polynomial ℕ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1), Polynomial.C (domCoeff G k) * Polynomial.X ^ k

/-! ### Generic polynomial bookkeeping -/

section Bookkeeping

open Classical

theorem totalDomPoly_eq_sum [Fintype V] (G : SimpleGraph V) :
    totalDomPoly G =
      ∑ S : Finset V, if (∀ v, ∃ u ∈ S, G.Adj v u) then (X : ℕ[X]) ^ S.card else 0 := by
  ext k
  rw [coeff_totalDomPoly, finset_sum_coeff]
  unfold totalDomCoeff
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp_all [coeff_X_pow, eq_comm]

theorem coeff_domPoly [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (domPoly G).coeff k = domCoeff G k := by
  simp only [domPoly, Polynomial.finset_sum_coeff, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    unfold domCoeff
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro S hS
    have hcard := (Finset.mem_filter.mp hS).2.2
    exact hk (Nat.lt_succ_of_le (hcard ▸ S.card_le_univ))

theorem domPoly_eq_sum [Fintype V] (G : SimpleGraph V) :
    domPoly G =
      ∑ S : Finset V, if (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u) then (X : ℕ[X]) ^ S.card else 0 := by
  ext k
  rw [coeff_domPoly, finset_sum_coeff]
  unfold domCoeff
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp_all [coeff_X_pow, eq_comm]

end Bookkeeping

/-! ### Arithmetic facts in `Fin 2` (all by `decide`) -/

private theorem f2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
private theorem f2_00 : (0 : Fin 2) + 0 = 0 := by decide
private theorem f2_10 : (1 : Fin 2) + 0 = 1 := by decide
private theorem f2_01 : (0 : Fin 2) + 1 = 1 := by decide
private theorem f2_11 : (1 : Fin 2) + 1 = 0 := by decide
private theorem f2_a : ∀ i x : Fin 2, i + x = 0 → 0 + x = i := by decide
private theorem f2_b : ∀ i x : Fin 2, ¬ i + x = 0 → 1 + x = i := by decide
private theorem f2_c : ∀ x : Fin 2, 0 + x + x = 0 := by decide
private theorem f2_d : ∀ x : Fin 2, ¬ 1 + x + x = 0 := by decide
private theorem f2_ne : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
private theorem f2_e : ∀ b x j : Fin 2, b + 1 + x ≠ j → j = b + x := by decide
private theorem f2_f : ∀ b x : Fin 2, b + (x + 1) = b + 1 + x := by decide
private theorem f2_g : ∀ i x : Fin 2, i + 1 + x + x = i + 1 := by decide
private theorem f2_h : ∀ i x : Fin 2, i + 1 + x + (x + 1) = i := by decide
private theorem f2_i : ∀ i : Fin 2, i ≠ i + 1 := by decide
private theorem f2_j : ∀ i j x : Fin 2, i ≠ j → i + x ≠ j + x := by decide
private theorem f2_k : ∀ i x y : Fin 2, x ≠ y → i + x ≠ i + y := by decide

/-! ### The twisted splitting `S ↦ (T₀ S, T₁ S)` -/

section Split

open Classical

variable [Fintype V]

/-- `T_b(S) = {u | (b + c u, u) ∈ S}`. -/
noncomputable def layer (c : V → Fin 2) (b : Fin 2) (S : Finset (Fin 2 × V)) : Finset V :=
  Finset.univ.filter fun u => (b + c u, u) ∈ S

theorem mem_layer {c : V → Fin 2} {b : Fin 2} {S : Finset (Fin 2 × V)} {u : V} :
    u ∈ layer c b S ↔ (b + c u, u) ∈ S := by
  simp [layer]

/-- Inverse of the splitting. -/
noncomputable def glue (c : V → Fin 2) (A B : Finset V) : Finset (Fin 2 × V) :=
  Finset.univ.filter fun p => if p.1 + c p.2 = 0 then p.2 ∈ A else p.2 ∈ B

theorem mem_glue {c : V → Fin 2} {A B : Finset V} {p : Fin 2 × V} :
    p ∈ glue c A B ↔ if p.1 + c p.2 = 0 then p.2 ∈ A else p.2 ∈ B := by
  simp [glue]

/-- The splitting as an equivalence `Finset (Fin 2 × V) ≃ Finset V × Finset V`. -/
noncomputable def splitEquiv (c : V → Fin 2) : Finset (Fin 2 × V) ≃ Finset V × Finset V where
  toFun S := (layer c 0 S, layer c 1 S)
  invFun AB := glue c AB.1 AB.2
  left_inv S := by
    ext ⟨i, v⟩
    rw [mem_glue]
    split_ifs with h
    · rw [mem_layer, f2_a i (c v) h]
    · rw [mem_layer, f2_b i (c v) h]
  right_inv AB := by
    obtain ⟨A, B⟩ := AB
    ext u
    · simp only [mem_layer, mem_glue, f2_c, if_true]
    · simp only [mem_layer, mem_glue, f2_d, if_false]

theorem card_eq_layer_add (c : V → Fin 2) (S : Finset (Fin 2 × V)) :
    S.card = (layer c 0 S).card + (layer c 1 S).card := by
  have hS : S.card = ∑ p : Fin 2 × V, if p ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext; simp
  rw [hS, Fintype.sum_prod_type_right, layer, layer, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.sum_univ_two]
  rcases f2_cases (c v) with h | h <;> rw [h]
  · rw [f2_00, f2_10]
  · rw [f2_01, f2_11]; exact add_comm _ _

end Split

/-! ### Total domination in the prism -/

theorem prism_adj {H : SimpleGraph V} {x y : Fin 2 × V} :
    ((⊤ : SimpleGraph (Fin 2)) □ H).Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (H.Adj x.2 y.2 ∧ x.1 = y.1) := by
  simp [SimpleGraph.boxProd_adj]

/-- With a proper 2-colouring `C`, `S` totally dominates the prism iff both twisted layers
`T₀ S`, `T₁ S` dominate `H`. -/
theorem isTotalDom_prism_iff [Fintype V] {H : SimpleGraph V} (C : H.Coloring (Fin 2))
    (S : Finset (Fin 2 × V)) :
    (∀ x, ∃ y ∈ S, ((⊤ : SimpleGraph (Fin 2)) □ H).Adj x y) ↔
      ∀ b : Fin 2, ∀ v, v ∈ layer C b S ∨ ∃ u ∈ layer C b S, H.Adj v u := by
  have hcol : ∀ {u v}, H.Adj v u → C u = C v + 1 := fun h => f2_ne _ _ (C.valid h)
  constructor
  · intro hS b v
    obtain ⟨⟨j, u⟩, hy, hadj⟩ := hS (b + 1 + C v, v)
    simp only [prism_adj] at hadj
    rcases hadj with ⟨hne, he⟩ | ⟨hvu, he⟩
    · left
      rw [← he] at hy
      rw [mem_layer, ← f2_e b (C v) j hne]
      exact hy
    · right
      refine ⟨u, ?_, hvu⟩
      rw [mem_layer, hcol hvu, f2_f, he]
      exact hy
  · rintro hT ⟨i, v⟩
    rcases hT (i + 1 + C v) v with hv | ⟨u, hu, hvu⟩
    · rw [mem_layer, f2_g] at hv
      exact ⟨_, hv, prism_adj.mpr (Or.inl ⟨f2_i i, rfl⟩)⟩
    · rw [mem_layer, hcol hvu, f2_h] at hu
      exact ⟨_, hu, prism_adj.mpr (Or.inr ⟨hvu, rfl⟩)⟩

/-! ### Main theorem -/

/-- **Latheeshkumar's prism identity.** For a finite bipartite graph `H`,
`D_t(K₂ □ H, x) = D(H, x)²`. -/
theorem totalDomPoly_prism [Fintype V] {H : SimpleGraph V} (hH : H.Colorable 2) :
    totalDomPoly ((⊤ : SimpleGraph (Fin 2)) □ H) = domPoly H ^ 2 := by
  classical
  obtain ⟨C⟩ := hH
  calc totalDomPoly ((⊤ : SimpleGraph (Fin 2)) □ H)
      = ∑ S : Finset (Fin 2 × V),
          if (∀ x, ∃ y ∈ S, ((⊤ : SimpleGraph (Fin 2)) □ H).Adj x y)
          then (X : ℕ[X]) ^ S.card else 0 := totalDomPoly_eq_sum _
    _ = ∑ p : Finset V × Finset V,
          (if (∀ v, v ∈ p.1 ∨ ∃ u ∈ p.1, H.Adj v u) then (X : ℕ[X]) ^ p.1.card else 0) *
          (if (∀ v, v ∈ p.2 ∨ ∃ u ∈ p.2, H.Adj v u) then (X : ℕ[X]) ^ p.2.card else 0) := by
        refine Fintype.sum_equiv (splitEquiv C) _ _ fun S => ?_
        change _ = (if _ then _ else _) * (if _ then _ else _)
        rw [ite_zero_mul_ite_zero, card_eq_layer_add C S, pow_add]
        exact if_congr ((isTotalDom_prism_iff C S).trans Fin.forall_fin_two) rfl rfl
    _ = domPoly H ^ 2 := by
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum, domPoly_eq_sum, sq]

/-- Coefficientwise form: `d_t(K₂ □ H, k) = Σ_{i+j=k} d(H, i) d(H, j)`. -/
theorem totalDomCoeff_prism [Fintype V] {H : SimpleGraph V} (hH : H.Colorable 2) (k : ℕ) :
    totalDomCoeff ((⊤ : SimpleGraph (Fin 2)) □ H) k =
      ∑ ij ∈ Finset.antidiagonal k, domCoeff H ij.1 * domCoeff H ij.2 := by
  rw [← coeff_totalDomPoly, totalDomPoly_prism hH, sq, Polynomial.coeff_mul]
  simp only [coeff_domPoly]

/-! ### Corollaries -/

/-- The prism of a bipartite graph is bipartite. -/
theorem colorable_prism {H : SimpleGraph V} (hH : H.Colorable 2) :
    ((⊤ : SimpleGraph (Fin 2)) □ H).Colorable 2 := by
  obtain ⟨C⟩ := hH
  refine ⟨SimpleGraph.Coloring.mk (fun p => p.1 + C p.2) ?_⟩
  rintro ⟨i, v⟩ ⟨j, u⟩ hxy
  simp only [prism_adj] at hxy
  show i + C v ≠ j + C u
  rcases hxy with ⟨hne, he⟩ | ⟨hvu, he⟩
  · rw [← he]; exact f2_j i j (C v) hne
  · rw [← he]; exact f2_k i (C v) (C u) (C.valid hvu)

/-- The prism of a connected bipartite graph is connected and bipartite. -/
theorem connected_colorable_prism {H : SimpleGraph V} (hc : H.Connected) (hH : H.Colorable 2) :
    ((⊤ : SimpleGraph (Fin 2)) □ H).Connected ∧ ((⊤ : SimpleGraph (Fin 2)) □ H).Colorable 2 :=
  ⟨SimpleGraph.top_connected.boxProd hc, colorable_prism hH⟩

/-- Every vertex degree goes up by exactly one; in particular `Δ(K₂ □ H) = Δ(H) + 1`. -/
theorem degree_prism [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] :
    ∀ v : Fin 2 × V, ((⊤ : SimpleGraph (Fin 2)) □ H).degree v = H.degree v.2 + 1 := by
  intro v
  rw [SimpleGraph.boxProd_degree, SimpleGraph.complete_graph_degree, Fintype.card_fin, add_comm]

end TotalDomination.Prism

#print axioms TotalDomination.Prism.totalDomPoly_prism
#print axioms TotalDomination.Prism.totalDomCoeff_prism
#print axioms TotalDomination.Prism.colorable_prism
#print axioms TotalDomination.Prism.connected_colorable_prism
#print axioms TotalDomination.Prism.degree_prism
