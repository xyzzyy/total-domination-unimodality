import TotalDomination
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.Ring

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination

private noncomputable def subsetWeight {V : Type*} (P : Finset V → Prop) (S : Finset V) :
    Polynomial ℕ := by
  classical
  exact if P S then X ^ S.card else 0

/-- The polynomial that counts the finite subsets satisfying a predicate, by size. -/
noncomputable def subsetPolynomial {V : Type*} [Fintype V] (P : Finset V → Prop) :
    Polynomial ℕ :=
  ∑ S : Finset V, subsetWeight P S

theorem totalDomPoly_eq_subsetPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalDomPoly G = subsetPolynomial (fun S => ∀ v, ∃ u ∈ S, G.Adj v u) := by
  classical
  ext k
  rw [coeff_totalDomPoly]
  simp only [subsetPolynomial, finset_sum_coeff, subsetWeight]
  rw [totalDomCoeff, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro S _
  split_ifs with hBoth hDom hDom
  · simp [coeff_X_pow, hBoth.2]
  · exact (hDom hBoth.1).elim
  · have hk : S.card ≠ k := fun h => hBoth ⟨hDom, h⟩
    simp [coeff_X_pow, Ne.symm hk, hk]
  · simp

/-- A simple graph on two disjoint parts, specified by its cross-part incidences. -/
def incidenceGraph {L R : Type*} (I : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl l, .inr r => I l r
    | .inr r, .inl l => I l r
    | _, _ => False
  symm := by rintro (l | r) (l' | r') h <;> exact h
  loopless := by rintro (l | r) h <;> exact h

private def splitFinsets (L R : Type*) : Finset (L ⊕ R) ≃ Finset L × Finset R where
  toFun S := (S.toLeft, S.toRight)
  invFun S := S.1.disjSum S.2
  left_inv _ := toLeft_disjSum_toRight
  right_inv _ := by simp

/-- For a bipartite incidence graph, the two parts can be counted independently. -/
theorem totalDomPoly_incidenceGraph {L R : Type*} [Fintype L] [Fintype R]
    (I : L → R → Prop) :
    totalDomPoly (incidenceGraph I) =
      subsetPolynomial (fun S => ∀ r, ∃ l ∈ S, I l r) *
      subsetPolynomial (fun T => ∀ l, ∃ r ∈ T, I l r) := by
  classical
  rw [totalDomPoly_eq_subsetPolynomial]
  unfold subsetPolynomial
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  rw [← Fintype.sum_prod_type' (fun (S : Finset L) (T : Finset R) =>
    subsetWeight (fun S => ∀ r, ∃ l ∈ S, I l r) S *
    subsetWeight (fun T => ∀ l, ∃ r ∈ T, I l r) T)]
  refine Fintype.sum_equiv (splitFinsets L R) _ _ (fun S => ?_)
  have hDom : (∀ v, ∃ u ∈ S, (incidenceGraph I).Adj v u) ↔
      (∀ r, ∃ l ∈ S.toLeft, I l r) ∧ (∀ l, ∃ r ∈ S.toRight, I l r) := by
    simp [Sum.forall, Sum.exists, incidenceGraph, and_comm]
  simp only [splitFinsets, Equiv.coe_fn_mk, subsetWeight]
  rw [← card_toLeft_add_card_toRight, pow_add]
  by_cases hL : ∀ r, ∃ l ∈ S.toLeft, I l r
  · by_cases hR : ∀ l, ∃ r ∈ S.toRight, I l r
    · rw [if_pos (hDom.mpr ⟨hL, hR⟩), if_pos hL, if_pos hR]
    · have hn := fun h => hR (hDom.mp h).2
      rw [if_neg hn, if_neg hR, mul_zero]
  · have hn := fun h => hL (hDom.mp h).1
    rw [if_neg hn, if_neg hL, zero_mul]

private def hubIncidence {C U : Type*} (I : C → U → Prop) :
    Option C → Option U → Prop
  | none, _ => True
  | some _, none => False
  | some c, some u => I c u

/-- The graph with a hub, its leaf, variable vertices, and clause vertices.
The predicate `I` specifies which variables are neighbors of each clause. -/
def hubClauseGraph {C U : Type*} (I : C → U → Prop) : SimpleGraph (Option C ⊕ Option U) :=
  incidenceGraph (hubIncidence I)

/-- A total dominating set of the hub-clause graph contains the hub and
a variable set meeting every clause. The clause vertices and leaf are free. -/
theorem totalDom_hubClauseGraph_iff {C U : Type*} [Nonempty C]
    (I : C → U → Prop) (S : Finset (Option C ⊕ Option U)) :
    (∀ v, ∃ u ∈ S, (hubClauseGraph I).Adj v u) ↔
      Sum.inl none ∈ S ∧ ∀ c, ∃ u, Sum.inr (some u) ∈ S ∧ I c u := by
  simp only [hubClauseGraph, Sum.forall, Sum.exists, incidenceGraph,
    and_false, false_or, or_false, Option.forall, Option.exists, hubIncidence,
    and_true, false_and, exists_false]
  constructor
  · rintro ⟨⟨_, hc⟩, h⟩
    exact ⟨h.1, fun c => hc c⟩
  · rintro ⟨hh, hc⟩
    inhabit C
    obtain ⟨u, hu, _⟩ := hc default
    exact ⟨⟨Or.inr ⟨u, hu⟩, hc⟩,
      ⟨hh, fun _ => Or.inl hh⟩⟩

private theorem subsetPolynomial_congr {V : Type*} [Fintype V]
    {P Q : Finset V → Prop} (h : ∀ S, P S ↔ Q S) :
    subsetPolynomial P = subsetPolynomial Q := by
  classical
  unfold subsetPolynomial
  exact sum_congr rfl fun S _ => by simp [subsetWeight, h S]

private def splitOptionFinsets (V : Type*) [DecidableEq V] :
    Finset (Option V) ≃ Finset V × Bool where
  toFun S := (S.eraseNone, decide (none ∈ S))
  invFun S := if S.2 then S.1.insertNone else S.1.map Function.Embedding.some
  left_inv S := by
    by_cases hh : none ∈ S
    · simp [hh, insertNone_eraseNone, insert_eq_of_mem]
    · simp [hh, map_some_eraseNone, erase_eq_of_not_mem]
  right_inv := by
    rintro ⟨S, b⟩
    cases b <;> simp [eraseNone_map_some, eraseNone_insertNone]

private theorem subsetPolynomial_option {V : Type*} [Fintype V] (P : Finset (Option V) → Prop) :
    subsetPolynomial P =
      subsetPolynomial (fun S => P (S.map Function.Embedding.some)) +
        X * subsetPolynomial (fun S => P S.insertNone) := by
  classical
  unfold subsetPolynomial
  calc
    _ = ∑ SB : Finset V × Bool, subsetWeight P ((splitOptionFinsets V).symm SB) :=
      Fintype.sum_equiv (splitOptionFinsets V) _ _ (fun S => by rw [Equiv.symm_apply_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, splitOptionFinsets, Equiv.coe_fn_symm_mk, Bool.true_eq,
        Bool.false_eq_true, if_true, if_false, subsetWeight, card_map, card_insertNone, pow_succ,
        sum_add_distrib, mul_sum]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro S _
      by_cases h : P S.insertNone <;> simp [h, mul_comm]

private theorem subsetPolynomial_true (V : Type*) [Fintype V] :
    subsetPolynomial (fun _ : Finset V => True) = (1 + X) ^ Fintype.card V := by
  classical
  simp only [subsetPolynomial, subsetWeight, if_true]
  rw [← powerset_univ]
  have he := Finset.prod_add (fun _ : V => (X : Polynomial ℕ)) (fun _ => 1) univ
  simpa [add_comm] using he.symm

/-- The polynomial factorization for the hub-and-clause construction.
There is one forced hub, one free leaf, and one free vertex for each clause. -/
theorem totalDomPoly_hubClauseGraph {C U : Type*} [Fintype C] [Fintype U] [Nonempty C]
    (I : C → U → Prop) :
    totalDomPoly (hubClauseGraph I) = X * (1 + X) ^ (Fintype.card C + 1) *
      subsetPolynomial (fun T => ∀ c, ∃ u ∈ T, I c u) := by
  classical
  let P (T : Finset U) := ∀ c, ∃ u ∈ T, I c u
  have hLeft : subsetPolynomial (fun S => ∀ r, ∃ l ∈ S, hubIncidence I l r) =
      X * (1 + X) ^ Fintype.card C := by
    rw [subsetPolynomial_congr (Q := fun S => none ∈ S) (fun S => ?_)]
    · rw [subsetPolynomial_option]
      have h0 : subsetPolynomial (fun S : Finset C => none ∈ S.map Function.Embedding.some) = 0 := by
        simp [subsetPolynomial, subsetWeight]
      rw [h0, zero_add, subsetPolynomial_congr (Q := fun _ => True) (fun S => by simp)]
      rw [subsetPolynomial_true]
    · exact ⟨fun h => by simpa [Option.exists, hubIncidence] using h none,
        fun h _ => ⟨none, h, trivial⟩⟩
  have hRight : subsetPolynomial (fun T => ∀ l, ∃ r ∈ T, hubIncidence I l r) =
      (1 + X) * subsetPolynomial P := by
    rw [subsetPolynomial_congr (Q := fun T => P T.eraseNone) (fun T => ?_)]
    · rw [subsetPolynomial_option]
      simp only [eraseNone_map_some, eraseNone_insertNone, add_mul, one_mul]
    · simp only [P, Option.forall, Option.exists, hubIncidence, and_true, and_false,
        false_or, mem_eraseNone]
      constructor
      · exact And.right
      · intro h
        inhabit C
        obtain ⟨u, hu, _⟩ := h default
        exact ⟨Or.inr ⟨u, hu⟩, h⟩
  rw [hubClauseGraph, totalDomPoly_incidenceGraph, hLeft, hRight, pow_succ]
  dsimp only [P]
  ac_rfl

theorem incidenceGraph_colorable {L R : Type*} (I : L → R → Prop) :
    (incidenceGraph I).Colorable 2 := by
  let color : L ⊕ R → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let coloring : (incidenceGraph I).Coloring Bool :=
    SimpleGraph.Coloring.mk color (by rintro (l | r) (l' | r') h <;> simp_all [incidenceGraph, color])
  simpa using coloring.colorable

theorem hubClauseGraph_connected {C U : Type*} (I : C → U → Prop)
    (hI : ∀ c, ∃ u, I c u) : (hubClauseGraph I).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl none, ?_⟩
  rintro (c | u)
  · cases c with
    | none => exact SimpleGraph.Reachable.refl _
    | some c =>
      obtain ⟨u, hu⟩ := hI c
      have ha : (hubClauseGraph I).Adj (Sum.inl none) (Sum.inr (some u)) := trivial
      have hb : (hubClauseGraph I).Adj (Sum.inr (some u)) (Sum.inl (some c)) := hu
      exact ⟨.cons ha (.cons hb .nil)⟩
  · have ha : (hubClauseGraph I).Adj (Sum.inl none) (Sum.inr u) := trivial
    exact ⟨.cons ha .nil⟩

private theorem totalDomPoly_pos_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    0 < (totalDomPoly G).coeff k ↔ ∃ S : Finset V, (∀ v, ∃ u ∈ S, G.Adj v u) ∧ S.card = k := by
  classical
  rw [coeff_totalDomPoly, totalDomCoeff, card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_univ, true_and]

private theorem totalDomPoly_support_of_minimal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hS : ∀ v, ∃ u ∈ S, G.Adj v u)
    (hmin : ∀ T : Finset V, (∀ v, ∃ u ∈ T, G.Adj v u) → S.card ≤ T.card) (k : ℕ) :
    0 < (totalDomPoly G).coeff k ↔ S.card ≤ k ∧ k ≤ Fintype.card V := by
  classical
  rw [totalDomPoly_pos_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨hmin T hT, T.card_le_univ⟩
  · rintro ⟨hk, hk'⟩
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq
      (s := Sᶜ) (n := k - S.card) (by rw [card_compl]; omega)
    have hd : Disjoint S T := disjoint_left.mpr fun u hu huT => (mem_compl.mp (hT huT)) hu
    refine ⟨S ∪ T, fun v => ?_, ?_⟩
    · obtain ⟨u, hu, ha⟩ := hS v
      exact ⟨u, mem_union_left _ hu, ha⟩
    · rw [card_union_of_disjoint hd, hTc]
      omega

namespace RingTransfer

/-- The three variable types are the A roots, B roots, and private Z vertices. -/
abbrev Variables (m p d : ℕ) (q : Fin m → ℕ) :=
  (Fin m × Fin p) ⊕ (Sigma fun i => Fin (q i)) ⊕ ((Sigma fun i => Fin (q i)) × Fin d)

/-- Private clauses and coupling clauses, indexed by their B root. -/
abbrev Clauses (m p w d : ℕ) (q : Fin m → ℕ) :=
  ((Sigma fun i => Fin (q i)) × Fin d) ⊕ ((Sigma fun i => Fin (q i)) × Fin w × Fin p)

def incident {m p w d : ℕ} {q : Fin m → ℕ} (hw : w ≤ m) :
    Clauses m p w d q → Variables m p d q → Prop
  | .inl z, u => u = .inr (.inl z.1) ∨ u = .inr (.inr z)
  | .inr ⟨b, s, a⟩, u =>
    u = .inr (.inl b) ∨ u = .inl (b.1 - ⟨s.val, s.isLt.trans_le hw⟩, a)

def graph (m p w d : ℕ) (q : Fin m → ℕ) (hw : w ≤ m) :=
  hubClauseGraph (incident (p := p) (d := d) (q := q) hw)

/-- The balanced block sizes in the two smaller ring examples. -/
def balancedSizes (m Q : ℕ) (i : Fin m) : ℕ :=
  (i.val + 1) * Q / m - i.val * Q / m

theorem sum_balancedSizes {m Q : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, balancedSizes m Q i = Q := by
  change (∑ i : Fin m, (((i.val + 1) * Q) / m - (i.val * Q) / m)) = Q
  rw [Fin.sum_univ_eq_sum_range (fun i => (i + 1) * Q / m - i * Q / m)]
  rw [sum_range_tsub (f := fun i => i * Q / m)
    (fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_right Q h))]
  simp [Nat.mul_comm m Q, Nat.mul_div_cancel Q hm]

theorem card_vertices (m p w d : ℕ) (q : Fin m → ℕ) :
    Fintype.card (Option (Clauses m p w d q) ⊕ Option (Variables m p d q)) =
      2 + m * p + (1 + 2 * d + w * p) * ∑ i, q i := by
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin]
  ring

theorem graph_connected {m p w d : ℕ} {q : Fin m → ℕ} (hw : w ≤ m) :
    (graph m p w d q hw).Connected := by
  apply hubClauseGraph_connected
  rintro (⟨b, z⟩ | ⟨b, s, a⟩)
  · exact ⟨Sum.inr (Sum.inl b), Or.inl rfl⟩
  · exact ⟨Sum.inr (Sum.inl b), Or.inl rfl⟩

theorem graph_colorable {m p w d : ℕ} {q : Fin m → ℕ} (hw : w ≤ m) :
    (graph m p w d q hw).Colorable 2 :=
  incidenceGraph_colorable _

/-- The variable polynomial in the paper is the count of the clause-hitting subsets. -/
theorem graph_factor {m p w d : ℕ} {q : Fin m → ℕ}
    [Nonempty (Clauses m p w d q)] (hw : w ≤ m) :
    totalDomPoly (graph m p w d q hw) =
      X * (1 + X) ^ (Fintype.card (Clauses m p w d q) + 1) *
        subsetPolynomial (fun T => ∀ c, ∃ u ∈ T, incident (p := p) (d := d) (q := q) hw c u) :=
  totalDomPoly_hubClauseGraph _

private def bVertex {m p w d : ℕ} {q : Fin m → ℕ} (b : Sigma fun i => Fin (q i)) :
    Option (Clauses m p w d q) ⊕ Option (Variables m p d q) :=
  .inr (some (.inr (.inl b)))

private def zVertex {m p w d : ℕ} {q : Fin m → ℕ} (b : Sigma fun i => Fin (q i))
    (e : Fin d) : Option (Clauses m p w d q) ⊕ Option (Variables m p d q) :=
  .inr (some (.inr (.inr (b, e))))

/-- A private clause at each B root gives the lower endpoint of the coefficient support. -/
theorem graph_support {m p w d : ℕ} {q : Fin m → ℕ}
    [Nonempty (Clauses m p w d q)] (hw : w ≤ m) (hd : 0 < d) (k : ℕ) :
    0 < (totalDomPoly (graph m p w d q hw)).coeff k ↔
      (∑ i, q i) + 1 ≤ k ∧
      k ≤ Fintype.card (Option (Clauses m p w d q) ⊕ Option (Variables m p d q)) := by
  classical
  let I := incident (p := p) (d := d) (q := q) hw
  let bV := bVertex (p := p) (w := w) (d := d) (q := q)
  let e : Fin d := ⟨0, hd⟩
  let zV := fun b => zVertex (p := p) (w := w) (q := q) b e
  let S := insert (Sum.inl none) (univ.image bV)
  have hbInj : Function.Injective bV := by intro b b' h; simpa [bV, bVertex] using h
  have hSc : S.card = (∑ i, q i) + 1 := by
    have hn : Sum.inl none ∉ (univ.image bV) := by simp [bV, bVertex]
    rw [card_insert_of_not_mem hn, card_image_of_injective _ hbInj, card_univ]
    simp
  have hS : ∀ v, ∃ u ∈ S, (graph m p w d q hw).Adj v u := by
    apply (totalDom_hubClauseGraph_iff I S).mpr
    refine ⟨mem_insert_self _ _, ?_⟩
    rintro (⟨b, j⟩ | ⟨b, s, a⟩) <;>
      exact ⟨Sum.inr (Sum.inl b), mem_insert_of_mem (mem_image_of_mem bV (mem_univ b)), Or.inl rfl⟩
  have hmin (T : Finset _) (hT : ∀ v, ∃ u ∈ T, (graph m p w d q hw).Adj v u) :
      S.card ≤ T.card := by
    obtain ⟨hh, hc⟩ := (totalDom_hubClauseGraph_iff I T).mp hT
    let chooseVertex := fun b => if bV b ∈ T then bV b else zV b
    have hmem (b : Sigma fun i => Fin (q i)) : chooseVertex b ∈ T.erase (Sum.inl none) := by
      by_cases hb : bV b ∈ T
      · rw [show chooseVertex b = bV b from if_pos hb]
        exact mem_erase.mpr ⟨by simp [bV, bVertex], hb⟩
      · obtain ⟨u, hu, hi⟩ := hc (Sum.inl (b, e))
        change u = Sum.inr (Sum.inl b) ∨ u = Sum.inr (Sum.inr (b, e)) at hi
        rcases hi with rfl | rfl
        · exact (hb hu).elim
        · simp [chooseVertex, hb, zV, zVertex, hu]
    have hinj : Function.Injective chooseVertex := by
      intro b b' hb
      by_cases h : bV b ∈ T <;> by_cases h' : bV b' ∈ T <;>
        simp only [chooseVertex, h, h', if_true, if_false] at hb <;>
        simp [bV, zV, bVertex, zVertex] at hb <;> exact hb
    have hle := card_le_card_of_injOn (s := univ) chooseVertex
      (fun b _ => hmem b) hinj.injOn
    rw [card_univ, card_erase_of_mem hh] at hle
    simp only [Fintype.card_sigma, Fintype.card_fin] at hle
    rw [hSc]
    have ht : 0 < T.card := card_pos.mpr ⟨_, hh⟩
    omega
  rw [← hSc]
  exact totalDomPoly_support_of_minimal _ S hS hmin k

def ringG1 := graph 156 2 9 2 (balancedSizes 156 969) (by decide)

def ringG2 := graph 117 3 6 2 (balancedSizes 117 1090) (by decide)

theorem ringG1_order :
    Fintype.card (Option (Clauses 156 2 9 2 (balancedSizes 156 969)) ⊕
      Option (Variables 156 2 2 (balancedSizes 156 969))) = 22601 := by
  rw [card_vertices, sum_balancedSizes (by decide)]

theorem ringG2_order :
    Fintype.card (Option (Clauses 117 3 6 2 (balancedSizes 117 1090)) ⊕
      Option (Variables 117 3 2 (balancedSizes 117 1090))) = 25423 := by
  rw [card_vertices, sum_balancedSizes (by decide)]

private instance clauses22601Nonempty : Nonempty (Clauses 156 2 9 2 (balancedSizes 156 969)) :=
  ⟨Sum.inl (⟨0, ⟨0, by decide⟩⟩, 0)⟩

private instance clauses25423Nonempty : Nonempty (Clauses 117 3 6 2 (balancedSizes 117 1090)) :=
  ⟨Sum.inl (⟨0, ⟨0, by decide⟩⟩, 0)⟩

theorem ringG1_support (k : ℕ) :
    0 < (totalDomPoly ringG1).coeff k ↔ 970 ≤ k ∧ k ≤ 22601 := by
  rw [ringG1, graph_support (hd := by decide), ringG1_order,
    sum_balancedSizes (by decide)]

theorem ringG2_support (k : ℕ) :
    0 < (totalDomPoly ringG2).coeff k ↔ 1091 ≤ k ∧ k ≤ 25423 := by
  rw [ringG2, graph_support (hd := by decide), ringG2_order,
    sum_balancedSizes (by decide)]

end RingTransfer

namespace LayeredTransfer

abbrev Bridge {A B : Type*} (coupled : A → B → Prop) :=
  {pair : A × B // coupled pair.1 pair.2}

instance {A B : Type*} [Fintype A] [Fintype B] (coupled : A → B → Prop)
    [∀ a b, Decidable (coupled a b)] : Fintype (Bridge coupled) := by
  letI : DecidablePred (fun pair : A × B => coupled pair.1 pair.2) := fun pair =>
    inferInstanceAs (Decidable (coupled pair.1 pair.2))
  unfold Bridge
  infer_instance

abbrev Guard {B : Type*} (guards : B → ℕ) := Sigma fun b => Fin (guards b)

abbrev Leaf {B : Type*} {guards : B → ℕ} (leaves : Guard guards → ℕ) :=
  Sigma fun g => Fin (leaves g)

def incident {A B : Type*} (coupled : A → B → Prop)
    {guards : B → ℕ} (leaves : Guard guards → ℕ) :
    Bridge coupled ⊕ Guard guards → A ⊕ B ⊕ Leaf leaves → Prop
  | .inl e, .inl a => e.val.1 = a
  | .inl e, .inr (.inl b) => e.val.2 = b
  | .inr g, .inr (.inl b) => g.1 = b
  | .inr g, .inr (.inr l) => g = l.1
  | _, _ => False

def graph {A B : Type*} (coupled : A → B → Prop)
    {guards : B → ℕ} (leaves : Guard guards → ℕ) :=
  incidenceGraph (incident coupled leaves)

def includesGuardsAndBridges {A B : Type*} {coupled : A → B → Prop} {guards : B → ℕ}
    (S : Finset (Bridge coupled ⊕ Guard guards)) : Prop :=
  (∀ g, Sum.inr g ∈ S) ∧ (∀ a, ∃ e : Bridge coupled, Sum.inl e ∈ S ∧ e.val.1 = a)

def meetsBridgesAndGuards {A B : Type*} {coupled : A → B → Prop} {guards : B → ℕ}
    {leaves : Guard guards → ℕ} (T : Finset (A ⊕ B ⊕ Leaf leaves)) : Prop :=
  (∀ e : Bridge coupled, Sum.inl e.val.1 ∈ T ∨ Sum.inr (Sum.inl e.val.2) ∈ T) ∧
    (∀ g : Guard guards, Sum.inr (Sum.inl g.1) ∈ T ∨
      ∃ i : Fin (leaves g), Sum.inr (Sum.inr ⟨g, i⟩) ∈ T)

private theorem cover_right_iff {A B : Type*} {coupled : A → B → Prop}
    {guards : B → ℕ} {leaves : Guard guards → ℕ}
    (hg : ∀ b, 0 < guards b) (hl : ∀ g, 0 < leaves g)
    (S : Finset (Bridge coupled ⊕ Guard guards)) :
    (∀ r, ∃ l ∈ S, incident coupled leaves l r) ↔ includesGuardsAndBridges S := by
  constructor
  · intro h
    constructor
    · intro g
      obtain ⟨l, hl', hAdj⟩ := h (Sum.inr (Sum.inr ⟨g, ⟨0, hl g⟩⟩))
      cases l with
      | inl e => exact False.elim hAdj
      | inr g' =>
        change g' = g at hAdj
        simpa only [hAdj] using hl'
    · intro a
      obtain ⟨l, hl', hAdj⟩ := h (Sum.inl a)
      cases l with
      | inl e => exact ⟨e, hl', hAdj⟩
      | inr g => exact False.elim hAdj
  · rintro ⟨hGuard, hBridge⟩ (a | b | l)
    · obtain ⟨e, he, heA⟩ := hBridge a
      exact ⟨Sum.inl e, he, heA⟩
    · let g : Guard guards := ⟨b, ⟨0, hg b⟩⟩
      exact ⟨Sum.inr g, hGuard g, rfl⟩
    · exact ⟨Sum.inr l.1, hGuard l.1, rfl⟩

private theorem cover_left_iff {A B : Type*} {coupled : A → B → Prop}
    {guards : B → ℕ} {leaves : Guard guards → ℕ} (T : Finset (A ⊕ B ⊕ Leaf leaves)) :
    (∀ l, ∃ r ∈ T, incident coupled leaves l r) ↔ meetsBridgesAndGuards (coupled := coupled) T := by
  simp only [Sum.forall, Sum.exists, incident, and_false, or_false, false_or,
    exists_false, exists_eq_right', meetsBridgesAndGuards]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro g
  apply or_congr_right
  constructor
  · rintro ⟨⟨g', i⟩, hT, hg⟩
    cases hg
    exact ⟨i, hT⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨g, i⟩, hi, rfl⟩

/-- The two factors count guard and bridge choices, and root and leaf choices. -/
theorem graph_factor {A B : Type*} [Fintype A] [Fintype B]
    (coupled : A → B → Prop) [∀ a b, Decidable (coupled a b)]
    {guards : B → ℕ} (leaves : Guard guards → ℕ)
    (hg : ∀ b, 0 < guards b) (hl : ∀ g, 0 < leaves g) :
    totalDomPoly (graph coupled leaves) = subsetPolynomial (includesGuardsAndBridges (coupled := coupled) (guards := guards)) *
      subsetPolynomial (meetsBridgesAndGuards (coupled := coupled) (leaves := leaves)) := by
  rw [graph, totalDomPoly_incidenceGraph]
  rw [subsetPolynomial_congr (cover_right_iff hg hl)]
  rw [subsetPolynomial_congr cover_left_iff]

end LayeredTransfer

#print axioms totalDomPoly_incidenceGraph
#print axioms totalDom_hubClauseGraph_iff
#print axioms totalDomPoly_hubClauseGraph
#print axioms RingTransfer.graph_factor
#print axioms RingTransfer.graph_connected
#print axioms RingTransfer.graph_colorable
#print axioms RingTransfer.card_vertices
#print axioms RingTransfer.graph_support
#print axioms RingTransfer.ringG1_order
#print axioms RingTransfer.ringG2_order
#print axioms RingTransfer.ringG1_support
#print axioms RingTransfer.ringG2_support
#print axioms LayeredTransfer.graph_factor

end TotalDomination
