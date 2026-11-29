import LayeredGraphs
import Mathlib.Data.Fintype.Pi

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

abbrev Poly := Polynomial ℕ

noncomputable def bitWeight (b : Bool) : Poly := if b then X else 1

noncomputable def gate (p : Prop) (v : Poly) : Poly := by
  classical
  exact if p then v else 0

@[simp] theorem gate_true {p : Prop} (h : p) (v : Poly) : gate p v = v := by
  simp [gate, h]

@[simp] theorem gate_false {p : Prop} (h : ¬ p) (v : Poly) : gate p v = 0 := by
  simp [gate, h]

theorem gate_congr {p q : Prop} (h : p ↔ q) (v : Poly) : gate p v = gate q v := by
  rw [propext h]

theorem gate_mul (p q : Prop) (v u : Poly) :
    gate (p ∧ q) (v * u) = gate p v * gate q u := by
  by_cases hp : p <;> by_cases hq : q <;> simp [gate, hp, hq]

theorem gate_prod {ι : Type*} (s : Finset ι) (p : ι → Prop) (v : ι → Poly) :
    gate (∀ i ∈ s, p i) (∏ i ∈ s, v i) = ∏ i ∈ s, gate (p i) (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gate]
  | @insert a s ha ih => rw [forall_mem_insert, prod_insert ha, gate_mul, ih, prod_insert ha]

theorem gate_prod_univ {ι : Type*} [Fintype ι] (p : ι → Prop) (v : ι → Poly) :
    gate (∀ i, p i) (∏ i, v i) = ∏ i, gate (p i) (v i) := by
  simpa only [mem_univ, true_implies] using gate_prod univ p v

noncomputable def assignmentEquiv (V : Type*) [Fintype V] : Finset V ≃ (V → Bool) := by
  classical
  exact
    { toFun := fun S v => decide (v ∈ S)
      invFun := fun f => univ.filter fun v => f v = true
      left_inv := fun S => by ext v; simp
      right_inv := fun f => by funext v; cases h : f v <;> simp [h] }

@[simp] theorem mem_assignmentEquiv_symm {V : Type*} [Fintype V] (f : V → Bool) (v : V) :
    v ∈ (assignmentEquiv V).symm f ↔ f v = true := by
  classical
  simp [assignmentEquiv]

noncomputable def assignmentWeight {V : Type*} [Fintype V] (f : V → Bool) : Poly :=
  ∏ v, bitWeight (f v)

theorem assignmentWeight_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (f : W → Bool) :
    assignmentWeight (f ∘ e) = assignmentWeight f :=
  Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem subsetPolynomial_assignments {V : Type*} [Fintype V] [DecidableEq V] (P : Finset V → Prop) :
    subsetPolynomial P = ∑ f : V → Bool, gate (P ((assignmentEquiv V).symm f)) (assignmentWeight f) := by
  classical
  unfold subsetPolynomial
  apply Fintype.sum_equiv (assignmentEquiv V)
  intro S
  rw [Equiv.symm_apply_apply]
  change gate (P S) (X ^ S.card) = gate (P S) (assignmentWeight (assignmentEquiv V S))
  congr 1
  simp only [assignmentWeight, assignmentEquiv, Equiv.coe_fn_mk, bitWeight, decide_eq_true_eq]
  rw [Finset.prod_ite]
  simp

def sumAssignments (V W : Type*) : ((V ⊕ W) → Bool) ≃ ((V → Bool) × (W → Bool)) where
  toFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  invFun fg := Sum.elim fg.1 fg.2
  left_inv f := by funext v; cases v <;> rfl
  right_inv _ := rfl

def sigmaAssignments {ι : Type*} (V : ι → Type*) :
    ((Sigma V) → Bool) ≃ ((i : ι) → V i → Bool) where
  toFun f i v := f ⟨i, v⟩
  invFun f v := f v.1 v.2
  left_inv _ := rfl
  right_inv _ := rfl

def prodAssignments (V W : Type*) : ((V × W) → Bool) ≃ (V → W → Bool) where
  toFun f v w := f (v, w)
  invFun f p := f p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem assignmentWeight_sum {V W : Type*} [Fintype V] [Fintype W] (f : V → Bool) (g : W → Bool) :
    assignmentWeight (Sum.elim f g) = assignmentWeight f * assignmentWeight g := by
  unfold assignmentWeight
  rw [Fintype.prod_sum_type]
  rfl

theorem assignmentWeight_sigma {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (f : ∀ i, V i → Bool) :
    assignmentWeight ((sigmaAssignments V).symm f) = ∏ i, assignmentWeight (f i) := by
  unfold assignmentWeight
  rw [← univ_sigma_univ, Finset.prod_sigma]
  rfl

theorem assignmentWeight_prod {V W : Type*} [Fintype V] [Fintype W] (f : V → W → Bool) :
    assignmentWeight ((prodAssignments V W).symm f) = ∏ v, assignmentWeight (f v) := by
  unfold assignmentWeight
  rw [Fintype.prod_prod_type]
  rfl

theorem sum_bitWeight {V : Type*} [Fintype V] [DecidableEq V] :
    ∑ f : V → Bool, assignmentWeight f = (1 + X) ^ Fintype.card V := by
  classical
  simp only [assignmentWeight, ← Fintype.prod_sum]
  simp [bitWeight, add_comm]

theorem all_selected_weight {V : Type*} [Fintype V] [DecidableEq V] :
    ∑ f : V → Bool, gate (∀ v, f v = true) (assignmentWeight f) = X ^ Fintype.card V := by
  classical
  simp only [assignmentWeight, gate_prod_univ]
  rw [← Fintype.prod_sum (fun (_ : V) b => gate (b = true) (bitWeight b))]
  simp [gate, bitWeight]

theorem none_selected_weight {V : Type*} [Fintype V] [DecidableEq V] :
    ∑ f : V → Bool, gate (∀ v, f v = false) (assignmentWeight f) = 1 := by
  classical
  simp only [assignmentWeight, gate_prod_univ]
  rw [← Fintype.prod_sum (fun (_ : V) b => gate (b = false) (bitWeight b))]
  simp [gate, bitWeight]

theorem sum_gate_compl {ι : Type*} [Fintype ι] (p : ι → Prop) (v : ι → Poly) :
    (∑ i, gate (p i) (v i)) + (∑ i, gate (¬ p i) (v i)) = ∑ i, v i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [gate, h]

theorem some_selected_add_one {V : Type*} [Fintype V] [DecidableEq V] :
    (∑ f : V → Bool, gate (∃ v, f v = true) (assignmentWeight f)) + 1 =
      (1 + X) ^ Fintype.card V := by
  rw [← (sum_bitWeight (V := V))]
  conv_lhs => arg 2; rw [← (none_selected_weight (V := V))]
  convert sum_gate_compl (fun f : V → Bool => ∃ v, f v = true) assignmentWeight using 3
  simp [Bool.not_eq_true]

end TotalDomination.LayeredCertificate
