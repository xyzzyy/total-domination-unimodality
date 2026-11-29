import RingWitness
import RingTable
import Mathlib.Algebra.Polynomial.Eval.Degree

open Finset Polynomial
open scoped BigOperators Classical

namespace TotalDomination.RingTransfer

/-- Change the base of a packed coefficient list by splitting the digit range in half. -/
def widenDigits (small large : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, count, x => if count = 0 then 0 else x % small
  | f + 1, count, x =>
    let left := count / 2
    let scale := powBits small 16 left
    widenDigits small large f left (x % scale) +
      widenDigits small large f (count - left) (x / scale) * powBits large 16 left

private theorem widenDigits_eq_sum (small large f count x : ℕ)
    (hsmall : 0 < small) (hc : count ≤ 2^f) (h16 : count < 2^16) :
    widenDigits small large f count x = ∑ k ∈ range count, packedDigit small x k * large^k := by
  induction f generalizing count x with
  | zero =>
    have h : count = 0 ∨ count = 1 := by simp at hc; omega
    rcases h with rfl | rfl <;> simp [widenDigits, packedDigit]
  | succ f ih =>
    let left := count / 2
    have hle : left ≤ count := Nat.div_le_self _ _
    rw [pow_succ] at hc
    have hl : left ≤ 2^f := by omega
    have hr : count - left ≤ 2^f := by omega
    have hcut : left + (count - left) = count := by omega
    change widenDigits small large f left (x % powBits small 16 left) +
      widenDigits small large f (count - left) (x / powBits small 16 left) * powBits large 16 left = _
    rw [powBits_eq _ _ _ (hle.trans_lt h16), powBits_eq _ _ _ (hle.trans_lt h16),
      ih _ _ hl (hle.trans_lt h16), ih _ _ hr (by omega), sum_mul]
    conv_rhs => rw [← hcut, sum_range_add]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [packedDigit_mod _ _ _ _ hsmall (mem_range.mp hk)]
    · refine sum_congr rfl fun k _ => ?_
      rw [packedDigit_div, pow_add]
      ac_rfl

theorem widenDigits_eq_eval (P : Polynomial ℕ) (small large f count : ℕ)
    (hsmall : 0 < small) (hcoeff : ∀ k, P.coeff k < small) (hdeg : P.natDegree < count)
    (hc : count ≤ 2^f) (h16 : count < 2^16) :
    widenDigits small large f count (P.eval small) = P.eval large := by
  rw [widenDigits_eq_sum _ _ _ _ _ hsmall hc h16, eval_eq_sum_range' hdeg large]
  simp only [packedDigit, digit_eq_coeff _ _ _ hsmall hcoeff]

theorem subsetPolynomial_coeff_le_pow {V : Type*} [Fintype V] (P : Finset V → Prop) (k : ℕ) :
    (subsetPolynomial P).coeff k ≤ 2 ^ Fintype.card V := by
  rw [subsetPolynomial_coeff_count]
  exact (card_filter_le _ _).trans_eq (by rw [← powerset_univ, card_powerset, card_univ])

theorem subsetPolynomial_degree_le {V : Type*} [Fintype V] (P : Finset V → Prop) :
    (subsetPolynomial P).natDegree ≤ Fintype.card V := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [subsetPolynomial_coeff_count, card_eq_zero, eq_empty_iff_forall_not_mem]
  intro S hS
  exact (not_le_of_gt hk) ((mem_filter.mp hS).2.2 ▸ S.card_le_univ)

/-- Evaluate the transfer with a base sized for the variable subsets.
    Widen its digits before applying the free-vertex factor. -/
def packedRingWiden (order p d w free vars : ℕ) (tree : TransferTree) : ℕ :=
  let base := ringBase order
  let small := ringBase vars
  withTransferTrace small p d w tree fun h =>
    base * powBits (1 + base) 16 free * widenDigits small base 12 (vars + 1) h

theorem card_variables {m p d : ℕ} (q : Fin m → ℕ) :
    Fintype.card (Variables m p d q) = m * p + (∑ i, q i) + (∑ i, q i) * d := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  ac_rfl

theorem eval_graph_eq_packedWiden {n p w d : ℕ} {q : Fin (n + 1) → ℕ}
    [Nonempty (Clauses (n + 1) p w d q)] (hw : w ≤ n + 1)
    (tree : TransferTree) (ht : tree.blocks = List.ofFn q) (order free vars : ℕ)
    (hc : free = Fintype.card (Clauses (n + 1) p w d q) + 1)
    (hf : free < 2^16) (hvar : Fintype.card (Variables (n + 1) p d q) = vars)
    (hlim : vars + 1 ≤ 2^12) :
    (totalDomPoly (graph (n + 1) p w d q hw)).eval (ringBase order) =
      packedRingWiden order p d w free vars tree := by
  let P (T : Finset (Variables (n + 1) p d q)) := ∀ c, ∃ u ∈ T, incident (p := p) hw c u
  have heval (x : ℕ) : (subsetPolynomial P).eval x = tree.trace x p d w := by
    rw [trace_eq_transfer _ _ _ _ _ _ _ ht]
    change evalRingHom x (subsetPolynomial P) = _
    rw [variablePolynomial_eq_transfer hw]
    simp only [transferTrace, map_sum, map_transferProduct, map_entry, coe_evalRingHom, eval_X]
  have hsBound : vars + 1 < 2^16 := by omega
  have hbase : ringBase vars = 2^(vars + 1) := powBits_eq _ _ _ hsBound
  have hb : 0 < ringBase vars := hbase ▸ pow_pos (by decide) _
  have hcoeff (k : ℕ) : (subsetPolynomial P).coeff k < ringBase vars := by
    apply (subsetPolynomial_coeff_le_pow P k).trans_lt
    rw [hvar, hbase, pow_succ]
    have h : 0 < 2^vars := by positivity
    omega
  have hdeg : (subsetPolynomial P).natDegree < vars + 1 := by
    simpa only [← hvar, Nat.lt_succ_iff] using subsetPolynomial_degree_le P
  have hwiden := widenDigits_eq_eval (subsetPolynomial P) _ (ringBase order) 12 _
    hb hcoeff hdeg hlim hsBound
  rw [heval] at hwiden
  rw [graph_factor hw]
  simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one]
  rw [packedRingWiden, withTransferTrace_eq, powBits_eq _ _ _ hf, hc, hwiden]

#print axioms eval_graph_eq_packedWiden

end TotalDomination.RingTransfer
