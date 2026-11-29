import LayeredCertificate.Paths
import LayeredCertificate.Digits
import Mathlib.Data.Vector.Basic

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

abbrev State := Fin 32

def decode (s : State) : Mask := fun j => s.val.testBit j.val

def encode (m : Mask) : State :=
  Fin.ofNat ((if m 0 then 1 else 0) + (if m 1 then 2 else 0) + (if m 2 then 4 else 0) +
    (if m 3 then 8 else 0) + (if m 4 then 16 else 0))

def stateEquiv : State ≃ Mask where
  toFun := decode
  invFun := encode
  left_inv := by
    have h : ∀ s : State, encode (decode s) = s := by decide
    exact h
  right_inv := by
    have h : ∀ m : Mask, decode (encode m) = m := by decide
    exact h

def bridgeValue (w : Witness) (x : ℕ) : ℕ :=
  x ^ guards w * ((1 + x) ^ bridgeKinds w - 1) ^ 105

theorem eval_bridgeFactor (w : Witness) (x : ℕ) : (bridgeFactor w).eval x = bridgeValue w x := by
  have h := congrArg (Polynomial.eval x) (someSelected_add_one (BridgeKind w))
  simp only [eval_add, eval_one, eval_pow, eval_X, card_bridgeKind] at h
  have he : (someSelected (BridgeKind w)).eval x = (1 + x) ^ bridgeKinds w - 1 := by omega
  simp [bridgeFactor, bridgeValue, he]

def aValue (x : ℕ) (missing : Bool) : ℕ :=
  if missing then (1 + x) ^ 3 - x ^ 3 else x ^ 3

theorem eval_aWeight (x : ℕ) (m : Bool) : (aWeight m).eval x = aValue x m := by
  have h := congrArg (Polynomial.eval x) (someMissing_add_full (Fin 3))
  simp only [eval_add, eval_one, eval_pow, eval_X, Fintype.card_fin] at h
  have he : (someMissing (Fin 3)).eval x = (1 + x) ^ 3 - x ^ 3 := by omega
  cases m <;> simp [aWeight, aValue, he]

def bValue (x g : ℕ) (free : Bool) : ℕ :=
  x * (1 + x) ^ (2 * g) + if free then ((1 + x) ^ 2 - 1) ^ g else 0

theorem eval_bWeight (x g : ℕ) (p : Prop) [Decidable p] :
    (bWeight g p).eval x = bValue x g (decide p) := by
  have h := congrArg (Polynomial.eval x) (someSelected_add_one (Fin 2))
  simp only [eval_add, eval_one, eval_pow, eval_X, Fintype.card_fin] at h
  have he : (someSelected (Fin 2)).eval x = (1 + x) ^ 2 - 1 := by omega
  by_cases hp : p <;> simp [bWeight, bValue, selectedB, omittedB, hp, he]

abbrev Bucket := Bool × Bool

def classifyB (w : Witness) (s t : Mask) (z : Position × Fin 8) : Bucket :=
  (decide ((profile w z.2).guards = 5), decide (maskEligible w s t z.1 z.2))

def guardsOf (five : Bool) : ℕ := if five then 5 else 4

def bucketCount (w : Witness) (s t : Mask) (c : Bucket) : ℕ :=
  (List.ofFn (fun (j : Position) =>
    (List.ofFn (fun (r : Fin 8) => if classifyB w s t (j, r) = c then 1 else 0)).sum)).sum

theorem bucketCount_eq (w : Witness) (s t : Mask) (c : Bucket) :
    bucketCount w s t c = (univ.filter fun z => classifyB w s t z = c).card := by
  simp only [bucketCount, List.sum_ofFn]
  rw [card_filter, Fintype.sum_prod_type]

def packedEntry (w : Witness) (x : ℕ) (s t : State) : ℕ :=
  let s := decode s
  let t := decode t
  (List.ofFn fun j : Position => aValue x (t j)).prod *
    ((bValue x 4 false ^ bucketCount w s t (false, false)) *
      (bValue x 4 true ^ bucketCount w s t (false, true)) *
      (bValue x 5 false ^ bucketCount w s t (true, false)) *
      (bValue x 5 true ^ bucketCount w s t (true, true)))

set_option maxHeartbeats 800000 in
theorem packedEntry_correct (w : Witness) (x : ℕ) (s t : State) :
    packedEntry w x s t = (transfer w (decode s) (decode t)).eval x := by
  have hg : ∀ (w : Witness) (r : Fin 8),
      guardsOf (decide ((profile w r).guards = 5)) = (profile w r).guards := by decide
  let f : Bucket → ℕ := fun c => bValue x (guardsOf c.1) c.2
  let g := classifyB w (decode s) (decode t)
  calc
    _ = (∏ j : Position, aValue x (decode t j)) *
        ∏ c : Bucket, f c ^ (univ.filter fun z => g z = c).card := by
      simp only [packedEntry, List.prod_ofFn, bucketCount_eq, Fintype.prod_prod_type, Fintype.prod_bool]
      simp only [f, g, guardsOf, Bool.false_eq_true, if_false, if_true]
      ac_rfl
    _ = (∏ j : Position, aValue x (decode t j)) * ∏ z : Position × Fin 8, f (g z) := by
      rw [← Finset.prod_fiberwise' univ g f]
      simp only [Finset.prod_const]
    _ = _ := by
      simp only [transfer, eval_mul, eval_prod, eval_aWeight, eval_bWeight, Fintype.prod_prod_type,
        f, g, classifyB, hg]

abbrev Row := List.Vector ℕ 32
abbrev Matrix := List.Vector Row 32

def packMatrix (w : Witness) (x : ℕ) : Matrix :=
  List.Vector.ofFn fun s => List.Vector.ofFn fun t => packedEntry w x s t

def pathColumn (T : Matrix) (t : State) : ℕ → Row
  | 0 => List.Vector.ofFn fun s => (T.get s).get t
  | n + 1 =>
    let c := pathColumn T t n
    List.Vector.ofFn fun s => (List.ofFn fun u : State => (T.get s).get u * c.get u).sum

theorem pathColumn_correct (T : Matrix) (n : ℕ) (s t : State) :
    (pathColumn T t n).get s = pathWeight (fun i j => (T.get i).get j) n s t := by
  induction n generalizing s with
  | zero => simp [pathColumn, pathWeight, List.Vector.get_ofFn]
  | succ n ih => simp only [pathColumn, pathWeight, List.Vector.get_ofFn, List.sum_ofFn, ih]

def packedTrace (w : Witness) (x : ℕ) : ℕ :=
  let T := packMatrix w x
  (List.ofFn fun s : State => (pathColumn T s 6).get s).sum

private theorem pathWeight_reindex {R M N : Type*} [Semiring R] [Fintype M] [Fintype N]
    (T : N → N → R) (e : M ≃ N) (n : ℕ) (s t : M) :
    pathWeight (fun i j => T (e i) (e j)) n s t = pathWeight T n (e s) (e t) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [pathWeight, ih]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem pathWeight_eval {M : Type*} [Fintype M] (T : M → M → Poly)
    (x n : ℕ) (s t : M) :
    pathWeight (fun i j => (T i j).eval x) n s t = (pathWeight T n s t).eval x := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [pathWeight, eval_finset_sum, eval_mul, ih]

set_option maxHeartbeats 800000 in
theorem packedTrace_correct (w : Witness) (x : ℕ) :
    packedTrace w x = (cyclicMaskCount w).eval x := by
  rw [cyclicMaskCount_eq_paths, eval_finset_sum]
  simp only [packedTrace, List.sum_ofFn, pathColumn_correct, packMatrix, List.Vector.get_ofFn,
    packedEntry_correct, pathWeight_eval]
  refine Fintype.sum_equiv stateEquiv _ _ (fun s => ?_)
  rw [← pathWeight_reindex (transfer w) stateEquiv]
  rfl

def digitBase (w : Witness) : ℕ := 2 ^ (order w + 1)

def packedPolynomial (w : Witness) : ℕ :=
  let x := digitBase w
  bridgeValue w x * packedTrace w x

def packedCoeff (w : Witness) (k : ℕ) : ℕ :=
  packedPolynomial w / digitBase w ^ k % digitBase w

theorem packedCoeff_correct (w : Witness) (k : ℕ) :
    packedCoeff w k = (totalDomPoly (graph w)).coeff k := by
  have hEval : packedPolynomial w = (totalDomPoly (graph w)).eval (digitBase w) := by
    rw [totalDomPoly_eq_cyclicMaskCount, eval_mul, eval_bridgeFactor, ← packedTrace_correct]
    rfl
  have hBound (i : ℕ) : (totalDomPoly (graph w)).coeff i < digitBase w :=
    by simpa only [digitBase, graph_order] using totalDomCoeff_lt_base (graph w) i
  unfold packedCoeff
  rw [hEval]
  exact coeff_of_eval (p := totalDomPoly (graph w)) (b := digitBase w)
    (Nat.pow_pos (by decide)) hBound k

#print axioms packedCoeff_correct

end TotalDomination.LayeredCertificate
