import LayeredCertificate.Packed
import LayeredCertificate.Rotation
import LayeredCertificate.Strict

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

def rotateState (k : Position) : Equiv.Perm State :=
  (stateEquiv.trans (rotateMask k)).trans stateEquiv.symm

theorem packedEntry_rotate (w : Witness) (x : ℕ) (k : Position) (s t : State) :
    packedEntry w x (rotateState k s) (rotateState k t) = packedEntry w x s t := by
  have hd (s : State) : decode (rotateState k s) = rotateMask k (decode s) :=
    stateEquiv.apply_symm_apply _
  rw [packedEntry_correct, packedEntry_correct, hd, hd, transfer_rotate]

theorem pathWeight_permute {R M : Type*} [Semiring R] [Fintype M] (T : M → M → R)
    (e : Equiv.Perm M) (h : ∀ s t, T (e s) (e t) = T s t) (n : ℕ) (s t : M) :
    pathWeight T n (e s) (e t) = pathWeight T n s t := by
  induction n generalizing s with
  | zero => exact h s t
  | succ n ih =>
    simp only [pathWeight]
    exact Fintype.sum_equiv e.symm _ _ fun j => by
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [e.symm_apply_apply, h, ih]

abbrev Orbit := Fin 8

def representative : Orbit → State := ![0, 1, 3, 5, 7, 11, 15, 31]

def orbitOf : State → Orbit :=
  ![0, 1, 1, 2, 1, 3, 2, 4, 1, 3, 3, 5, 2, 5, 4, 6,
    1, 2, 3, 4, 3, 5, 5, 6, 2, 4, 5, 6, 4, 6, 6, 7]

theorem orbitOf_correct : ∀ s : State, ∃ k : Position,
    rotateState k s = representative (orbitOf s) := by decide

def orbitSize (o : Orbit) : ℕ := if o = 0 ∨ o = 7 then 1 else 5

theorem orbitSize_correct (o : Orbit) :
    (univ.filter fun s => orbitOf s = o).card = orbitSize o := by
  have h : ∀ o : Orbit, (univ.filter fun s => orbitOf s = o).card = orbitSize o := by decide
  exact h o

/-- Compute all entries of the current column before using it in the next step. -/
def strictPathColumn (T : Matrix) (t : State) : ℕ → Row
  | 0 => List.Vector.ofFn fun s => (T.get s).get t
  | n + 1 =>
    strictVector strictNat (strictPathColumn T t n) fun c =>
      List.Vector.ofFn fun s => (List.ofFn fun u : State => (T.get s).get u * c.get u).sum

theorem strictPathColumn_eq (T : Matrix) (t : State) (n : ℕ) :
    strictPathColumn T t n = pathColumn T t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [strictPathColumn, strictVector_eq _ strictNat_eq, ih, pathColumn]

def fastTrace (w : Witness) (x : ℕ) : ℕ :=
  strictVector (strictVector strictNat) (packMatrix w x) fun T =>
    (List.ofFn fun o : Orbit =>
      let r := representative o
      orbitSize o * (strictPathColumn T r 6).get r).sum

theorem fastTrace_eq (w : Witness) (x : ℕ) : fastTrace w x = packedTrace w x := by
  simp only [fastTrace, strictVector_eq _ (strictVector_eq _ strictNat_eq), strictPathColumn_eq,
    packedTrace, List.sum_ofFn, pathColumn_correct, packMatrix, List.Vector.get_ofFn]
  let T := packedEntry w x
  let f : Orbit → ℕ := fun o => pathWeight T 6 (representative o) (representative o)
  change (∑ o, orbitSize o * f o) = ∑ s : State, pathWeight T 6 s s
  have h (s : State) : pathWeight T 6 s s = f (orbitOf s) := by
    obtain ⟨k, hk⟩ := orbitOf_correct s
    unfold f
    rw [← hk]
    exact (pathWeight_permute T (rotateState k) (packedEntry_rotate w x k) 6 s s).symm
  simp only [h, ← orbitSize_correct, ← nsmul_eq_mul, Nat.nsmul_eq_mul]
  calc
    _ = ∑ o : Orbit, ∑ _s ∈ univ.filter (fun s => orbitOf s = o), f o := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = _ := Finset.sum_fiberwise' univ orbitOf f

def fastPacked (w : Witness) : ℕ :=
  let x := digitBase w
  bridgeValue w x * fastTrace w x

theorem fastPacked_eq (w : Witness) : fastPacked w = packedPolynomial w := by
  simp only [fastPacked, packedPolynomial, fastTrace_eq]

def computedCoefficients (w : Witness) (degrees : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  strictNat (fastPacked w) fun p =>
    let b := digitBase w
    let coefficient := fun k => p / b ^ k % b
    (coefficient degrees.1, coefficient degrees.2.1, coefficient degrees.2.2)

noncomputable def graphCoefficients (w : Witness) (degrees : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (totalDomCoeff (graph w) degrees.1, totalDomCoeff (graph w) degrees.2.1,
    totalDomCoeff (graph w) degrees.2.2)

theorem computedCoefficients_correct (w : Witness) (degrees : ℕ × ℕ × ℕ) :
    computedCoefficients w degrees = graphCoefficients w degrees := by
  simp only [computedCoefficients, strictNat_eq, fastPacked_eq]
  change (packedCoeff w degrees.1, packedCoeff w degrees.2.1, packedCoeff w degrees.2.2) = _
  simp only [graphCoefficients, packedCoeff_correct, coeff_totalDomPoly]

end TotalDomination.LayeredCertificate
