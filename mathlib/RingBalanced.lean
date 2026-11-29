import RingProduct
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.List.OfFn

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.RingTransfer

/-- A parenthesized product with one leaf per A block. -/
inductive TransferTree where
  | block (q : ℕ)
  | join (left right : TransferTree)
  deriving Repr

def TransferTree.blocks : TransferTree → List ℕ
  | .block q => [q]
  | .join l r => l.blocks ++ r.blocks

/-- A finite sum with structural recursion on the number of terms. -/
def sumFin {R : Type*} [AddMonoid R] : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

theorem sumFin_eq {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin n → R) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_succ, ih]

/-- Calculate an entry with a balanced product. -/
def TransferTree.calc {R : Type*} [CommSemiring R] (x : R) (p d w : ℕ) :
    TransferTree → Fin (w + 1) → Fin (w + 1) → R
  | .block q, i, j => entry x p d q i j
  | .join l r, i, j => sumFin (w + 1) fun k => l.calc x p d w i k * r.calc x p d w k j

def TransferTree.trace {R : Type*} [CommSemiring R] (x : R) (p d w : ℕ) (t : TransferTree) : R :=
  sumFin (w + 1) fun i => t.calc x p d w i i

private def entryMatrix {R : Type*} [CommSemiring R] (x : R) (p d w q : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) R :=
  Matrix.of (entry x p d q)

private theorem calc_eq_prod {R : Type*} [CommSemiring R] (x : R) (p d w : ℕ)
    (t : TransferTree) (i j : Fin (w + 1)) :
    t.calc x p d w i j = (t.blocks.map (entryMatrix x p d w)).prod i j := by
  induction t generalizing i j with
  | block q => simp [TransferTree.blocks, TransferTree.calc, entryMatrix]
  | join l r hl hr =>
    simp only [TransferTree.blocks, TransferTree.calc, List.map_append, List.prod_append,
      Matrix.mul_apply, sumFin_eq, hl, hr]

private theorem transferProduct_eq_list {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S]
    (n : ℕ) (M : Fin (n + 1) → S → S → R) (a b : S) :
    transferProduct n M a b = (List.ofFn (fun i => Matrix.of (M i))).prod a b := by
  induction n generalizing a b with
  | zero => simp [transferProduct, List.ofFn_succ]
  | succ n ih =>
    rw [transferProduct, List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp only [ih, Matrix.of_apply]

theorem trace_eq_transfer {R : Type*} [CommSemiring R] (x : R) (n p d w : ℕ)
    (q : Fin (n + 1) → ℕ) (t : TransferTree) (h : t.blocks = List.ofFn q) :
    t.trace x p d w = transferTrace n (fun i => entry x p d (q i) (w := w)) := by
  simp only [TransferTree.trace, sumFin_eq, calc_eq_prod, h, List.map_ofFn, transferTrace,
    transferProduct_eq_list]
  rfl

#print axioms trace_eq_transfer

end TotalDomination.RingTransfer
