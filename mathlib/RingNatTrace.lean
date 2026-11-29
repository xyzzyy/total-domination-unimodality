import RingBalanced

open Finset

namespace TotalDomination.RingTransfer

private def entryNat (x p d w q r s : ℕ) : ℕ :=
  ((if s = 0 then partialWeight x p else 0) +
    (if s = min (r + 1) w then x^p else 0)) *
    (selectedWeight x d + if s = w then x^d else 0)^q

private theorem entryNat_eq (x p d w q : ℕ) (r s : Fin (w + 1)) :
    entryNat x p d w q r s = entry x p d q r s := by
  obtain ⟨a, ha⟩ := r
  obtain ⟨b, hb⟩ := s
  simp [entryNat, entry, advance, ← Fin.val_inj]

private def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + sumNat f n

private theorem sumNat_eq (f : ℕ → ℕ) (n : ℕ) :
    sumNat f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Fin.sum_univ_castSucc]; simp [add_comm]

private def treeEntryNat (x p d w : ℕ) : TransferTree → ℕ → ℕ → ℕ
  | .block q, i, j => entryNat x p d w q i j
  | .join l r, i, j => sumNat (fun k => treeEntryNat x p d w l i k *
      treeEntryNat x p d w r k j) (w + 1)

private theorem treeEntryNat_eq (x p d w : ℕ) (t : TransferTree) (i j : Fin (w + 1)) :
    treeEntryNat x p d w t i j = t.calc x p d w i j := by
  induction t generalizing i j with
  | block q => exact entryNat_eq _ _ _ _ _ _ _
  | join l r hl hr => simp only [treeEntryNat, TransferTree.calc, sumNat_eq, sumFin_eq, hl, hr]

/-- Calculate the diagonal sum with natural-number indices. -/
def traceNat (x p d w : ℕ) (t : TransferTree) : ℕ :=
  sumNat (fun i => treeEntryNat x p d w t i i) (w + 1)

theorem traceNat_eq (x p d w : ℕ) (t : TransferTree) :
    traceNat x p d w t = t.trace x p d w := by
  simp only [traceNat, TransferTree.trace, sumNat_eq, sumFin_eq, treeEntryNat_eq]

#print axioms traceNat_eq

end TotalDomination.RingTransfer
