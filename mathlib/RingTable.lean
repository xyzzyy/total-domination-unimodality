import RingBalanced

open Finset

namespace TotalDomination.RingTransfer

/-- Evaluate a natural number before passing it to the continuation. -/
def withNat {T : Type*} (n : ℕ) (k : ℕ → T) : T :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[simp] theorem withNat_eq {T : Type*} (n : ℕ) (k : ℕ → T) : withNat n k = k n := by
  cases n <;> rfl

theorem withNat_true (n : ℕ) (k : ℕ → Bool) (h : withNat n k = true) : k n = true :=
  (withNat_eq n k).symm.trans h

/-- Fill a finite table before passing it to the continuation. -/
private def withTable {V T : Type*} (withEntry : V → (V → T) → T) :
    (n : ℕ) → (Fin n → V) → ((Fin n → V) → T) → T
  | 0, f, k => k f
  | n + 1, f, k =>
    withEntry (f 0) fun a => withTable withEntry n (fun i => f i.succ) fun tail =>
      k (Fin.cons a tail)

private theorem withTable_eq {V T : Type*} (withEntry : V → (V → T) → T)
    (h : ∀ v k, withEntry v k = k v) (n : ℕ) (f : Fin n → V) (k : (Fin n → V) → T) :
    withTable withEntry n f k = k f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [withTable, h, ih]
    exact congrArg k (Fin.cons_self_tail f)

private def withMatrix {T : Type*} (n : ℕ) (f : Fin n → Fin n → ℕ)
    (k : (Fin n → Fin n → ℕ) → T) : T :=
  withTable (withTable withNat n) n f k

private theorem withMatrix_eq {T : Type*} (n : ℕ) (f : Fin n → Fin n → ℕ)
    (k : (Fin n → Fin n → ℕ) → T) : withMatrix n f k = k f := by
  unfold withMatrix
  exact withTable_eq _ (withTable_eq withNat withNat_eq n) n f k

private def withProduct {T : Type*} (x p d w : ℕ) :
    TransferTree → ((Fin (w + 1) → Fin (w + 1) → ℕ) → T) → T
  | .block q, k => withMatrix (w + 1) (entry x p d q) k
  | .join l r, k =>
    withProduct x p d w l fun L =>
      withProduct x p d w r fun R =>
        withMatrix (w + 1) (fun i j => sumFin (w + 1) fun s => L i s * R s j) k

private theorem withProduct_eq {T : Type*} (x p d w : ℕ) (t : TransferTree)
    (k : (Fin (w + 1) → Fin (w + 1) → ℕ) → T) :
    withProduct x p d w t k = k (t.calc x p d w) := by
  induction t generalizing k with
  | block q => rw [withProduct, withMatrix_eq]; rfl
  | join l r hl hr => rw [withProduct, hl, hr, withMatrix_eq]; rfl

/-- Evaluate the transfer trace and then use the exact result. -/
def withTransferTrace {T : Type*} (x p d w : ℕ) (t : TransferTree) (k : ℕ → T) : T :=
  withProduct x p d w t fun M => withNat (sumFin (w + 1) fun i => M i i) k

theorem withTransferTrace_eq {T : Type*} (x p d w : ℕ) (t : TransferTree) (k : ℕ → T) :
    withTransferTrace x p d w t k = k (t.trace x p d w) := by
  rw [withTransferTrace, withProduct_eq, withNat_eq, TransferTree.trace]

#print axioms withTransferTrace_eq

end TotalDomination.RingTransfer
