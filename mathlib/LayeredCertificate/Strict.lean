import Mathlib.Data.Vector.Basic

namespace TotalDomination.LayeredCertificate

/-- Force the kernel to evaluate an integer before a continuation uses it. -/
def strictNat {α : Type*} (a : ℕ) (k : ℕ → α) : α :=
  match a with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem strictNat_eq {α : Type*} (a : ℕ) (k : ℕ → α) : strictNat a k = k a := by
  cases a <;> rfl

/-- Store the scalar values of a vector before the next transfer step. -/
def strictEntries {α β : Type*} (force : α → (α → β) → β) :
    List α → (List α → β) → β
  | [], k => k []
  | v :: vs, k => force v fun a => strictEntries force vs fun as => k (a :: as)

theorem strictEntries_eq {α β : Type*} (force : α → (α → β) → β)
    (h : ∀ a k, force a k = k a) (vs : List α) (k : List α → β) :
    strictEntries force vs k = k vs := by
  induction vs generalizing k with
  | nil => rfl
  | cons a as ih => simp only [strictEntries, h, ih]

def strictVector {α β : Type*} {n : ℕ} (force : α → (α → β) → β)
    (v : List.Vector α n) (k : List.Vector α n → β) : β :=
  strictEntries force v.val fun vs =>
    if h : vs.length = n then k ⟨vs, h⟩ else k v

theorem strictVector_eq {α β : Type*} {n : ℕ} (force : α → (α → β) → β)
    (h : ∀ a k, force a k = k a) (v : List.Vector α n) (k : List.Vector α n → β) :
    strictVector force v k = k v := by
  rw [strictVector, strictEntries_eq _ h]
  simp only [v.property, dif_pos, Subtype.coe_eta]

end TotalDomination.LayeredCertificate
