import SmallOrderCounts
import Mathlib.Data.List.OfFn

open Finset

namespace TotalDomination.SmallOrder

@[simp]
theorem mem_masks {n : ℕ} {xs : List Bool} : xs ∈ masks n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [masks]
  | succ n ih =>
    cases xs with
    | nil => simp [masks]
    | cons b xs => cases b <;> simp [masks, ih]

theorem masks_nodup (n : ℕ) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    rw [masks, List.nodup_flatMap]
    refine ⟨fun xs _ => by simp, ih.imp ?_⟩
    intro xs ys h zs hz1 hz2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl <;> simp_all

/-- Sum over the list of masks, or equivalently over bit assignments. -/
theorem sum_masks_eq_sum_fn {R : Type*} [AddCommMonoid R] (n : ℕ) (f : List Bool → R) :
    ((masks n).map f).sum = ∑ g : Fin n → Bool, f (List.ofFn g) := by
  classical
  have himage : (univ : Finset (Fin n → Bool)).image List.ofFn = (masks n).toFinset := by
    ext xs
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset, mem_masks]
    refine ⟨fun ⟨g, hg⟩ => by rw [← hg, List.length_ofFn], fun h => ?_⟩
    subst n
    exact ⟨xs.get, List.ofFn_get xs⟩
  rw [← sum_image (fun _ _ _ _ h => List.ofFn_injective h), himage,
    ← List.toFinset_eq (masks_nodup n), sum_eq_multiset_sum]
  rfl

/-- All assignments on a concatenation are the concatenations of assignments
on its two parts. -/
theorem sum_masks_append {R : Type*} [AddCommMonoid R] (n m : ℕ) (f : List Bool → R) :
    ((masks (n + m)).map f).sum =
      ((masks n).map (fun xs => ((masks m).map (fun ys => f (xs ++ ys))).sum)).sum := by
  classical
  let zs := (masks n).flatMap (fun xs => (masks m).map ((xs ++ ·)))
  have he : zs.toFinset = (masks (n + m)).toFinset := by
    ext z
    simp only [zs, List.mem_toFinset, List.mem_flatMap, List.mem_map, mem_masks]
    constructor
    · rintro ⟨xs, hxs, ys, hys, rfl⟩
      simp [hxs, hys]
    · intro hz
      refine ⟨z.take n, by simp [hz], z.drop n, by simp [hz], List.take_append_drop _ _⟩
  have hz : zs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun xs _ => (masks_nodup m).map (fun ys ws h => List.append_cancel_left h),
      List.Pairwise.imp_of_mem ?_ (masks_nodup n)⟩
    intro xs ys hxs hys hxy z hx hy
    obtain ⟨xs', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨ys', hy', hy⟩ := List.mem_map.mp hy
    have hxl := mem_masks.mp hxs
    have hyl := mem_masks.mp hys
    have htake := congrArg (List.take n) hy
    rw [List.take_left' hyl, List.take_left' hxl] at htake
    exact hxy htake.symm
  have hp := List.perm_of_nodup_nodup_toFinset_eq hz (masks_nodup (n + m)) he
  rw [← (hp.map f).sum_eq]
  change (zs.map f).sum = _
  simp [zs, List.flatMap, List.sum_flatten, List.map_map, Function.comp_def]

end TotalDomination.SmallOrder
