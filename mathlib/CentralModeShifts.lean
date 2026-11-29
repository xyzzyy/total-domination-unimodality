import CentralModeBudget
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

open Finset

namespace TotalDomination

namespace CentralModeShifts

/-- The shifts in the lower-bound construction of Theorem C. -/
def shift (b j : ℕ) : ℕ := 2 * b ^ 2 * j + j ^ 2

private theorem shift_strictMono {b : ℕ} (hb : 0 < b) : StrictMono (shift b) := by
  intro i j hij
  unfold shift
  exact add_lt_add_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hij (by positivity)) (Nat.pow_le_pow_left hij.le 2)

private theorem shift_sub (b : ℕ) {i j : ℕ} (h : j ≤ i) :
    shift b i - shift b j = 2 * b ^ 2 * (i - j) + (i ^ 2 - j ^ 2) := by
  unfold shift
  rw [Nat.mul_sub]
  have h₁ := Nat.mul_le_mul_left (2 * b ^ 2) h
  have h₂ := Nat.pow_le_pow_left h 2
  omega

/-- Division of a positive difference recovers the index difference. -/
private theorem shift_sub_div {b i j : ℕ} (hji : j < i) (hi : i < b) :
    (shift b i - shift b j) / (2 * b ^ 2) = i - j := by
  have hb : 0 < b := by omega
  have hpos : 0 < 2 * b ^ 2 := by positivity
  have hrem : i ^ 2 - j ^ 2 < 2 * b ^ 2 := by
    have hsq : i ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hi (by decide)
    omega
  rw [shift_sub b hji.le, Nat.add_comm, Nat.add_mul_div_left _ _ hpos,
    Nat.div_eq_of_lt hrem, zero_add]

/-- Different ordered index pairs give different positive shift differences. -/
theorem positive_difference_injective {b i j u v : ℕ}
    (hji : j < i) (hvu : v < u) (hi : i < b) (hu : u < b)
    (he : shift b i - shift b j = shift b u - shift b v) :
    i = u ∧ j = v := by
  have hdiff : i - j = u - v := by
    rw [← shift_sub_div hji hi, ← shift_sub_div hvu hu, he]
  rw [shift_sub b hji.le, shift_sub b hvu.le, hdiff] at he
  have hsq : i ^ 2 - j ^ 2 = u ^ 2 - v ^ 2 := Nat.add_left_cancel he
  rw [Nat.sq_sub_sq, Nat.sq_sub_sq, hdiff] at hsq
  have hadd := Nat.mul_right_cancel (by omega : 0 < u - v) hsq
  omega

private theorem shift_le_last (b : ℕ) (j : Fin b) : shift b j ≤ shift b (b - 1) :=
  (shift_strictMono (Nat.zero_lt_of_lt j.isLt)).monotone (by omega)

private theorem castShift_injective {m b : ℕ} (hm : 2 * shift b (b - 1) < m) :
    Function.Injective (fun i : Fin b => (shift b i : ZMod m)) := by
  intro i j h
  have hi : shift b i < m := (shift_le_last b i).trans_lt (by omega)
  have hj : shift b j < m := (shift_le_last b j).trans_lt (by omega)
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at he
  exact Fin.ext ((shift_strictMono (Nat.zero_lt_of_lt i.isLt)).injective he)

/-- Distinct nonzero shift differences stay distinct modulo the ring size. -/
theorem modular_difference_injective {m b : ℕ} (hm : 2 * shift b (b - 1) < m)
    {i j u v : Fin b} (hij : i ≠ j)
    (he : (shift b i : ZMod m) - (shift b j : ZMod m) =
      (shift b u : ZMod m) - (shift b v : ZMod m)) :
    i = u ∧ j = v := by
  have hadd : ((shift b i + shift b v : ℕ) : ZMod m) =
      ((shift b u + shift b j : ℕ) : ZMod m) := by
    simp only [Nat.cast_add]
    exact (sub_eq_sub_iff_add_eq_add.mp he)
  have hleft : shift b i + shift b v < m := by
    have := shift_le_last b i
    have := shift_le_last b v
    omega
  have hright : shift b u + shift b j < m := by
    have := shift_le_last b u
    have := shift_le_last b j
    omega
  have hs := congrArg ZMod.val hadd
  rw [ZMod.val_natCast_of_lt hleft, ZMod.val_natCast_of_lt hright] at hs
  have hmono := shift_strictMono (Nat.zero_lt_of_lt i.isLt)
  rcases lt_or_gt_of_ne hij with hij | hij
  · have h := hmono (show (i : ℕ) < j from hij)
    have huv : u < v := by
      by_contra! h'
      have h'' := hmono.monotone (show (v : ℕ) ≤ u from h')
      omega
    have hdiff : shift b j - shift b i = shift b v - shift b u := by omega
    obtain ⟨hj, hi⟩ := positive_difference_injective hij huv j.isLt v.isLt hdiff
    exact ⟨Fin.ext hi, Fin.ext hj⟩
  · have h := hmono (show (j : ℕ) < i from hij)
    have hvu : v < u := by
      by_contra! h'
      have h'' := hmono.monotone (show (u : ℕ) ≤ v from h')
      omega
    have hdiff : shift b i - shift b j = shift b u - shift b v := by omega
    obtain ⟨hi, hj⟩ := positive_difference_injective hij hvu i.isLt u.isLt hdiff
    exact ⟨Fin.ext hi, Fin.ext hj⟩

private def cyclicAdj (b m : ℕ) : (ZMod m ⊕ ZMod m) → (ZMod m ⊕ ZMod m) → Prop
  | .inl x, .inr y | .inr y, .inl x => ∃ j : Fin b, y = x + (shift b j : ZMod m)
  | _, _ => False

/-- The graph on two copies of the cyclic group. -/
def cyclicGraph (b m : ℕ) : SimpleGraph (ZMod m ⊕ ZMod m) where
  Adj := cyclicAdj b m
  symm := by rintro (x | x) (y | y) h <;> exact h
  loopless := by rintro (x | x) h <;> exact h

instance (b m : ℕ) : DecidableRel (cyclicGraph b m).Adj
  | .inl x, .inr y | .inr y, .inl x =>
    inferInstanceAs (Decidable (∃ j : Fin b, y = x + (shift b j : ZMod m)))
  | .inl _, .inl _ | .inr _, .inr _ => inferInstanceAs (Decidable False)

private theorem cyclic_adj_right {b m : ℕ} (x y : ZMod m) :
    (cyclicGraph b m).Adj (.inl x) (.inr y) ↔
      ∃ j : Fin b, y = x + (shift b j : ZMod m) := Iff.rfl

private theorem cyclic_adj_left {b m : ℕ} (x y : ZMod m) :
    (cyclicGraph b m).Adj (.inr y) (.inl x) ↔
      ∃ j : Fin b, x = y - (shift b j : ZMod m) := by
  change (∃ j : Fin b, y = x + (shift b j : ZMod m)) ↔ _
  exact exists_congr (fun _ =>
    ⟨fun h => eq_sub_iff_add_eq.mpr h.symm, fun h => (eq_sub_iff_add_eq.mp h).symm⟩)

theorem degree_cyclicGraph {b m : ℕ} [NeZero m] (hm : 2 * shift b (b - 1) < m)
    (v : ZMod m ⊕ ZMod m) : (cyclicGraph b m).degree v = b := by
  let G := cyclicGraph b m
  change G.degree v = b
  rw [← G.card_neighborFinset_eq_degree]
  cases v with
  | inl x =>
    let f (j : Fin b) : ZMod m ⊕ ZMod m := .inr (x + (shift b j : ZMod m))
    have he : G.neighborFinset (.inl x) = univ.image f := by
      ext v
      cases v with
      | inl y => simp [G, SimpleGraph.mem_neighborFinset, cyclicGraph, cyclicAdj, f]
      | inr y => simp [G, SimpleGraph.mem_neighborFinset, cyclic_adj_right, f, eq_comm]
    rw [he, card_image_of_injective _ (fun _ _ h => castShift_injective hm
      (add_left_cancel (Sum.inr.inj h))), card_univ, Fintype.card_fin]
  | inr y =>
    let f (j : Fin b) : ZMod m ⊕ ZMod m := .inl (y - (shift b j : ZMod m))
    have he : G.neighborFinset (.inr y) = univ.image f := by
      ext v
      cases v with
      | inl x => simp [G, SimpleGraph.mem_neighborFinset, cyclic_adj_left, f, eq_comm]
      | inr x => simp [G, SimpleGraph.mem_neighborFinset, cyclicGraph, cyclicAdj, f]
    rw [he, card_image_of_injective _ (fun _ _ h => castShift_injective hm
      (sub_right_inj.mp (Sum.inl.inj h))), card_univ, Fintype.card_fin]

private theorem same_left_pair {m : ℕ} (x y z z' a b c d : ZMod m)
    (hz : z = x + a) (hz' : z = y + b)
    (hw : z' = x + c) (hw' : z' = y + d) : a - b = c - d := by
  apply sub_eq_sub_iff_add_eq_add.mpr
  calc
    a + d = (x + a) + (y + d) - (x + y) := by abel
    _ = (y + b) + (x + c) - (x + y) := by rw [← hz, ← hz', ← hw', ← hw]
    _ = c + b := by abel

private theorem same_right_pair {m : ℕ} (x y z z' a b c d : ZMod m)
    (hx : x = z + a) (hy : y = z + b)
    (hx' : x = z' + c) (hy' : y = z' + d) : a - b = c - d := by
  calc
    a - b = (z + a) - (z + b) := by abel
    _ = (z' + c) - (z' + d) := by rw [← hx, ← hy, hx', hy']
    _ = c - d := by abel

/-- Distinct vertices of the even-order construction have at most one common neighbor. -/
theorem card_commonNeighbors_cyclicGraph {b m : ℕ} [NeZero m]
    (hm : 2 * shift b (b - 1) < m) {u v : ZMod m ⊕ ZMod m} (huv : u ≠ v) :
    ((openNeighborhood (cyclicGraph b m) u) ∩
      (openNeighborhood (cyclicGraph b m) v)).card ≤ 1 := by
  let G := cyclicGraph b m
  have adj_mem {x y : ZMod m ⊕ ZMod m} :
      y ∈ openNeighborhood G x ↔ G.Adj x y := G.mem_neighborFinset x y
  apply card_le_one_iff.mpr
  intro z w hz hw
  have ⟨huz, hvz⟩ := mem_inter.mp hz
  have ⟨huw, hvw⟩ := mem_inter.mp hw
  have h₁ := adj_mem.mp huz
  have h₂ := adj_mem.mp hvz
  have h₃ := adj_mem.mp huw
  have h₄ := adj_mem.mp hvw
  clear hz hw huz hvz huw hvw adj_mem
  cases u <;> cases v <;> cases z <;> cases w <;> try contradiction
  · rename_i x y z w
    obtain ⟨i, hi⟩ := cyclic_adj_right x z |>.mp h₁
    obtain ⟨j, hj⟩ := cyclic_adj_right y z |>.mp h₂
    obtain ⟨i', hi'⟩ := cyclic_adj_right x w |>.mp h₃
    obtain ⟨j', hj'⟩ := cyclic_adj_right y w |>.mp h₄
    have hij : i ≠ j := by
      rintro rfl
      exact huv (congrArg Sum.inl (add_right_cancel (hi.symm.trans hj)))
    obtain ⟨rfl, _⟩ := modular_difference_injective hm hij
      (same_left_pair x y z w _ _ _ _ hi hj hi' hj')
    exact congrArg Sum.inr (hi.trans hi'.symm)
  · rename_i x y z w
    obtain ⟨i, hi⟩ : ∃ j : Fin b, x = z + (shift b j : ZMod m) := h₁
    obtain ⟨j, hj⟩ : ∃ j : Fin b, y = z + (shift b j : ZMod m) := h₂
    obtain ⟨i', hi'⟩ : ∃ j : Fin b, x = w + (shift b j : ZMod m) := h₃
    obtain ⟨j', hj'⟩ : ∃ j : Fin b, y = w + (shift b j : ZMod m) := h₄
    have hij : i ≠ j := by
      rintro rfl
      exact huv (congrArg Sum.inr (hi.trans hj.symm))
    obtain ⟨rfl, _⟩ := modular_difference_injective hm hij
      (same_right_pair x y z w _ _ _ _ hi hj hi' hj')
    exact congrArg Sum.inl (add_right_cancel (hi.symm.trans hi'))

/-- The spacing between the neighbors of the extra vertex in the odd-order graph. -/
def spacing (b : ℕ) := 2 * shift b (b - 1) + 1

private theorem packed_lt {b m : ℕ}
    (hm : (b - 1) * spacing b + shift b (b - 1) < m) (i : Fin b) :
    (i : ℕ) * spacing b + shift b (b - 1) < m := by
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) hm

private theorem packed_injective {b m : ℕ}
    (hm : (b - 1) * spacing b + shift b (b - 1) < m) :
    Function.Injective (fun i : Fin b => ((i.val * spacing b : ℕ) : ZMod m)) := by
  intro i j he
  have hi : i.val * spacing b < m := by have := packed_lt hm i; omega
  have hj : j.val * spacing b < m := by have := packed_lt hm j; omega
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h
  exact Fin.ext (Nat.mul_right_cancel (by simp [spacing]) h)

private def packed (b m : ℕ) : Finset (ZMod m) :=
  univ.image (fun i : Fin b => ((i.val * spacing b : ℕ) : ZMod m))

private theorem packed_target_unique {b m : ℕ}
    (hm : (b - 1) * spacing b + shift b (b - 1) < m)
    {x y z : ZMod m} (hx : x ∈ packed b m) (hy : y ∈ packed b m)
    (hxz : (cyclicGraph b m).Adj (.inl x) (.inr z))
    (hyz : (cyclicGraph b m).Adj (.inl y) (.inr z)) : x = y := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  obtain ⟨a, ha⟩ := (cyclic_adj_right _ _).mp hxz
  obtain ⟨c, hc⟩ := (cyclic_adj_right _ _).mp hyz
  have h₁ : i.val * spacing b + shift b a < m := by
    have := packed_lt hm i
    have := shift_le_last b a
    omega
  have h₂ : j.val * spacing b + shift b c < m := by
    have := packed_lt hm j
    have := shift_le_last b c
    omega
  have he := congrArg ZMod.val (ha.symm.trans hc)
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast_of_lt h₁,
    ZMod.val_natCast_of_lt h₂] at he
  have hs₁ := shift_le_last b a
  have hs₂ := shift_le_last b c
  have hs : shift b (b - 1) < spacing b := by unfold spacing; omega
  have hij : i = j := by
    apply Fin.ext
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have h' := Nat.mul_le_mul_right (spacing b) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h'
      omega
    · have h' := Nat.mul_le_mul_right (spacing b) (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h'
      omega
  rw [hij]

private def attaches {m : ℕ} (S : Finset (ZMod m)) : ZMod m ⊕ ZMod m → Prop
  | .inl x => x ∈ S
  | .inr _ => False

private instance {m : ℕ} (S : Finset (ZMod m)) : DecidablePred (attaches S)
  | .inl x => inferInstanceAs (Decidable (x ∈ S))
  | .inr _ => inferInstanceAs (Decidable False)

private def extendedAdj (b m : ℕ) (S : Finset (ZMod m)) :
    Option (ZMod m ⊕ ZMod m) → Option (ZMod m ⊕ ZMod m) → Prop
  | some v, some w => (cyclicGraph b m).Adj v w
  | some v, none | none, some v => attaches S v
  | none, none => False

private def extendGraph (b m : ℕ) (S : Finset (ZMod m)) :
    SimpleGraph (Option (ZMod m ⊕ ZMod m)) where
  Adj := extendedAdj b m S
  symm := by
    rintro (v | _) (w | _) h
    any_goals exact h
    exact (cyclicGraph b m).symm h
  loopless := by
    intro v h
    cases v with
    | none => exact h
    | some v => exact (cyclicGraph b m).loopless v h

private instance (b m : ℕ) (S : Finset (ZMod m)) : DecidableRel (extendGraph b m S).Adj
  | some v, some w => inferInstanceAs (Decidable ((cyclicGraph b m).Adj v w))
  | some v, none | none, some v => inferInstanceAs (Decidable (attaches S v))
  | none, none => inferInstanceAs (Decidable False)

/-- The cyclic graph with the extra right vertex from Theorem C. -/
def oddGraph (b m : ℕ) : SimpleGraph (Option (ZMod m ⊕ ZMod m)) :=
  extendGraph b m (packed b m)

instance (b m : ℕ) : DecidableRel (oddGraph b m).Adj :=
  inferInstanceAs (DecidableRel (extendGraph b m (packed b m)).Adj)

private theorem old_neighbors {b m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (v : ZMod m ⊕ ZMod m) :
    (extendGraph b m S).neighborFinset (some v) =
      if attaches S v then insert none (((cyclicGraph b m).neighborFinset v).image some)
      else ((cyclicGraph b m).neighborFinset v).image some := by
  ext w
  cases w <;> by_cases h : attaches S v <;>
    simp [h, SimpleGraph.mem_neighborFinset, extendGraph, extendedAdj]

private theorem new_neighbors {b m : ℕ} [NeZero m] (S : Finset (ZMod m)) :
    (extendGraph b m S).neighborFinset none = S.image (some ∘ Sum.inl) := by
  ext w
  cases w with
  | none => simp [SimpleGraph.mem_neighborFinset, extendGraph, extendedAdj]
  | some w =>
    cases w <;> simp [SimpleGraph.mem_neighborFinset, extendGraph, extendedAdj, attaches]

/-- The added right vertex has degree exactly `b`. -/
theorem degree_none_oddGraph {b m : ℕ} [NeZero m]
    (hpack : (b - 1) * spacing b + shift b (b - 1) < m) :
    (oddGraph b m).degree none = b := by
  change (extendGraph b m (packed b m)).degree none = b
  rw [← (extendGraph b m (packed b m)).card_neighborFinset_eq_degree,
    new_neighbors, card_image_of_injective _ (Option.some_injective _ |>.comp
      Sum.inl_injective), packed, card_image_of_injective _ (packed_injective hpack),
    card_univ, Fintype.card_fin]

/-- The degrees in the odd-order graph are either `b` or `b + 1`. -/
theorem degree_oddGraph {b m : ℕ} [NeZero m] (hm : 2 * shift b (b - 1) < m)
    (hpack : (b - 1) * spacing b + shift b (b - 1) < m)
    (v : Option (ZMod m ⊕ ZMod m)) :
    b ≤ (oddGraph b m).degree v ∧ (oddGraph b m).degree v ≤ b + 1 := by
  change b ≤ (extendGraph b m (packed b m)).degree v ∧
    (extendGraph b m (packed b m)).degree v ≤ b + 1
  rw [← (extendGraph b m (packed b m)).card_neighborFinset_eq_degree]
  cases v with
  | none =>
    rw [(extendGraph b m (packed b m)).card_neighborFinset_eq_degree]
    change b ≤ (oddGraph b m).degree none ∧ (oddGraph b m).degree none ≤ b + 1
    rw [degree_none_oddGraph hpack]
    omega
  | some v =>
    rw [old_neighbors]
    have hcard : (((cyclicGraph b m).neighborFinset v).image some).card = b := by
      rw [card_image_of_injective _ (Option.some_injective _),
        (cyclicGraph b m).card_neighborFinset_eq_degree, degree_cyclicGraph hm]
    split_ifs
    · rw [card_insert_of_not_mem (by simp), hcard]
      omega
    · rw [hcard]
      omega

/-- Distinct vertices have at most two common neighbors after adding the extra vertex. -/
theorem card_commonNeighbors_oddGraph {b m : ℕ} [NeZero m]
    (hm : 2 * shift b (b - 1) < m)
    (hpack : (b - 1) * spacing b + shift b (b - 1) < m)
    {u v : Option (ZMod m ⊕ ZMod m)} (huv : u ≠ v) :
    ((openNeighborhood (oddGraph b m) u) ∩ (openNeighborhood (oddGraph b m) v)).card ≤ 2 := by
  let E := oddGraph b m
  let G := cyclicGraph b m
  have hadj {x y : Option (ZMod m ⊕ ZMod m)} :
      y ∈ openNeighborhood E x ↔ E.Adj x y := E.mem_neighborFinset x y
  have hbase {x y : ZMod m ⊕ ZMod m} :
      y ∈ openNeighborhood G x ↔ G.Adj x y := G.mem_neighborFinset x y
  have hnew (w : ZMod m ⊕ ZMod m) :
      ((openNeighborhood E none) ∩ (openNeighborhood E (some w))).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro z t hz ht
    have ⟨hz₁, hz₂⟩ := mem_inter.mp hz
    have ⟨ht₁, ht₂⟩ := mem_inter.mp ht
    have hza := hadj.mp hz₁
    have hzb := hadj.mp hz₂
    have hta := hadj.mp ht₁
    have htb := hadj.mp ht₂
    cases w <;> cases z with
    | none => exact False.elim hza
    | some z =>
      cases t with
      | none => exact False.elim hta
      | some t =>
        cases z <;> cases t <;> try contradiction
        all_goals
          exact congrArg (some ∘ Sum.inl)
            (packed_target_unique hpack hza hta (G.symm hzb) (G.symm htb))
  cases u with
  | none =>
    cases v with
    | none => exact (huv rfl).elim
    | some w => exact (hnew w).trans (by decide)
  | some u =>
    cases v with
    | none =>
      rw [inter_comm]
      exact (hnew u).trans (by decide)
    | some v =>
      let shared := (openNeighborhood G u) ∩ (openNeighborhood G v)
      have hs : (openNeighborhood E (some u)) ∩ (openNeighborhood E (some v)) ⊆
          insert none (shared.image some) := by
        intro w hw
        cases w with
        | none => exact mem_insert_self _ _
        | some w =>
          obtain ⟨hwu, hwv⟩ := mem_inter.mp hw
          have hu : G.Adj u w := hadj.mp hwu
          have hv : G.Adj v w := hadj.mp hwv
          exact mem_insert_of_mem (mem_image.mpr ⟨w, mem_inter.mpr
            ⟨hbase.mpr hu, hbase.mpr hv⟩, rfl⟩)
      refine (card_le_card hs).trans ?_
      rw [card_insert_of_not_mem (by simp), card_image_of_injective _ (Option.some_injective _)]
      have hcard : shared.card ≤ 1 :=
        card_commonNeighbors_cyclicGraph hm (fun h => huv (congrArg some h))
      omega

end CentralModeShifts

end TotalDomination

#print axioms TotalDomination.CentralModeShifts.modular_difference_injective
#print axioms TotalDomination.CentralModeShifts.degree_cyclicGraph
#print axioms TotalDomination.CentralModeShifts.card_commonNeighbors_cyclicGraph
#print axioms TotalDomination.CentralModeShifts.degree_oddGraph
#print axioms TotalDomination.CentralModeShifts.card_commonNeighbors_oddGraph
#print axioms TotalDomination.CentralModeShifts.degree_none_oddGraph
