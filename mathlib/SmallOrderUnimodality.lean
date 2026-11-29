import SmallOrderCertificate.Assignments
import SmallOrderCertificate.Digits
import SmallOrderCertificate.LocalRows
import SmallOrderCertificate.Tables
import SmallOrderCertificate.Enum

open Finset
open TotalDomination.NeighborhoodCover

namespace TotalDomination.SmallOrder

private def toFinset12 (bits : List Bool) : Finset (Fin 12) :=
  univ.filter fun i : Fin 12 => bits[i.val]?.getD false = true

private def shapeAllowed (pre xs : List Bool) : Shape → Bool
  | .path a b _ => pathAllowed (pre[a]?.getD false) xs (pre[b]?.getD false)
  | .cycle _ => cycleAllowed xs

private theorem decide_mem_toFinset12 (bits : List Bool) (k : ℕ) (hk : k < 12) :
    decide (label12 k ∈ toFinset12 bits) = bits[k]?.getD false := by
  simp only [toFinset12, label12, mem_filter, mem_univ, true_and, Nat.mod_eq_of_lt hk]
  cases bits[k]?.getD false <;> rfl

private theorem decide_mem_prefix (pre tail : List Bool) (a : ℕ)
    (ha : a < pre.length) (h12 : (pre ++ tail).length = 12) :
    decide (label12 a ∈ toFinset12 (pre ++ tail)) = pre[a]?.getD false := by
  have ha12 : a < 12 := by
    have : pre.length ≤ (pre ++ tail).length := by simp
    omega
  rw [decide_mem_toFinset12 _ _ ha12, List.getElem?_append_left ha]

private theorem map_decide_range' (pre xs post : List Bool)
    (h12 : (pre ++ xs ++ post).length = 12) :
    ((List.range' pre.length xs.length).map label12).map
        (fun v => decide (v ∈ toFinset12 (pre ++ xs ++ post))) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_map, List.length_range'] at hi
    have hlt12 : pre.length + i < 12 := by
      simp only [List.length_append] at h12
      omega
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [decide_mem_toFinset12 _ _ hlt12]
    have h1 : pre.length + i < (pre ++ xs).length := by simp; omega
    rw [List.getElem?_append_left h1, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]

private theorem maskWeight_append (xs ys : List Bool) :
    maskWeight (xs ++ ys) = maskWeight xs * maskWeight ys := by
  simp [maskWeight, List.countP_append, pow_add]

private theorem list_sum_map_mul_left {α : Type*} (c : ℕ) (l : List α) (f : α → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem list_sum_map_mul_right {α : Type*} (c : ℕ) (l : List α) (f : α → ℕ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

private theorem countP_ofFn_eq_card {n : ℕ} (g : Fin n → Bool) :
    (List.ofFn g).countP id = (univ.filter fun i : Fin n => g i = true).card := by
  have hsum : ∀ {m : ℕ} (h : Fin m → Bool),
      (List.ofFn h).countP id = ∑ i : Fin m, if h i = true then 1 else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
      cases h 0 <;> simp [Nat.add_comm]
  rw [hsum, card_filter]

private theorem shapeValue_append {j : ℕ} {pre xs : List Bool} {s : Shape}
    (hj : j ≤ pre.length) (hs : s.Valid j) :
    shapeValue (pre ++ xs) s = shapeValue pre s := by
  cases s with
  | path a b k =>
    obtain ⟨hab, hbj, _, _⟩ := hs
    have ha : a < pre.length := by omega
    have hb : b < pre.length := by omega
    simp [shapeValue, List.getElem?_append_left ha, List.getElem?_append_left hb]
  | cycle k =>
    rfl

private theorem shape_rows_iff {j : ℕ} (s : Shape) (hs : s.Valid j)
    (pre xs post : List Bool) (hj : j ≤ pre.length)
    (hxs : xs.length = s.length) (h12 : (pre ++ xs ++ post).length = 12) :
    (∀ row ∈ (s.realize pre.length).rows, ¬ row.2 ⊆ toFinset12 (pre ++ xs ++ post)) ↔
      shapeAllowed pre xs s = true := by
  cases s with
  | path a b k =>
    obtain ⟨hab, hbj, _, _⟩ := hs
    change xs.length = k at hxs
    have hxs' : ((List.range' pre.length k).map label12).map
        (fun v => decide (v ∈ toFinset12 (pre ++ xs ++ post))) = xs := by
      rw [← hxs]
      exact map_decide_range' pre xs post h12
    have ha : decide (label12 a ∈ toFinset12 (pre ++ xs ++ post)) = pre[a]?.getD false := by
      rw [List.append_assoc]
      exact decide_mem_prefix pre (xs ++ post) a (by omega) (by simpa [List.append_assoc] using h12)
    have hb : decide (label12 b ∈ toFinset12 (pre ++ xs ++ post)) = pre[b]?.getD false := by
      rw [List.append_assoc]
      exact decide_mem_prefix pre (xs ++ post) b (by omega) (by simpa [List.append_assoc] using h12)
    have hiff := pathAllowed_iff_rows (toFinset12 (pre ++ xs ++ post))
      (label12 a) (label12 b) ((List.range' pre.length k).map label12)
    rw [ha, hb, hxs'] at hiff
    simpa [Shape.realize, Piece.rows, shapeAllowed] using hiff.symm
  | cycle k =>
    have h3 : 3 ≤ k := hs
    change xs.length = k at hxs
    have hr : label12 pre.length :: (List.range' (pre.length + 1) (k - 1)).map label12 =
        (List.range' pre.length k).map label12 := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, List.range'_succ]
      rfl
    have hxs' : (label12 pre.length :: (List.range' (pre.length + 1) (k - 1)).map label12).map
        (fun v => decide (v ∈ toFinset12 (pre ++ xs ++ post))) = xs := by
      rw [hr, ← hxs]
      exact map_decide_range' pre xs post h12
    have hiff := cycleAllowed_iff_rows (toFinset12 (pre ++ xs ++ post))
      (label12 pre.length) ((List.range' (pre.length + 1) (k - 1)).map label12)
    rw [hxs'] at hiff
    simpa [Shape.realize, shapeAllowed] using hiff.symm

private theorem tail_sum_eq_prod (j : ℕ) :
    ∀ (ss : List Shape) (pre : List Bool),
      j ≤ pre.length →
      pre.length + (ss.map Shape.length).sum = 12 →
      (∀ s ∈ ss, s.Valid j) →
      ((masks (ss.map Shape.length).sum).map fun tail =>
        if ∀ A ∈ (realizedPairs pre.length ss).toFinset, ¬ A ⊆ toFinset12 (pre ++ tail)
        then maskWeight tail else 0).sum =
      (ss.map (shapeValue pre)).prod := by
  intro ss
  induction ss with
  | nil =>
    intro pre _ _ _
    simp [masks, realizedPairs, maskWeight]
  | cons s ss ih =>
    intro pre hj h12 hv
    have hs : s.Valid j := hv s List.mem_cons_self
    have hss : ∀ s' ∈ ss, s'.Valid j := fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at h12 ⊢
    rw [sum_masks_append s.length (ss.map Shape.length).sum]
    have hinner : ∀ xs ∈ masks s.length,
        ((masks (ss.map Shape.length).sum).map fun ys =>
          if ∀ A ∈ (realizedPairs pre.length (s :: ss)).toFinset,
            ¬ A ⊆ toFinset12 (pre ++ (xs ++ ys))
          then maskWeight (xs ++ ys) else 0).sum =
        (if shapeAllowed pre xs s = true then maskWeight xs else 0) *
          (ss.map (shapeValue pre)).prod := by
      intro xs hxs
      have hxlen : xs.length = s.length := mem_masks.mp hxs
      have hmap : ((masks (ss.map Shape.length).sum).map fun ys =>
            if ∀ A ∈ (realizedPairs pre.length (s :: ss)).toFinset,
              ¬ A ⊆ toFinset12 (pre ++ (xs ++ ys))
            then maskWeight (xs ++ ys) else 0) =
          (masks (ss.map Shape.length).sum).map fun ys =>
            (if shapeAllowed pre xs s = true then maskWeight xs else 0) *
              (if ∀ A ∈ (realizedPairs (pre ++ xs).length ss).toFinset,
                ¬ A ⊆ toFinset12 ((pre ++ xs) ++ ys)
              then maskWeight ys else 0) := by
        apply List.map_congr_left
        intro ys hys
        have hylen : ys.length = (ss.map Shape.length).sum := mem_masks.mp hys
        have hlen12 : (pre ++ xs ++ ys).length = 12 := by
          simp only [List.length_append, hxlen, hylen]; omega
        rw [← List.append_assoc, maskWeight_append]
        have hrow := shape_rows_iff s hs pre xs ys hj hxlen hlen12
        have hplen : (pre ++ xs).length = pre.length + s.length := by simp [hxlen]
        have havoid := realizedPairs_cons_avoids (toFinset12 (pre ++ xs ++ ys)) pre.length s ss
        rw [hplen]
        by_cases hc : shapeAllowed pre xs s = true
        · have hrow' : ∀ row ∈ (s.realize pre.length).rows, ¬ row.2 ⊆ toFinset12 (pre ++ xs ++ ys) :=
            hrow.mpr hc
          by_cases htail : ∀ A ∈ (realizedPairs (pre.length + s.length) ss).toFinset,
              ¬ A ⊆ toFinset12 (pre ++ xs ++ ys)
          · rw [if_pos (havoid.mpr ⟨hrow', htail⟩), if_pos hc, if_pos htail]
          · rw [if_neg (fun h => htail (havoid.mp h).2), if_pos hc, if_neg htail, mul_zero]
        · rw [if_neg (fun h => hc (hrow.mp (havoid.mp h).1)), if_neg hc, zero_mul]
      rw [hmap, list_sum_map_mul_left]
      have hih := ih (pre ++ xs) (by simp; omega) (by simp [hxlen]; omega) hss
      rw [hih]
      have hsv : ss.map (shapeValue (pre ++ xs)) = ss.map (shapeValue pre) :=
        List.map_congr_left fun s' hs' => shapeValue_append hj (hss s' hs')
      rw [hsv]
    rw [List.map_congr_left hinner, list_sum_map_mul_right]
    congr 1
    have hsl : s.length ≤ 12 := by omega
    cases s with
    | path a b k =>
      change pathValue k (pre[a]?.getD false) (pre[b]?.getD false) =
        fastPath k (pre[a]?.getD false) (pre[b]?.getD false)
      exact (fastPath_correct k hsl _ _).symm
    | cycle k =>
      change cycleValue k = fastCycle k
      exact (fastCycle_correct k hsl).symm

theorem packedCount_eq_sum (j : ℕ) (hj : j ≤ 12) (ss : List Shape)
    (hv : ∀ s ∈ ss, s.Valid j) (hsum : (ss.map Shape.length).sum = 12 - j) :
    packedCount j ss =
      ∑ S : Finset (Fin 12),
        if ∀ A ∈ (realizedPairs j ss).toFinset, ¬ A ⊆ S then base ^ S.card else 0 := by
  classical
  let e : (Fin 12 → Bool) ≃ Finset (Fin 12) :=
    { toFun := fun g => univ.filter fun i : Fin 12 => g i = true
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun g => by funext i; cases hi : g i <;> simp [hi]
      right_inv := fun S => by ext i; simp }
  have hfn : ∀ g : Fin 12 → Bool, toFinset12 (List.ofFn g) = e g := by
    intro g
    ext i
    have hi : i.val < (List.ofFn g).length := by simp
    simp only [toFinset12, e, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and,
      List.getElem?_eq_getElem hi, List.getElem_ofFn, Fin.eta, Option.getD_some]
  let f : List Bool → ℕ := fun bits =>
    if ∀ A ∈ (realizedPairs j ss).toFinset, ¬ A ⊆ toFinset12 bits
    then maskWeight bits else 0
  have hsum_masks :
      (∑ S : Finset (Fin 12),
        if ∀ A ∈ (realizedPairs j ss).toFinset, ¬ A ⊆ S then base ^ S.card else 0) =
      ((masks 12).map f).sum := by
    rw [sum_masks_eq_sum_fn]
    symm
    apply Fintype.sum_equiv e
    intro g
    dsimp only [f]
    rw [hfn g, maskWeight, countP_ofFn_eq_card]
    congr 1
  rw [hsum_masks]
  have h12 : j + (12 - j) = 12 := by omega
  have hsplit : ((masks 12).map f).sum =
      ((masks j).map fun bits => ((masks (12 - j)).map fun tail => f (bits ++ tail)).sum).sum := by
    simpa only [h12] using sum_masks_append j (12 - j) f
  rw [hsplit]
  unfold packedCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro bits hbits
  have hblen : bits.length = j := mem_masks.mp hbits
  have hmap : ((masks (12 - j)).map fun tail => f (bits ++ tail)) =
    (masks (12 - j)).map fun tail =>
      maskWeight bits *
        (if ∀ A ∈ (realizedPairs bits.length ss).toFinset, ¬ A ⊆ toFinset12 (bits ++ tail)
        then maskWeight tail else 0) := by
    apply List.map_congr_left
    intro tail _
    dsimp only [f]
    rw [hblen, maskWeight_append]
    split_ifs <;> simp only [mul_zero]
  rw [hmap, list_sum_map_mul_left, ← hsum]
  rw [tail_sum_eq_prod j ss bits (by omega) (by omega) hv]

end TotalDomination.SmallOrder

namespace TotalDomination

open Finset SmallOrder

/-- Exclusion of counterexamples of order at most twelve, including disconnected
graphs and graphs with isolated vertices. -/
theorem unimodal_up_to_order_twelve {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : Fintype.card V ≤ 12) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  classical
  by_contra h
  obtain ⟨hn12, hF, hdeg, _, _, _⟩ := totalDomPoly_order_twelve_reduction G hn h
  let W := (univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)
  by_cases hW : W.card ≤ 8
  · exact h (totalDomPoly_unimodal_of_order_twelve_at_most_eight_degree_two G hn12 hF hdeg hW)
  · have hj : Fintype.card V - W.card ≤ 3 := by omega
    obtain ⟨ss, hv, hsum, hcard⟩ := exists_order_twelve_pair_shapes G hn12
    have hpc := pairCheck_of_valid (Fintype.card V - W.card) hj ss hv hsum
    have hcount := packedCount_eq_sum (Fintype.card V - W.card) (by omega) ss hv hsum
    have hr3 : packedRank (packedCount (Fintype.card V - W.card) ss) 3 =
        (avoidingLayer univ (W.image (openNeighborhood G)) 3).card := by
      rw [hcount, packedRank_eq_avoidingLayer_card, hcard 3]
    have hr4 : packedRank (packedCount (Fintype.card V - W.card) ss) 4 =
        (avoidingLayer univ (W.image (openNeighborhood G)) 4).card := by
      rw [hcount, packedRank_eq_avoidingLayer_card, hcard 4]
    have hcert :
        (avoidingLayer univ (W.image (openNeighborhood G)) 3).card ≤ 127 ∨
        (avoidingLayer univ (W.image (openNeighborhood G)) 3).card +
          8 * (Fintype.card V - W.card) ≤
          (avoidingLayer univ (W.image (openNeighborhood G)) 4).card := by
      simpa only [pairCheck, hr3, hr4, Bool.or_eq_true, decide_eq_true_eq] using hpc
    exact h (totalDomPoly_unimodal_of_order_twelve_pair_certificate G hn12 hdeg hcert)

#print axioms unimodal_up_to_order_twelve

end TotalDomination
