import CentralModeBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Finset
open scoped BigOperators

namespace TotalDomination

private theorem logThreshold_power {n : ℕ} (hn : 0 < n)
    (hL : 0 < Real.logb 2 (n : ℝ)) :
    (2 : ℝ) ^ (Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) =
      2 * (n : ℝ) * Real.logb 2 (n : ℝ) := by
  simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn),
    Real.rpow_logb (by norm_num) (by norm_num) hL]
  ring

private theorem logThreshold_budget {n : ℕ} (hn : 16 ≤ n) :
    n * (⌈Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 1⌉₊ + 1) ≤
      2 ^ ⌈Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 1⌉₊ := by
  let L := Real.logb 2 (n : ℝ)
  let a := L + Real.logb 2 L + 1
  let d := ⌈a⌉₊
  have hnpos : 0 < n := by omega
  have hL : 4 ≤ L := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hnpos)).mpr
    have h : (2 : ℝ) ^ ((4 : ℕ) : ℝ) ≤ n := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn
    simpa only [Nat.cast_ofNat] using h
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
    norm_num
  have hlog : Real.logb 2 L ≤ L - 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have he : Real.log L = Real.log (L / 4) + Real.log 4 := by
      rw [← Real.log_mul (by positivity : L / 4 ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
      ring_nf
    have hu := Real.log_le_sub_one_of_pos (show 0 < L / 4 by positivity)
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num)), he, h4]
    nlinarith [mul_nonneg (show 0 ≤ L - 4 by linarith)
      (show 0 ≤ Real.log 2 - 1 / 4 by linarith)]
  have ha : a + 1 ≤ 2 * L := by dsimp [a]; linarith
  have halo : 2 ≤ a + 1 := by
    have h := Real.logb_nonneg (b := 2) (by norm_num) (show 1 ≤ L by linarith)
    dsimp [a]
    linarith
  let t := (d : ℝ) - a
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.le_ceil a)
  have hgrowth : 1 + t / 2 ≤ (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hln2)] :
      1 + t / 2 ≤ Real.log 2 * t + 1).trans (Real.add_one_le_exp _)
  have hreal : (n : ℝ) * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ d := calc
    _ ≤ (n : ℝ) * ((a + 1) * (1 + t / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : (d : ℝ) = a + t := by dsimp [t]; ring
      rw [hd]
      calc
        a + t + 1 = a + 1 + 2 * (t / 2) := by ring
        _ ≤ a + 1 + (a + 1) * (t / 2) :=
          add_le_add_left (mul_le_mul_of_nonneg_right halo (by positivity)) _
        _ = _ := by ring
    _ ≤ (n : ℝ) * ((2 * L) * ((2 : ℝ) ^ t)) := by
      gcongr
    _ = (2 : ℝ) ^ a * (2 : ℝ) ^ t := by
      rw [logThreshold_power hnpos (show 0 < L by linarith)]
      ring
    _ = (2 : ℝ) ^ d := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
      congr 1
      dsimp [t]
      ring
  exact_mod_cast hreal

private theorem degree_lower_of_product {n d : ℕ} (hn : 0 < n)
    (hL : 0 < Real.logb 2 (n : ℝ))
    (hp : (2 : ℝ) ^ d < 2 * (n : ℝ) * Real.logb 2 (n : ℝ)) {b : ℕ}
    (hb : Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤ (b : ℝ)) :
    d + 1 ≤ b := by
  rw [← logThreshold_power hn hL, ← Real.rpow_natCast] at hp
  have hd := (Real.rpow_lt_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp hp
  exact Nat.succ_le_of_lt (by exact_mod_cast hd.trans_le hb)

private theorem coeff_eq_choose_of_complete {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : ∀ v u, v ≠ u → G.Adj v u) (k : ℕ) (hk : 2 ≤ k) :
    (totalDomPoly G).coeff k = (Fintype.card V).choose k := by
  classical
  rw [coeff_totalDomPoly, totalDomCoeff]
  have he : (univ.filter fun S : Finset V => (∀ v, ∃ u ∈ S, G.Adj v u) ∧ S.card = k) =
      (univ : Finset V).powersetCard k := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    refine ⟨And.right, fun hS => ⟨fun v => ?_, hS⟩⟩
    have hn : ¬ S ⊆ {v} := by
      intro h
      have h' := card_le_card h
      simp [hS] at h'
      omega
    obtain ⟨u, hu, huv⟩ := not_subset.mp hn
    exact ⟨u, hu, hc v u (by simpa [ne_comm] using huv)⟩
  rw [he, card_powersetCard, card_univ]

private theorem complete_has_central_mode {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 4 ≤ Fintype.card V)
    (hc : ∀ v u, v ≠ u → G.Adj v u) :
    NeighborhoodCover.HasMode (totalDomPoly G).coeff ((Fintype.card V + 1) / 2) := by
  refine ⟨totalDomPoly_monotone_to_middle G, ?_⟩
  intro a ha b hb hab
  clear hb
  change (Fintype.card V + 1) / 2 ≤ a at ha
  rw [coeff_eq_choose_of_complete G hc a (by omega), coeff_eq_choose_of_complete G hc b (by omega)]
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    apply le_trans _ ih
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

private theorem complete_of_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v, Fintype.card V - 1 ≤ G.degree v) :
    ∀ v u, v ≠ u → G.Adj v u := by
  classical
  intro v u hvu
  have hsub : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨fun h => G.not_mem_neighborFinset_self v (h ▸ hw), mem_univ _⟩
  have he := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem (mem_univ v), card_univ, G.card_neighborFinset_eq_degree]
    exact hd v)
  exact (G.mem_neighborFinset v u).mp (he ▸ mem_erase.mpr ⟨hvu.symm, mem_univ _⟩)

/-- Theorem C's sufficient degree bound, with the mode at the upper middle rank. -/
theorem central_mode_of_min_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hdeg : ∀ v, Real.logb 2 (Fintype.card V : ℝ) +
        Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) + 1 ≤ (G.degree v : ℝ)) :
    NeighborhoodCover.HasMode (totalDomPoly G).coeff ((Fintype.card V + 1) / 2) := by
  let n := Fintype.card V
  let L := Real.logb 2 (n : ℝ)
  have hnpos : 0 < n := by omega
  have log_lower (d : ℝ) (h : (2 : ℝ) ^ d < (n : ℝ)) : d < L :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hnpos)).mpr h
  have hL : 2 ≤ L := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hnpos)).mpr
    rw [Real.rpow_two]
    exact_mod_cast hn
  have hLpos : 0 < L := by linarith
  have degree (d : ℕ) (h : (2 : ℝ) ^ d < 2 * (n : ℝ) * L) (v : V) : d + 1 ≤ G.degree v :=
    degree_lower_of_product hnpos hLpos h (hdeg v)
  by_cases h16 : 16 ≤ n
  · exact totalDomPoly_has_central_mode_of_budget G _
      (fun v => Nat.ceil_le.mpr (hdeg v)) (logThreshold_budget h16)
  by_cases h10 : 10 ≤ n
  · apply totalDomPoly_has_central_mode_of_budget G 7
    · apply degree 6
      have hlog : (13 / 4 : ℝ) < L := by
        apply log_lower
        rw [show (13 / 4 : ℝ) = 13 * (4 : ℝ)⁻¹ by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply (Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr
        have h : (2 : ℝ) ^ ((13 : ℕ) : ℝ) < (n : ℝ) ^ ((4 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_natCast]
          exact_mod_cast (show 2 ^ 13 < n ^ 4 from lt_of_lt_of_le (by decide : 2 ^ 13 < 10 ^ 4)
            (Nat.pow_le_pow_left h10 4))
        simpa only [Nat.cast_ofNat] using h
      have hn' : (10 : ℝ) ≤ n := by exact_mod_cast h10
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 10 by linarith) (show 0 ≤ L by linarith)]
    · change n * (7 + 1) ≤ 2 ^ 7
      omega
  by_cases h7 : 7 ≤ n
  · apply totalDomPoly_has_central_mode_of_budget G 6
    · apply degree 5
      have hlog : (5 / 2 : ℝ) < L := by
        apply log_lower
        rw [show (5 / 2 : ℝ) = 5 * (2 : ℝ)⁻¹ by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply (Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr
        have h : (2 : ℝ) ^ ((5 : ℕ) : ℝ) < (n : ℝ) ^ ((2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_natCast]
          exact_mod_cast (show 2 ^ 5 < n ^ 2 from lt_of_lt_of_le (by decide : 2 ^ 5 < 7 ^ 2)
            (Nat.pow_le_pow_left h7 2))
        simpa only [Nat.cast_ofNat] using h
      have hn' : (7 : ℝ) ≤ n := by exact_mod_cast h7
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 7 by linarith) (show 0 ≤ L by linarith)]
    · change n * (6 + 1) ≤ 2 ^ 6
      omega
  rcases eq_or_lt_of_le hn with h4 | h5
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp hnpos
    have hv := G.degree_lt_card_verts v
    have hb := hdeg v
    have hlog : 1 ≤ Real.logb 2 L :=
      (Real.le_logb_iff_rpow_le (by norm_num) hLpos).mpr (by simpa using hL)
    change L + Real.logb 2 L + 1 ≤ (G.degree v : ℝ) at hb
    have hcontra : (4 : ℝ) ≤ G.degree v := by linarith
    have : 4 ≤ G.degree v := by exact_mod_cast hcontra
    omega
  · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast h5
    have hd := degree 4 (by
      norm_num
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 5 by linarith) (show 0 ≤ L by linarith)])
    by_cases h6 : 6 ≤ n
    · exact complete_has_central_mode G hn (complete_of_degree G (fun v => by
        have := hd v
        omega))
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp hnpos
      have hv := G.degree_lt_card_verts v
      have hdv := hd v
      omega

end TotalDomination

#print axioms TotalDomination.central_mode_of_min_degree
