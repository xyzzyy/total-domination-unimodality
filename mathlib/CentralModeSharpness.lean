import CentralMode
import CentralModeShifts
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Sharpness of Theorem C

This file proves the lower-bound half of Theorem C in the manuscript.
For every sufficiently large order `n`, it builds a graph whose minimum degree
is `⌊log₂ n + log₂ log₂ n - 3⌋`, whose total domination coefficients rise
strictly after rank `⌈n / 2⌉`, and which therefore has no mode at `⌈n / 2⌉`.

The even orders use the two-copy cyclic graph `CentralModeShifts.cyclicGraph`.
The odd orders use `CentralModeShifts.oddGraph`, which adds one right vertex.
-/

open Finset
open scoped BigOperators

namespace TotalDomination

namespace NeighborhoodCover

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem choose_mul_descFactorial {n k b : ℕ} (hk : k + b ≤ n) :
    (n - b).choose k * n.descFactorial b = n.choose k * (n - k).descFactorial b := by
  have hn := Nat.choose_mul (n := n) (k := n - k) (s := b) (by omega) (by omega)
  rw [Nat.choose_symm (show k ≤ n by omega),
    show n - k - b = n - b - k by omega,
    Nat.choose_symm (show k ≤ n - b by omega)] at hn
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = b.factorial * (n.choose b * (n - b).choose k) := by ac_rfl
    _ = b.factorial * (n.choose k * (n - k).choose b) := by rw [hn]
    _ = _ := by ac_rfl

/-- At the central rank, avoiding `r` points costs at most a factor
`2 ^ r / (1 - r (2r + 1) / n)`. -/
theorem choose_avoid_sharp (n r : ℕ) (hr : r * (2 * r + 1) ≤ n) :
    n.choose ((n + 1) / 2) * (n - r * (2 * r + 1)) ≤
      2 ^ r * n * (n - r).choose ((n + 1) / 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [Nat.mul_comm]
  let k := (n + 1) / 2
  have hbn : 2 * r + 1 ≤ n := (Nat.le_mul_of_pos_left _ hrpos).trans hr
  have hk : k + r ≤ n := by omega
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  let x : ℚ := 1 - (2 * (r : ℚ) + 1) / (n : ℚ)
  have hxn : x * n = n - (2 * (r : ℚ) + 1) := by
    dsimp [x]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hnpos.ne']
  have hx : 0 ≤ x := by
    have hbn' : 2 * (r : ℚ) + 1 ≤ n := by exact_mod_cast hbn
    exact nonneg_of_mul_nonneg_left (hxn ▸ sub_nonneg.mpr hbn') hnpos
  have hbernoulli : 1 - (r : ℚ) * (2 * (r : ℚ) + 1) / n ≤ x ^ r := by
    apply le_trans _ (one_add_mul_sub_le_pow (by linarith : -1 ≤ x) r)
    apply le_of_eq
    dsimp [x]
    ring
  have hprod : (x * (n : ℚ)) ^ r ≤ 2 ^ r * ((n - k).descFactorial r : ℚ) := calc
    _ = ∏ _ ∈ range r, x * (n : ℚ) := by simp
    _ ≤ ∏ i ∈ range r, 2 * ((n - k - i : ℕ) : ℚ) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro i hi
      rw [hxn]
      have hi' := mem_range.mp hi
      have hpoint : n ≤ 2 * (n - k - i) + (2 * r + 1) := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast hpoint)
    _ = _ := by rw [prod_mul_distrib, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      prod_const, card_range]
  have hdesc : (n.descFactorial r : ℚ) ≤ (n : ℚ) ^ r := calc
    _ = ∏ i ∈ range r, ((n - i : ℕ) : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    _ ≤ ∏ _ ∈ range r, (n : ℚ) :=
      prod_le_prod (fun _ _ => by positivity) (fun i _ => by exact_mod_cast Nat.sub_le n i)
    _ = _ := by simp
  have hid : ((n - r).choose k : ℚ) * (n.descFactorial r : ℚ) =
      (n.choose k : ℚ) * ((n - k).descFactorial r : ℚ) := by
    exact_mod_cast choose_mul_descFactorial hk
  have h1 : (n.choose k : ℚ) * (x ^ r * (n : ℚ) ^ r) ≤
      (2 ^ r * ((n - r).choose k : ℚ)) * (n : ℚ) ^ r := calc
    _ = (n.choose k : ℚ) * (x * (n : ℚ)) ^ r := by rw [mul_pow]
    _ ≤ (n.choose k : ℚ) * (2 ^ r * ((n - k).descFactorial r : ℚ)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 ^ r * (((n - r).choose k : ℚ) * (n.descFactorial r : ℚ)) := by rw [hid]; ring
    _ ≤ 2 ^ r * (((n - r).choose k : ℚ) * (n : ℚ) ^ r) := by gcongr
    _ = _ := by ring
  have h2 : (n.choose k : ℚ) * x ^ r ≤ 2 ^ r * ((n - r).choose k : ℚ) := by
    have hnr : (0 : ℚ) < (n : ℚ) ^ r := by positivity
    refine le_of_mul_le_mul_right ?_ hnr
    calc
      _ = (n.choose k : ℚ) * (x ^ r * (n : ℚ) ^ r) := by ring
      _ ≤ _ := h1
  have h3 : (n.choose k : ℚ) * (1 - (r : ℚ) * (2 * (r : ℚ) + 1) / n) ≤
      2 ^ r * ((n - r).choose k : ℚ) :=
    (mul_le_mul_of_nonneg_left hbernoulli (by positivity)).trans h2
  have hcast : ((n.choose k * (n - r * (2 * r + 1)) : ℕ) : ℚ) ≤
      ((2 ^ r * n * (n - r).choose k : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hr]
    have he : (n : ℚ) - (r : ℚ) * (2 * (r : ℚ) + 1) =
        (n : ℚ) * (1 - (r : ℚ) * (2 * (r : ℚ) + 1) / n) := by
      field_simp
    rw [he]
    calc
      _ = (n : ℚ) * ((n.choose k : ℚ) * (1 - (r : ℚ) * (2 * (r : ℚ) + 1) / n)) := by ring
      _ ≤ (n : ℚ) * (2 ^ r * ((n - r).choose k : ℚ)) :=
        mul_le_mul_of_nonneg_left h3 hnpos.le
      _ = _ := by ring
  exact_mod_cast hcast

/-- Sparse neighborhoods with degrees `b` or `b + 1` force a strict rise after the middle. -/
theorem rise_after_middle_of_sparse (N : V → Finset V) (b : ℕ) (hb : 2 ≤ b)
    (hdeg : ∀ v, b ≤ (N v).card ∧ (N v).card ≤ b + 1)
    (hint : ∀ u v, u ≠ v → (N u ∩ N v).card ≤ 2)
    (heps : 10 * Fintype.card V ≤ 2 ^ (b - 2))
    (hdelta : 10 * ((b + 1) * (2 * (b + 1) + 1)) ≤ Fintype.card V)
    (hmain : 100 * 2 ^ (b + 2) < 81 * (Fintype.card V * b)) :
    count N ((Fintype.card V + 1) / 2) < count N ((Fintype.card V + 1) / 2 + 1) := by
  classical
  apply increase_after_middle_of_uniqueMisses
  set n := Fintype.card V with hn
  set k := (n + 1) / 2 with hk
  have hcentral : n ≤ 2 * k := by omega
  have hnpos : 0 < n := by
    have : 0 < 10 * ((b + 1) * (2 * (b + 1) + 1)) := by positivity
    omega
  set C := n.choose k with hC
  set P := 2 ^ (b - 2) with hP
  set Q := 2 ^ (b + 1) with hQ
  have per (u : V) :
      81 * b * C ≤ 100 * Q * ((N u).card * (uniqueMisses N k u).card) := by
    set r := (N u).card with hr
    set D := (n - r).choose k with hD
    set U := (uniqueMisses N k u).card with hU
    have hru := hdeg u
    have hpair (j : V) (hj : j ∈ univ.erase u) :
        P * (n - (N u ∪ N j).card).choose k ≤ D := by
      have hju : j ≠ u := (mem_erase.mp hj).1
      have hsd : b - 2 ≤ (N j \ N u).card := by
        have h1 := hint j u hju
        have h2 : (N j \ N u).card + (N j ∩ N u).card = (N j).card :=
          card_sdiff_add_card_inter _ _
        have := hdeg j
        omega
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsd)).trans
        (scaled_pairMiss_le N k hcentral u j)
    set S := ∑ j ∈ univ.erase u, (n - (N u ∪ N j).card).choose k with hS
    have hsum : P * S ≤ n * D := by
      rw [hS, mul_sum]
      calc
        _ ≤ ∑ _j ∈ univ.erase u, D := sum_le_sum hpair
        _ = (n - 1) * D := by
          rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul]
        _ ≤ n * D := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hunion : D ≤ U + S := choose_le_uniqueMisses_add_pairMisses N k u
    have hA : 9 * D ≤ 10 * U := by
      have h1 : P * D ≤ P * U + P * S := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left _ hunion
      have h2 : 10 * n * D ≤ P * D := Nat.mul_le_mul_right _ heps
      have h3 : P * (9 * D) ≤ P * (10 * U) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    have hB : 9 * C ≤ 10 * Q * D := by
      have hrr : r * (2 * r + 1) ≤ (b + 1) * (2 * (b + 1) + 1) :=
        Nat.mul_le_mul hru.2 (by omega)
      have hsharp := choose_avoid_sharp n r (by omega)
      rw [← hk, ← hC, ← hD] at hsharp
      obtain ⟨t, ht⟩ : ∃ t, t = r * (2 * r + 1) := ⟨_, rfl⟩
      rw [← ht] at hsharp hrr
      have h4 : 9 * n ≤ 10 * (n - t) := by omega
      have hpow : 2 ^ r ≤ Q := Nat.pow_le_pow_right (by decide) hru.2
      have h5 : n * (9 * C) ≤ n * (10 * Q * D) := calc
        n * (9 * C) = C * (9 * n) := by ring
        _ ≤ C * (10 * (n - t)) := Nat.mul_le_mul_left _ h4
        _ = 10 * (C * (n - t)) := by ring
        _ ≤ 10 * (2 ^ r * n * D) := Nat.mul_le_mul_left _ hsharp
        _ ≤ 10 * (Q * n * D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow))
        _ = n * (10 * Q * D) := by ring
      exact Nat.le_of_mul_le_mul_left h5 hnpos
    have h6 : 81 * C ≤ 100 * Q * U := by
      have h7 := Nat.mul_le_mul_left (10 * Q) hA
      have h8 := Nat.mul_le_mul_left 9 hB
      nlinarith
    calc
      81 * b * C = b * (81 * C) := by ring
      _ ≤ b * (100 * Q * U) := Nat.mul_le_mul_left _ h6
      _ ≤ r * (100 * Q * U) := Nat.mul_le_mul_right _ hru.1
      _ = 100 * Q * (r * U) := by ring
  have hall : n * (81 * b * C) ≤
      100 * Q * ∑ u : V, (N u).card * (uniqueMisses N k u).card := by
    rw [mul_sum]
    calc
      n * (81 * b * C) = ∑ _u : V, 81 * b * C := by
        rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ _ := sum_le_sum (fun u _ => per u)
  have hCpos : 0 < C := Nat.choose_pos (by omega)
  by_contra hcon
  push_neg at hcon
  have h1 := Nat.mul_le_mul_left (100 * Q) hcon
  have h2 := Nat.mul_lt_mul_of_pos_right hmain hCpos
  have hQ2 : 2 ^ (b + 2) = 2 * Q := by rw [hQ, pow_succ]; ring
  rw [hQ2] at h2
  nlinarith

end NeighborhoodCover

open NeighborhoodCover

variable {V : Type*} [Fintype V]

/-- The graph form of `NeighborhoodCover.rise_after_middle_of_sparse`. -/
theorem totalDomPoly_rise_of_sparse [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) (hb : 2 ≤ b)
    (hdeg : ∀ v, b ≤ G.degree v ∧ G.degree v ≤ b + 1)
    (hint : ∀ u v, u ≠ v → (openNeighborhood G u ∩ openNeighborhood G v).card ≤ 2)
    (heps : 10 * Fintype.card V ≤ 2 ^ (b - 2))
    (hdelta : 10 * ((b + 1) * (2 * (b + 1) + 1)) ≤ Fintype.card V)
    (hmain : 100 * 2 ^ (b + 2) < 81 * (Fintype.card V * b)) :
    (totalDomPoly G).coeff ((Fintype.card V + 1) / 2) <
      (totalDomPoly G).coeff ((Fintype.card V + 1) / 2 + 1) := by
  have he : (totalDomPoly G).coeff = NeighborhoodCover.count (openNeighborhood G) :=
    funext (fun k => (coeff_totalDomPoly G k).trans (totalDomCoeff_eq_coverCount G k))
  rw [he]
  apply rise_after_middle_of_sparse _ b hb _ hint heps hdelta hmain
  intro v
  simpa only [openNeighborhood, SimpleGraph.card_neighborFinset_eq_degree] using hdeg v

private theorem pow_six_lt_two_pow (b : ℕ) (hb : 30 ≤ b) : b ^ 6 < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h1 : (9 * (b + 1)) ^ 6 ≤ (10 * b) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h2 : 9 ^ 6 * (b + 1) ^ 6 ≤ 9 ^ 6 * (2 * b ^ 6) := by
      rw [mul_pow, mul_pow] at h1
      calc
        _ ≤ 10 ^ 6 * b ^ 6 := h1
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
    have h3 := Nat.le_of_mul_le_mul_left h2 (by norm_num)
    rw [show 2 ^ (b + 1) = 2 * 2 ^ b by rw [pow_succ, Nat.mul_comm]]
    exact h3.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

private theorem delta_poly_le (b : ℕ) (hb : 30 ≤ b) :
    10 * ((b + 1) * (2 * (b + 1) + 1)) * (b + 4) ≤ 8 * 2 ^ b := by
  have h6 := pow_six_lt_two_pow b hb
  have hb3 : 120 ≤ b ^ 3 := by
    calc
      120 ≤ 30 ^ 3 := by norm_num
      _ ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
  have h1 : 10 * ((b + 1) * (2 * (b + 1) + 1)) * (b + 4) ≤ 10 * ((2 * b) * (3 * b)) * (2 * b) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) (by omega)
  have h2 : 10 * ((2 * b) * (3 * b)) * (2 * b) = 120 * b ^ 3 := by ring
  have h3 : 120 * b ^ 3 ≤ b ^ 3 * b ^ 3 := Nat.mul_le_mul_right _ hb3
  have h4 : b ^ 3 * b ^ 3 = b ^ 6 := by ring
  omega

private theorem graph_poly_le (b : ℕ) (hb : 42 ≤ b) :
    (20 * b ^ 4 + 2) * (b + 4) ≤ 8 * 2 ^ b := by
  have h6 := pow_six_lt_two_pow b (by omega)
  have hb4 : 2 ≤ b ^ 4 := by
    calc
      2 ≤ 42 ^ 4 := by norm_num
      _ ≤ b ^ 4 := Nat.pow_le_pow_left hb 4
  have h1 : (20 * b ^ 4 + 2) * (b + 4) ≤ (21 * b ^ 4) * (2 * b) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (21 * b ^ 4) * (2 * b) = 42 * b ^ 5 := by ring
  have h3 : 42 * b ^ 5 ≤ b * b ^ 5 := Nat.mul_le_mul_right _ (by omega)
  have h4 : b * b ^ 5 = b ^ 6 := by ring
  omega

namespace CentralModeShifts

private theorem shift_bounds (b : ℕ) (hb : 1 ≤ b) :
    2 * shift b (b - 1) ≤ 10 * b ^ 4 ∧
      (b - 1) * spacing b + shift b (b - 1) ≤ 10 * b ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hc : c + 1 - 1 = c := by omega
  simp only [hc, spacing, shift]
  constructor
  · nlinarith [Nat.zero_le c, Nat.zero_le (c ^ 2), Nat.zero_le (c ^ 3), Nat.zero_le (c ^ 4)]
  · nlinarith [Nat.zero_le c, Nat.zero_le (c ^ 2), Nat.zero_le (c ^ 3), Nat.zero_le (c ^ 4)]

end CentralModeShifts

/-- The real-analytic estimates behind the choice of degree. -/
private theorem large_order_facts {n : ℕ} (hn : 2 ^ 640 ≤ n) :
    637 ≤ ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ ∧
    40 * n ≤ 2 ^ ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ ∧
    100 * 2 ^ (⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ + 2) <
      81 * (n * ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊) ∧
    8 * 2 ^ ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ ≤
      n * (⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ + 4) ∧
    Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3 <
      (⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ : ℝ) + 1 := by
  set L := Real.logb 2 (n : ℝ) with hLdef
  set l := Real.logb 2 L with hldef
  set b := ⌊L + l - 3⌋₊ with hbdef
  have hnpos' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos'
  have hL : 640 ≤ L := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hnpos).mpr
    have h : (2 : ℝ) ^ ((640 : ℕ) : ℝ) ≤ n := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn
    simpa only [Nat.cast_ofNat] using h
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) (by linarith)
  have hpow : (2 : ℝ) ^ (L + l) = n * L := by
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hnpos,
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  have hfloor : (b : ℝ) ≤ L + l - 3 := Nat.floor_le (by linarith)
  have hceil : L + l - 3 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have h8 : 8 * (2 : ℝ) ^ b ≤ n * L := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show ((b + 3 : ℕ) : ℝ) ≤ L + l by push_cast; linarith)
    rw [Real.rpow_natCast, hpow, pow_add] at h
    linarith
  have h16 : n * L < 16 * (2 : ℝ) ^ b := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show L + l < ((b + 4 : ℕ) : ℝ) by push_cast; linarith)
    rw [Real.rpow_natCast, hpow, pow_add] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, hceil⟩
  · have : (636 : ℝ) < b := by linarith
    exact_mod_cast this
  · have h : (40 : ℝ) * n ≤ (2 : ℝ) ^ b := by
      linarith only [h16, mul_le_mul_of_nonneg_left hL hnpos.le]
    exact_mod_cast h
  · have hb : (L - 4 : ℝ) < b := by linarith
    have h : (100 : ℝ) * 2 ^ (b + 2) < 81 * (n * b) := by
      rw [pow_add]
      nlinarith only [h8, mul_pos hnpos (show (0 : ℝ) < 81 * b - 50 * L by linarith)]
    exact_mod_cast h
  · have h : (8 : ℝ) * 2 ^ b ≤ n * (b + 4) :=
      h8.trans (mul_le_mul_of_nonneg_left (by linarith) hnpos.le)
    exact_mod_cast h

open CentralModeShifts in
/-- **Theorem C, lower bound.** For every sufficiently large order `n`, there is a graph
of order `n` with minimum degree `⌊log₂ n + log₂ log₂ n - 3⌋` whose total domination
coefficients rise strictly from rank `⌈n / 2⌉` to rank `⌈n / 2⌉ + 1`. -/
theorem exists_coeff_increase_after_middle :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
        (_ : DecidableRel G.Adj),
        Fintype.card W = n ∧
        (∀ v, ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ ≤ G.degree v ∧
          G.degree v ≤ ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ + 1) ∧
        (∃ v, G.degree v = ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊) ∧
        (totalDomPoly G).coeff ((n + 1) / 2) < (totalDomPoly G).coeff ((n + 1) / 2 + 1) := by
  refine ⟨2 ^ 640, fun n hn => ?_⟩
  obtain ⟨hb637, heps4, hmain, hgrow, -⟩ := large_order_facts hn
  set b := ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ with hbdef
  have hb2 : 2 ≤ b := by omega
  have heps : 10 * n ≤ 2 ^ (b - 2) := by
    obtain ⟨c, hc⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    rw [hc, pow_add] at heps4
    rw [hc, Nat.add_sub_cancel]
    omega
  have hdelta : 10 * ((b + 1) * (2 * (b + 1) + 1)) ≤ n := by
    have h := (delta_poly_le b (by omega)).trans hgrow
    exact Nat.le_of_mul_le_mul_right h (by omega)
  have hgraph : 20 * b ^ 4 + 2 ≤ n := by
    have h := (graph_poly_le b (by omega)).trans hgrow
    exact Nat.le_of_mul_le_mul_right h (by omega)
  obtain ⟨hs1, hs2⟩ := shift_bounds b (by omega)
  set m := n / 2 with hm
  have hm1 : 2 * shift b (b - 1) < m := by omega
  have hm2 : (b - 1) * spacing b + shift b (b - 1) < m := by omega
  haveI : NeZero m := ⟨by omega⟩
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- Even order: two copies of `ZMod m`.
    have hcard : Fintype.card (ZMod m ⊕ ZMod m) = n := by
      rw [Fintype.card_sum, ZMod.card]
      omega
    have hdeg (v : ZMod m ⊕ ZMod m) :
        b ≤ (cyclicGraph b m).degree v ∧ (cyclicGraph b m).degree v ≤ b + 1 := by
      rw [degree_cyclicGraph hm1]
      omega
    refine ⟨ZMod m ⊕ ZMod m, inferInstance, inferInstance, cyclicGraph b m, inferInstance,
      hcard, hdeg, ⟨Sum.inl 0, degree_cyclicGraph hm1 _⟩, ?_⟩
    have h := totalDomPoly_rise_of_sparse (cyclicGraph b m) b hb2 hdeg
      (fun u v huv => (card_commonNeighbors_cyclicGraph hm1 huv).trans (by decide))
      (hcard ▸ heps) (hcard ▸ hdelta) (hcard ▸ hmain)
    rwa [hcard] at h
  · -- Odd order: add one right vertex.
    have hcard : Fintype.card (Option (ZMod m ⊕ ZMod m)) = n := by
      rw [Fintype.card_option, Fintype.card_sum, ZMod.card]
      omega
    have hdeg (v : Option (ZMod m ⊕ ZMod m)) :
        b ≤ (oddGraph b m).degree v ∧ (oddGraph b m).degree v ≤ b + 1 :=
      degree_oddGraph hm1 hm2 v
    refine ⟨Option (ZMod m ⊕ ZMod m), inferInstance, inferInstance, oddGraph b m,
      inferInstance, hcard, hdeg, ⟨none, degree_none_oddGraph hm2⟩, ?_⟩
    have h := totalDomPoly_rise_of_sparse (oddGraph b m) b hb2 hdeg
      (fun u v huv => card_commonNeighbors_oddGraph hm1 hm2 huv)
      (hcard ▸ heps) (hcard ▸ hdelta) (hcard ▸ hmain)
    rwa [hcard] at h

/-- The degree used in the lower bound exceeds `log₂ n + log₂ log₂ n - 4`. -/
theorem lower_degree_gt {n : ℕ} (hn : 2 ^ 640 ≤ n) :
    Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 4 <
      (⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ : ℝ) := by
  have h := (large_order_facts hn).2.2.2.2
  linarith

/-- Every graph of order `n` with minimum degree at least `d` has a mode at `⌈n / 2⌉`. -/
def ForcesCentralMode (n d : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
    Fintype.card W = n → (∀ v, d ≤ G.degree v) →
      HasMode (totalDomPoly G).coeff ((n + 1) / 2)

/-- The upper half of Theorem C in threshold form. -/
theorem forcesCentralMode_of_log_bound {n d : ℕ} (hn : 4 ≤ n)
    (hd : Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤ d) :
    ForcesCentralMode n d := by
  intro W _ G _ hcard hdeg
  subst hcard
  exact central_mode_of_min_degree G hn
    (fun v => hd.trans (by exact_mod_cast hdeg v))

/-- **Theorem C, threshold form.** For all sufficiently large `n`, the least minimum degree
that forces a mode at `⌈n / 2⌉` lies strictly between `L + log₂ L - 3` and
`L + log₂ L + 2`, where `L = log₂ n`. In particular it is `L + log₂ L + O(1)`. -/
theorem central_mode_threshold :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ForcesCentralMode n
          ⌈Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 1⌉₊ ∧
        (⌈Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 1⌉₊ : ℝ) <
          Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 2 ∧
        ∀ d, ForcesCentralMode n d →
          Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3 < (d : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := exists_coeff_increase_after_middle
  refine ⟨max N₁ (2 ^ 640), fun n hn => ⟨?_, ?_, ?_⟩⟩
  · have h4 : 4 ≤ n := le_trans (by norm_num) ((le_max_right _ _).trans hn)
    exact forcesCentralMode_of_log_bound h4 (Nat.le_ceil _)
  · have hn' : 2 ^ 640 ≤ n := (le_max_right _ _).trans hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by positivity) hn'
    have hL : 1 ≤ Real.logb 2 (n : ℝ) := by
      apply (Real.le_logb_iff_rpow_le (by norm_num) hnpos).mpr
      have h : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) hn'
      simpa using h
    have hl : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := Real.logb_nonneg (by norm_num) hL
    have h := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (n : ℝ) +
      Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 by linarith)
    linarith
  · intro d hd
    have hn' : 2 ^ 640 ≤ n := (le_max_right _ _).trans hn
    obtain ⟨W, _, _, G, _, hcard, hdeg, _, hrise⟩ := hN₁ n ((le_max_left _ _).trans hn)
    have hceil := (large_order_facts hn').2.2.2.2
    by_contra hcon
    push_neg at hcon
    have hdb : d ≤ ⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ := by
      have : (d : ℝ) < (⌊Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3⌋₊ : ℝ) + 1 :=
        lt_of_le_of_lt hcon hceil
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hmode := hd W G hcard (fun v => hdb.trans (hdeg v).1)
    have hanti := hmode.2 (show (n + 1) / 2 ∈ Set.Ici ((n + 1) / 2) from Set.mem_Ici.mpr (le_refl _))
      (show (n + 1) / 2 + 1 ∈ Set.Ici ((n + 1) / 2) from Set.mem_Ici.mpr (Nat.le_succ _)) (Nat.le_succ _)
    exact absurd hrise (not_lt.mpr hanti)

/-- The actual least degree is within a bounded additive error of the logarithmic term. -/
theorem least_degree_for_central_mode :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ∃ d : ℕ, IsLeast {d | ForcesCentralMode n d} d ∧
        Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) - 3 < (d : ℝ) ∧
        (d : ℝ) < Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 2 := by
  obtain ⟨N₀, hN₀⟩ := central_mode_threshold
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hupper, hceil, hlower⟩ := hN₀ n hn
  classical
  have hex : ∃ d, ForcesCentralMode n d := ⟨_, hupper⟩
  have hleast : IsLeast {d | ForcesCentralMode n d} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hd => Nat.find_min' hex hd⟩
  refine ⟨Nat.find hex, hleast, hlower _ (Nat.find_spec hex), ?_⟩
  exact lt_of_le_of_lt (by exact_mod_cast Nat.find_min' hex hupper) hceil

end TotalDomination

#print axioms TotalDomination.NeighborhoodCover.choose_avoid_sharp
#print axioms TotalDomination.NeighborhoodCover.rise_after_middle_of_sparse
#print axioms TotalDomination.totalDomPoly_rise_of_sparse
#print axioms TotalDomination.exists_coeff_increase_after_middle
#print axioms TotalDomination.lower_degree_gt
#print axioms TotalDomination.forcesCentralMode_of_log_bound
#print axioms TotalDomination.central_mode_threshold
#print axioms TotalDomination.least_degree_for_central_mode
