import Prism
import Domination.BoundedDegree.ElementaryComponentCertificate
import Domination.BoundedDegree.ProtectedPaddingPhaseGeometry
import Domination.BoundedDegree.LowerPeakPolynomial
import Domination.BoundedDegree.LowerPeakWindows
import Domination.BoundedDegree.PerturbedPhaseGrid
import Domination.BoundedDegree.PhasePaddingMoments

/-!
Logan R. Chalmers's Lean library for ordinary domination supplies the component
certificate, the protected joins, and the polynomial moment and window lemmas.
The library is available under CC BY 4.0 at https://doi.org/10.5281/zenodo.23092986.

Join copies of one component, then take the prism. The prism identity gives an
even power of the component polynomial. Its two main terms give a binomial
sum with equally spaced means. The variance bound controls mass outside each
peak window, and the tie bound controls the terms omitted from the binomial sum.
-/

open scoped BigOperators Topology
open Polynomial Filter
open Domination Domination.BoundedDegree Domination.Polymer Domination.RealAmplification

namespace TotalDomination.ManyPeaks

private theorem coeffMean_nonneg (P : Polynomial ℝ) (hP : CoeffNonneg P) :
    0 ≤ finiteCoefficientMean P.support P.coeff := by
  unfold finiteCoefficientMean
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (Nat.cast_nonneg i))
    (Finset.sum_nonneg fun i _ => hP i)

private theorem coeffMean_pow (P : Polynomial ℝ) (hP : P ≠ 0) (hn : CoeffNonneg P) (n : ℕ) :
    finiteCoefficientMean (P ^ n).support (P ^ n).coeff =
      (n : ℝ) * finiteCoefficientMean P.support P.coeff := by
  simpa using
    (coefficient_mean_prod (Finset.univ : Finset (Fin n)) (fun _ => P)
      (fun _ _ => hP) (fun _ _ => hn))

set_option maxHeartbeats 800000 in
/-- The peak windows start at phase 1. Its center is far enough from index 0
that all peak and middle windows have the same cardinality. -/
private theorem window_chain
    (r m : ℕ) (hrm : r + 1 ≤ m) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (f : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (N : ℕ) (μ δ W V ε ρ : ℝ)
    (hμ : 0 ≤ μ) (hδ : 60 ≤ δ) (hW : 0 < W) (hρ : 0 ≤ ρ)
    (hN : μ + (m + 1 : ℝ) * δ + δ / 5 ≤ N)
    (hf : ∀ j i, 0 ≤ f j i) (he : ∀ i, 0 ≤ e i)
    (hdecomp : ∀ i, a i = (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * f j i) + e i)
    (hmass : ∀ j ≤ m, (∑ i ∈ Finset.range (N + 1), f j i) = W)
    (hmoment : ∀ j ≤ m,
      (∑ i ∈ Finset.range (N + 1), f j i * ((i : ℝ) - (μ + (j : ℝ) * δ)) ^ 2) ≤ W * V)
    (hdefect : (∑ i ∈ Finset.range (N + 1), e i) ≤ W * ε)
    (hgap : ρ * ((2 : ℝ) ^ m * (16 * V / δ ^ 2) + ε) < 1 - 36 * V / δ ^ 2) :
    ∃ p : Fin (r + 1) → ℕ, ∃ w : Fin r → ℕ, ∀ j : Fin r,
      p j.castSucc < w j ∧ w j < p j.succ ∧
      ρ * a (w j) < a (p j.castSucc) ∧ ρ * a (w j) < a (p j.succ) := by
  let S := Finset.range (N + 1)
  let K := Finset.range (m + 1)
  let f' := fun j i => (m.choose j : ℝ) * f j i
  let s := Nat.floor (δ / 5)
  let peak := fun j : Fin (r + 1) => μ + ((j.val + 1 : ℕ) : ℝ) * δ
  let middle := fun j : Fin r => μ + (((j.val + 1 : ℕ) : ℝ) + 1 / 2) * δ
  let P := fun j => natWindow (Nat.floor (peak j)) s
  let Q := fun j => natWindow (Nat.floor (middle j)) s
  have hδ₀ : 0 ≤ δ := by linarith
  have hpeak (j : Fin (r + 1)) : δ / 5 ≤ peak j := by
    simp only [peak, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val) hδ₀]
  have hmiddle (j : Fin r) : δ / 5 ≤ middle j := by
    simp only [middle, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val) hδ₀]
  have hPgeom (j) := floorWindow_geometry (peak j) δ hδ (hpeak j)
  have hQgeom (j) := floorWindow_geometry (middle j) δ hδ (hmiddle j)
  have hPsub (j) : P j ⊆ S := by
    have hj : ((j.val + 1 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast (show j.val + 1 ≤ m + 1 by omega)
    change phasePeakWindow μ δ (j.val + 1) ⊆ S
    apply phasePeakWindow_subset_range μ δ _ N hδ₀ hμ
    linarith [mul_le_mul_of_nonneg_right hj hδ₀]
  have hQsub (j) : Q j ⊆ S := by
    have hj : ((j.val + 2 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast (show j.val + 2 ≤ m + 1 by omega)
    have hj' : ((j.val + 1 : ℕ) : ℝ) + 1 / 2 ≤ m + 1 := by
      push_cast at hj ⊢
      linarith
    change phaseMiddleWindow μ δ (j.val + 1) ⊆ S
    apply phaseMiddleWindow_subset_range μ δ _ N hδ₀ hμ
    linarith [mul_le_mul_of_nonneg_right hj' hδ₀]
  have hf' (j i) : 0 ≤ f' j i := mul_nonneg (Nat.cast_nonneg _) (hf j i)
  have hPsum (j : Fin (r + 1)) : W - 36 * W * V / δ ^ 2 ≤ (P j).sum a := by
    let t := j.val + 1
    have ht : t ≤ m := by dsimp [t]; omega
    have hcenter : μ + (t : ℝ) * δ = peak j := rfl
    obtain ⟨hsc, _, hc₀, hc₁, _, hs⟩ := hPgeom j
    have hlower := peak_window_mass_lower S (f t) _ s (peak j) δ W V
      (hPsub j) (fun i _ => hf t i) hsc hc₀ hc₁ hδ hs (hmass t ht)
      (hcenter ▸ hmoment t ht)
    have hsingle := mixture_window_lower K (P j) f' e a t (Finset.mem_range.mpr (by omega))
      (fun i _ => hdecomp i) (fun u _ i _ => hf' u i) (fun i _ => he i)
    have hweight : (1 : ℝ) ≤ m.choose t := by exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos ht)
    refine hlower.trans ((Finset.sum_le_sum fun i _ => ?_).trans hsingle)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight (hf t i)
  have hQsum (j : Fin r) : (Q j).sum a ≤ (2 : ℝ)^m * (16 * W * V / δ^2) + W * ε := by
    obtain ⟨hsc, _, hc₀, hc₁, hs, _⟩ := hQgeom j
    have hphase (t : ℕ) (ht : t ∈ K) :
        (Q j).sum (f' t) ≤ (m.choose t : ℝ) * (16 * W * V / δ^2) := by
      have hsep : μ + (t : ℝ) * δ + (0 + 1 / 2) * δ ≤ middle j ∨
          middle j + (0 + 1 / 2) * δ ≤ μ + (t : ℝ) * δ := by
        by_cases ht' : t ≤ j.val + 1
        · have ht'' : (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast ht'
          left
          dsimp [middle]
          linarith [mul_le_mul_of_nonneg_right ht'' hδ₀]
        · have ht'' : ((j.val + 2 : ℕ) : ℝ) ≤ t := by
            exact_mod_cast (show j.val + 2 ≤ t by omega)
          right
          simp only [middle, Nat.cast_add, Nat.cast_one]
          push_cast at ht''
          linarith [mul_le_mul_of_nonneg_right ht'' hδ₀]
      have ht' : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hupper := middle_window_phase_mass_upper S (f t) _ s (middle j)
        (μ + (t : ℝ) * δ) δ W V 0 (hQsub j) (fun i _ => hf t i) hsc hc₀ hc₁ hδ hs
        le_rfl hsep (hmoment t ht')
      have hupper' : (Q j).sum (f t) ≤ 16 * W * V / δ^2 := by
        convert hupper using 1
        norm_num
        ring
      dsimp [f']
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hupper' (Nat.cast_nonneg _)
    have hupper := mixture_window_upper K (Q j) f' e a _ (W * ε)
      (fun i _ => hdecomp i) hphase
      (defect_window_le_total S (Q j) e (W * ε) (hQsub j) (fun i _ => he i) hdefect)
    have hchoose : (∑ t ∈ K, (m.choose t : ℝ)) = (2 : ℝ)^m := by
      exact_mod_cast Nat.sum_range_choose m
    simpa only [← Finset.sum_mul, hchoose] using hupper
  have horder (x y : ℝ) (hx : δ / 5 ≤ x) (hy : δ / 5 ≤ y) (hxy : x + δ / 2 ≤ y) :=
    natWindow_ordered (Nat.floor x) (Nat.floor y) s x y δ
      (Nat.floor_mono hx) (Nat.floor_mono hy)
      (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one x)
      (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one y)
      hδ (Nat.floor_le (by linarith)) hxy
  have hgap' : ρ * ((2 : ℝ)^m * (16 * W * V / δ^2) + W * ε) <
      W - 36 * W * V / δ^2 := by
    convert mul_lt_mul_of_pos_left hgap hW using 1 <;> ring
  have hcompare (i : Fin (r + 1)) (j : Fin r) : ρ * (Q j).sum a < (P i).sum a :=
    ((mul_le_mul_of_nonneg_left (hQsum j) hρ).trans_lt hgap').trans_le (hPsum i)
  obtain ⟨p, w, _, _, _, hchain⟩ :=
    lowerWindow_height_depth_chain a r P Q ρ 0 1 hρ zero_lt_one
      (fun _ => natWindow_nonempty _ _) (fun _ => natWindow_nonempty _ _)
      (fun j => (hPgeom j.castSucc).2.1.trans (hQgeom j).2.1.symm)
      (fun j => (hPgeom j.succ).2.1.trans (hQgeom j).2.1.symm)
      (fun j => horder _ _ (hpeak j.castSucc) (hmiddle j) (by dsimp [peak, middle]; linarith))
      (fun j => horder _ _ (hmiddle j) (hpeak j.succ) (by
        simp only [middle, peak, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith))
      (fun j => hcompare j.castSucc j) (fun j => hcompare j.succ j)
      (fun j => by simpa using Finset.sum_nonneg fun i (_ : i ∈ P j) => ha i)
  exact ⟨p, w, hchain⟩

/-- A large power has a binomial sum of two-phase terms and a nonnegative remainder.
In each binomial term, the mean and variance add over the factors. -/
private theorem two_phase_power_chain
    (r m : ℕ) (hrm : r + 1 ≤ m) (A B E : Polynomial ℝ) (W V η ρ : ℝ)
    (hA : CoeffNonneg A) (hB : CoeffNonneg B) (hE : CoeffNonneg E)
    (hW : 0 < W) (hAW : A.eval 1 = W) (hBW : B.eval 1 = W)
    (hAV : coefficientVariance A ≤ V) (hBV : coefficientVariance B ≤ V)
    (hη : E.eval 1 ≤ 2 * W * η) (hρ : 0 ≤ ρ)
    (δ : ℝ) (hδ : 60 ≤ δ)
    (hmean : finiteCoefficientMean B.support B.coeff -
      finiteCoefficientMean A.support A.coeff = δ)
    (hgap : ρ * ((2 : ℝ)^m * (16 * (m * V) / δ^2) +
      (2 : ℝ)^m * ((1 + η)^m - 1)) < 1 - 36 * (m * V) / δ^2) :
    ∃ p : Fin (r + 1) → ℕ, ∃ w : Fin r → ℕ, ∀ j : Fin r,
      p j.castSucc < w j ∧ w j < p j.succ ∧
      ρ * ((A + B + E)^m).coeff (w j) < ((A + B + E)^m).coeff (p j.castSucc) ∧
      ρ * ((A + B + E)^m).coeff (w j) < ((A + B + E)^m).coeff (p j.succ) := by
  let P := (A + B + E)^m
  let F := fun j : ℕ => B^j * A^(m-j)
  let μ := (m : ℝ) * finiteCoefficientMean A.support A.coeff
  have hμ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) (coeffMean_nonneg A hA)
  have hA₀ : A ≠ 0 := by
    intro h
    exact hW.ne' (by simpa [h] using hAW.symm)
  have hB₀ : B ≠ 0 := by
    intro h
    exact hW.ne' (by simpa [h] using hBW.symm)
  have hF (j) : CoeffNonneg (F j) :=
    coeffNonneg_mul (coeffNonneg_pow_real B hB j) (coeffNonneg_pow_real A hA (m-j))
  have hF₀ (j) : F j ≠ 0 := mul_ne_zero (pow_ne_zero _ hB₀) (pow_ne_zero _ hA₀)
  have hFW (j) (hj : j ≤ m) : mass (F j) = W^m := by
    simp only [F, mass, eval_mul, eval_pow, hBW, hAW, ← pow_add, Nat.add_sub_of_le hj]
  have hFμ (j) (hj : j ≤ m) :
      finiteCoefficientMean (F j).support (F j).coeff = μ + (j : ℝ) * δ := by
    dsimp only [F]
    rw [coefficient_mean_mul _ _ (pow_ne_zero _ hB₀) (pow_ne_zero _ hA₀)
      (coeffNonneg_pow_real B hB _) (coeffNonneg_pow_real A hA _),
      coeffMean_pow B hB₀ hB, coeffMean_pow A hA₀ hA, Nat.cast_sub hj, ← hmean]
    dsimp [μ]
    ring
  have hFV (j) (hj : j ≤ m) : coefficientVariance (F j) ≤ (m : ℝ) * V := by
    have h := coefficient_variance_mul_le _ _ _ _ (pow_ne_zero j hB₀) (pow_ne_zero (m-j) hA₀)
      (coeffNonneg_pow_real B hB _) (coeffNonneg_pow_real A hA _)
      (coefficient_variance_pow_le B V hB₀ hB hBV j)
      (coefficient_variance_pow_le A V hA₀ hA hAV (m-j))
    simpa only [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hj] using h
  obtain ⟨R, hR, hsplit⟩ := product_nonnegative_remainder (Finset.univ : Finset (Fin m))
    (fun _ => A + B + E) (fun _ => A + B) (fun _ => E)
    (fun _ _ => coeffNonneg_add hA hB) (fun _ _ => hE) (fun _ _ => rfl)
  have hsplit' : P = (A + B)^m + R := by simpa [P] using hsplit
  have hRmass : mass R ≤ W^m * ((2 : ℝ)^m * ((1 + η)^m - 1)) := by
    have hmass_eq : mass P = mass ((A + B)^m) + mass R := by rw [hsplit', mass_add]
    have hmassP : mass P = (2 * W + E.eval 1)^m := by
      simp only [P, mass, eval_pow, eval_add, hAW, hBW, two_mul]
    have hmassPure : mass ((A + B)^m) = (2 * W)^m := by
      simp only [mass, eval_pow, eval_add, hAW, hBW, two_mul]
    rw [hmassP, hmassPure] at hmass_eq
    have h := (scalar_binary_residual_bound m (fun _ => W) (fun _ => η) (fun _ => E.eval 1)
      (fun _ => hW) (fun _ => mass_nonneg hE) (fun _ => hη)).2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [← mul_pow, hmass_eq, add_sub_cancel_left] at h
    simpa only [mul_comm (W^m)] using h
  have hdecomp (i) : P.coeff i =
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (F j).coeff i) + R.coeff i := by
    rw [hsplit', add_comm A B, add_pow, coeff_add, finset_sum_coeff]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← Polynomial.C_eq_natCast, mul_comm, coeff_C_mul]
  obtain ⟨n, hn⟩ := exists_nat_ge (μ + (m + 1 : ℝ) * δ + δ / 5)
  let d := (Finset.range (m + 1)).sup fun j => (F j).natDegree
  let N := max n (max d R.natDegree)
  have hN : μ + (m + 1 : ℝ) * δ + δ / 5 ≤ N :=
    hn.trans (by exact_mod_cast (le_max_left n (max d R.natDegree)))
  have hNd (j) (hj : j ≤ m) : (F j).natDegree ≤ N :=
    (Finset.le_sup (f := fun j => (F j).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      ((le_max_left d R.natDegree).trans (le_max_right n _))
  have hNR : R.natDegree ≤ N := (le_max_right d R.natDegree).trans (le_max_right n _)
  apply window_chain r m hrm P.coeff
    (coeffNonneg_pow_real _ (coeffNonneg_add (coeffNonneg_add hA hB) hE) m)
    (fun j => (F j).coeff) R.coeff N μ δ (W^m) (m * V) _ ρ hμ hδ (pow_pos hW m) hρ
    hN hF hR hdecomp
  · intro j hj
    rw [← mass_eq_coeff_sum _ _ (hNd j hj), hFW j hj]
  · intro j hj
    rw [← hFμ j hj, ← hFW j hj]
    exact lowerWindow_polynomial_moment _ _ _ (hF₀ j) (hF j) (hNd j hj) (hFV j hj)
  · rwa [← mass_eq_coeff_sum _ _ hNR]
  · exact hgap

/-- With a fixed number of factors, the variance divided by the squared gap
and the relative mass of the remainder both tend to zero as the tuning grows. -/
private theorem exists_tuning (m : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ T : ℕ, Even T ∧ 2^112 ≤ T/2 ∧ 60 ≤ T ∧ ∀ δ : ℝ, (T : ℝ) ≤ δ →
      ρ * ((2 : ℝ)^m * (16 * (m * (binaryStrictVarianceConstant * (2 * T))) / δ^2) +
        (2 : ℝ)^m * ((1 + ((1/2 : ℝ)^22)^T)^m - 1)) <
        1 - 36 * (m * (binaryStrictVarianceConstant * (2 * T))) / δ^2 := by
  let c := (m : ℝ) * (2 * binaryStrictVarianceConstant)
  let u := fun t : ℕ => c / (t : ℝ)
  let η := fun t : ℕ => ((1/2 : ℝ)^22)^t
  have hu : Tendsto u atTop (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
    simpa [u, Function.comp_def, div_eq_mul_inv] using hi.const_mul c
  have hη : Tendsto η atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hres : Tendsto (fun t => (2 : ℝ)^m * ((1 + η t)^m - 1)) atTop (𝓝 0) := by
    simpa only [add_zero, one_pow, sub_self, mul_zero] using
      (((hη.const_add (1 : ℝ)).pow m).sub_const 1).const_mul ((2 : ℝ)^m)
  have hleft : Tendsto (fun t => ρ * ((2 : ℝ)^m * (16 * u t) +
      (2 : ℝ)^m * ((1 + η t)^m - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      ((((hu.const_mul (16 : ℝ)).const_mul ((2 : ℝ)^m)).add hres).const_mul ρ)
  have hright : Tendsto (fun t => 1 - 36 * u t) atTop (𝓝 1) := by
    simpa using (hu.const_mul (36 : ℝ)).const_sub 1
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hleft.eventually_lt hright zero_lt_one)
  let t := max n (2^112)
  let T := t + t
  have hlarge : 2^112 ≤ T / 2 := by
    have ht : 2^112 ≤ t := le_max_right _ _
    dsimp [T]
    omega
  have h60 : 60 ≤ T := by omega
  refine ⟨T, ⟨t, rfl⟩, hlarge, h60, ?_⟩
  intro δ hδ
  have hTn : n ≤ T := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hc : 0 ≤ c := by unfold c binaryStrictVarianceConstant; positivity
  have hsmall : (m : ℝ) * (binaryStrictVarianceConstant * (2 * T)) / δ^2 ≤ u T := by
    have hsq : (T : ℝ)^2 ≤ δ^2 := pow_le_pow_left₀ hT₀.le hδ 2
    calc
      _ = (c * T) / δ^2 := by dsimp [c]; ring
      _ ≤ (c * T) / (T : ℝ)^2 :=
        div_le_div_of_nonneg_left (mul_nonneg hc hT₀.le) (sq_pos_of_pos hT₀) hsq
      _ = u T := by
        dsimp [u]
        field_simp [hT₀.ne']
        ring
  have hscale := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ 16 by norm_num)
  have hscale' :
      16 * (m * (binaryStrictVarianceConstant * (2 * T))) / δ^2 ≤ 16 * u T := by
    simpa only [mul_div_assoc] using hscale
  exact
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hscale' (by positivity)) _) hρ).trans_lt
      ((hn T hTn).trans_le (by
        simpa only [mul_div_assoc] using
          sub_le_sub_left (mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ 36 by norm_num)) 1))

private theorem dominationPolynomial_eq_domPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    Domination.dominationPolynomial G = Prism.domPoly G := by
  classical
  rw [Prism.domPoly_eq_sum, Domination.dominationPolynomial]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u
  · have hD : Domination.Dominates G S := h
    rw [if_pos hD, if_pos h]
  · have hD : ¬ Domination.Dominates G S := h
    rw [if_neg hD, if_neg h]

private theorem totalDomPoly_prism_eq_dominationPolynomial_sq {V : Type*}
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} (hH : H.Colorable 2) :
    totalDomPoly ((⊤ : SimpleGraph (Fin 2)) □ H) = Domination.dominationPolynomial H ^ 2 := by
  rw [Prism.totalDomPoly_prism hH, dominationPolynomial_eq_domPoly]

set_option maxHeartbeats 1000000 in
/-- The prism of a protected chain has a total domination polynomial
with arbitrarily many peaks separated by valleys of the specified depth. -/
theorem exists_many_deep_valleys (k : ℕ) (hk : 2 ≤ k) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.Colorable 2 ∧ (∀ v, G.degree v ≤ 10887) ∧
      ∃ (p : Fin k → ℕ) (w : Fin (k - 1) → ℕ),
        (∀ i : Fin (k - 1), p ⟨i, by omega⟩ < w i ∧ w i < p ⟨i + 1, by omega⟩) ∧
        (∀ i : Fin (k - 1),
          ρ * ((totalDomPoly G).coeff (w i) : ℝ) < ((totalDomPoly G).coeff (p ⟨i, by omega⟩) : ℝ) ∧
          ρ * ((totalDomPoly G).coeff (w i) : ℝ) <
            ((totalDomPoly G).coeff (p ⟨i + 1, by omega⟩) : ℝ)) := by
  classical
  cases k with
  | zero => omega
  | succ r =>
    let m := r * 2
    have hr : 0 < r := by omega
    have hrm : r + 1 ≤ m := by dsimp [m]; omega
    let firstCopy : Fin r := ⟨0, hr⟩
    letI : Nonempty (Fin r) := ⟨firstCopy⟩
    have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
    obtain ⟨T, hT, hlarge, h60, htune⟩ := exists_tuning m ρ hρ₀
    obtain ⟨R, kind, cert⟩ := exists_elementary_component_certificate T hT hlarge
    let baseVertex : ElementaryComponentIndex T := (⟨0, by omega⟩, false)
    letI : Nonempty (ElementaryComponentIndex T) := ⟨baseVertex⟩
    let familyR : Fin r → ElementaryComponentIndex T → ElementaryComponentIndex T → Prop :=
      fun _ => R
    let familyKind : Fin r → HostRoots (ElementaryComponentIndex T × Bool) 1088 → Bool :=
      fun _ => kind
    let roots : Fin r → HostRoots (ElementaryComponentIndex T × Bool) 1088 :=
      fun _ => ((baseVertex, false), 0)
    letI : ∀ j, DecidableRel (familyR j) := fun j => Classical.decRel (familyR j)
    let H := binaryPaddedFamilyGraph familyR familyKind roots 0 0
    obtain ⟨hconn, hcolor, _, hdegree, _⟩ := binaryPaddedFamilyGraph_geometry familyR
      (fun _ => cert.row) (fun _ => cert.col) familyKind roots 0 0 (fun _ => cert.connected)
    let A := binaryPaddedComponentPhase familyR familyKind firstCopy false
    let B := binaryPaddedComponentPhase familyR familyKind firstCopy true
    let E := binaryPaddedComponentTie familyR familyKind firstCopy
    let W := binaryPaddedComponentMass familyR familyKind firstCopy
    let δ := finiteCoefficientMean B.support B.coeff - finiteCoefficientMean A.support A.coeff
    have hδ : (T : ℝ) ≤ δ := by
      simpa only [δ, A, B, binaryPaddedComponentPhase, familyR, familyKind,
        finiteCoefficientMean_nat_polynomial] using cert.gap_lower
    have hδ60 : 60 ≤ δ := (by exact_mod_cast h60 : (60 : ℝ) ≤ T).trans hδ
    have hW := binaryPaddedComponentMass_pos familyR familyKind firstCopy
    have hBW := binaryPaddedComponentPhase_mass familyR (fun _ => cert.symmetric)
      familyKind firstCopy true
    have hE := binaryPaddedComponentTie_bound familyR (fun _ => cert.row)
      (fun _ => cert.col) (fun _ => cert.expansion) familyKind firstCopy
    have hE' : E.eval 1 ≤ 2 * W * (((1/2 : ℝ)^22)^T) := by
      have hcard : Fintype.card (ElementaryComponentIndex T × Bool) = T * 2 := by
        rw [Fintype.card_prod, elementaryComponent_index_card T hT, Fintype.card_bool]
      rw [← pow_mul]
      have hexp : 11 * (T * 2) = 22 * T := by omega
      simpa only [binaryPaddedTieAllowance, hcard, hexp] using hE
    obtain ⟨p, w, hchain⟩ := two_phase_power_chain r m hrm A B E W
      (binaryStrictVarianceConstant * (2 * T)) (((1/2 : ℝ)^22)^T) ρ
      (binaryPaddedComponentPhase_nonneg familyR familyKind firstCopy false)
      (binaryPaddedComponentPhase_nonneg familyR familyKind firstCopy true)
      (binaryPaddedComponentTie_nonneg familyR familyKind firstCopy)
      hW rfl hBW (cert.variance false) (cert.variance true) hE' hρ₀ δ hδ60 rfl (htune δ hδ)
    have hHpoly : binaryPaddedGraphPolynomial familyR familyKind roots 0 0 = (A + B + E)^r := by
      rw [binaryPaddedGraphPolynomial_product]
      simp only [protectedPhasePadding, pow_zero, mul_one]
      calc
        _ = ∏ _ : Fin r, (A + B + E) := by
          apply Finset.prod_congr rfl
          intro j _
          exact binaryPaddedComponent_decomposition familyR familyKind j
        _ = _ := by simp
    let G := (⊤ : SimpleGraph (Fin 2)) □ H
    have hGpoly : blockMarkedRealPolynomial (totalDomPoly G) = (A + B + E)^m := by
      dsimp only [G]
      rw [totalDomPoly_prism_eq_dominationPolynomial_sq hcolor, blockMarkedRealPolynomial,
        Polynomial.map_pow]
      change (binaryPaddedGraphPolynomial familyR familyKind roots 0 0)^2 = _
      rw [hHpoly, ← pow_mul]
    have hcoeff (i : ℕ) : ((totalDomPoly G).coeff i : ℝ) = ((A + B + E)^m).coeff i := by
      simpa only [blockMarkedRealPolynomial, Polynomial.coeff_map, Nat.coe_castRingHom] using
        congrArg (fun P : Polynomial ℝ => P.coeff i) hGpoly
    obtain ⟨hGconn, hGcolor⟩ := Prism.connected_colorable_prism hconn hcolor
    refine ⟨_, inferInstance, inferInstance, G, inferInstance, hGconn, hGcolor, ?_, p, w, ?_, ?_⟩
    · intro v
      -- The existential uses the degree from its adjacency decision procedure.
      -- The prism lemma uses the degree from the product neighbor set.
      have hchange : @SimpleGraph.degree _ G v (G.neighborSetFintype v) =
          @SimpleGraph.degree _ ((⊤ : SimpleGraph (Fin 2)) □ H) v
            (SimpleGraph.boxProdFintypeNeighborSet v) :=
        congrArg (fun inst => @SimpleGraph.degree _ G v inst) (Subsingleton.elim _ _)
      exact hchange.trans_le ((Prism.degree_prism (H := H) v).trans_le
        (Nat.succ_le_succ (hdegree v.2)))
    · intro i
      exact ⟨(hchain i).1, (hchain i).2.1⟩
    · intro i
      simpa only [hcoeff] using (hchain i).2.2

/-- A strict valley between two larger coefficients rules out any unimodal cut. -/
theorem not_unimodal_of_deep_valley {V : Type*} [Fintype V] (G : SimpleGraph V)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hji : ρ * ((totalDomPoly G).coeff j : ℝ) < ((totalDomPoly G).coeff i : ℝ))
    (hjk' : ρ * ((totalDomPoly G).coeff j : ℝ) < ((totalDomPoly G).coeff k : ℝ)) :
    ¬ ∃ m : ℕ, MonotoneOn (totalDomPoly G).coeff (Set.Iic m) ∧
      AntitoneOn (totalDomPoly G).coeff (Set.Ici m) := by
  have hmul : ((totalDomPoly G).coeff j : ℝ) ≤ ρ * ((totalDomPoly G).coeff j : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)
  have hleft : (totalDomPoly G).coeff j < (totalDomPoly G).coeff i := by
    exact_mod_cast hmul.trans_lt hji
  have hright : (totalDomPoly G).coeff j < (totalDomPoly G).coeff k := by
    exact_mod_cast hmul.trans_lt hjk'
  rintro ⟨m, hmono, hanti⟩
  rcases le_total j m with hjm | hmj
  · exact (not_le_of_gt hleft) (hmono (hij.le.trans hjm) hjm hij.le)
  · exact (not_le_of_gt hright) (hanti hmj (hmj.trans hjk.le) hjk.le)

/-- A finite connected bipartite graph of degree at most 10887 has a
nonunimodal total domination polynomial. -/
theorem exists_bounded_degree_nonunimodal :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.Colorable 2 ∧ (∀ v, G.degree v ≤ 10887) ∧
      ¬ ∃ m : ℕ, MonotoneOn (totalDomPoly G).coeff (Set.Iic m) ∧
        AntitoneOn (totalDomPoly G).coeff (Set.Ici m) := by
  obtain ⟨V, fV, dV, G, dG, hc, hb, hd, p, w, hord, hdepth⟩ :=
    exists_many_deep_valleys 2 (by decide) 1 le_rfl
  exact ⟨V, fV, dV, G, dG, hc, hb, hd,
    not_unimodal_of_deep_valley G le_rfl (hord 0).1 (hord 0).2 (hdepth 0).1 (hdepth 0).2⟩

end TotalDomination.ManyPeaks

#print axioms TotalDomination.ManyPeaks.exists_many_deep_valleys
#print axioms TotalDomination.ManyPeaks.not_unimodal_of_deep_valley
#print axioms TotalDomination.ManyPeaks.exists_bounded_degree_nonunimodal
