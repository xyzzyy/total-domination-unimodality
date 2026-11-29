import AJ.Main

namespace AlikhaniJafariDisproof

open Params

/-- The middle index in the manuscript. -/
def manuscriptMiddle : Nat := 2050725001

private theorem ratio_power_bound {U V num den r s n c₁ c₂ : Nat}
    (hnum : 0 < num) (hr : 0 < r)
    (hUV : U * den ≤ V * num) (hrs : num * s ≤ den * r)
    (hc : c₁ * r ^ n ≤ c₂ * s ^ n) :
    c₁ * U ^ n ≤ c₂ * V ^ n := by
  have h_cross : U * s ≤ V * r := by
    refine le_of_mul_le_mul_right ?_ hnum
    calc
      U * s * num = (U * num) * s := by ac_rfl
      _ = U * (num * s) := by ac_rfl
      _ ≤ U * (den * r) := Nat.mul_le_mul_left _ hrs
      _ = U * den * r := by ac_rfl
      _ ≤ V * num * r := Nat.mul_le_mul_right _ hUV
      _ = V * r * num := by ac_rfl
  refine le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := n) hr)
  calc
    (c₁ * U ^ n) * r ^ n = (c₁ * r ^ n) * U ^ n := by ac_rfl
    _ ≤ (c₂ * s ^ n) * U ^ n := Nat.mul_le_mul_right _ hc
    _ = c₂ * (U * s) ^ n := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ c₂ * (V * r) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_cross n)
    _ = (c₂ * V ^ n) * r ^ n := by rw [Nat.mul_pow, Nat.mul_assoc]

private theorem pow_shift {a n u j l : Nat} (hu : j = n * u + l) :
    a ^ j = (a ^ u) ^ n * a ^ l := by
  rw [hu, Nat.pow_add, Nat.mul_comm n u, Nat.pow_mul]

private theorem pow_decrease {a b v n l : Nat} (hb : b + l = n * v + 1) :
    a ^ b * a ^ l = a * (a ^ v) ^ n := by
  rw [← Nat.pow_add, hb, Nat.pow_succ, Nat.mul_comm n v, Nat.pow_mul, Nat.mul_comm]

/-- The weighted version allows a small shift from the block-multiple rank. -/
private theorem shifted_bound_with_factor {K A B D tl al sN tN U V n l X : Nat}
    (htl : 0 < tl) (hal : 0 < al)
    (hX : X * (al ^ sN * tl ^ tN) ≤ A * U ^ n)
    (hV : B * (al ^ sN * tl ^ tN) * tl ^ l = D * al ^ l * V ^ n)
    (hdec : (K * A * tl ^ l) * U ^ n ≤ (D * al ^ l) * V ^ n) :
    K * X ≤ B := by
  have hpos : 0 < (al ^ sN * tl ^ tN) * tl ^ l :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hal) (Nat.pow_pos htl)) (Nat.pow_pos htl)
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    K * X * ((al ^ sN * tl ^ tN) * tl ^ l) =
        (K * tl ^ l) * (X * (al ^ sN * tl ^ tN)) := by ac_rfl
    _ ≤ (K * tl ^ l) * (A * U ^ n) := Nat.mul_le_mul_left _ hX
    _ = (K * A * tl ^ l) * U ^ n := by ac_rfl
    _ ≤ (D * al ^ l) * V ^ n := hdec
    _ = B * ((al ^ sN * tl ^ tN) * tl ^ l) := by rw [← hV, Nat.mul_assoc]

private theorem familyOne_bound (K n g d u v t a A b N s l r z : Nat)
    (hN : N = 2 * (n * g) + 1) (hs : s = n * u + l)
    (hNs : N - s + l = n * v + 1) (hsN : s ≤ N)
    (hu : u = g + d) (hv : g = v + d)
    (hA : a + t = A) (hAA : A * A = b + 1) (hb : 4 * a * t = b) (hgb : g ≤ b)
    (ht : 0 < t) (ha : 0 < a) (hbpos : 0 < b) (hr : 0 < r)
    (hratio : (b * t ^ d) * z ≤ ((b - g) * a ^ d) * r)
    (hc : (K * A * t ^ l) * r ^ n ≤ (2 * t * a ^ l) * z ^ n) :
    K * choose N s ≤ 2 ^ N := by
  have hnum : 0 < b * t ^ d := Nat.mul_pos hbpos (Nat.pow_pos ht)
  have hUV : (b + 1) ^ g * ((b - g) * a ^ d) ≤ (4 ^ g * a ^ u * t ^ v) * (b * t ^ d) := by
    have hpal := pow_add_le 1 b g (by omega)
    rw [Nat.mul_one] at hpal
    have e1 : (b + 1) ^ g * ((b - g) * a ^ d) = ((b - g) * (b + 1) ^ g) * a ^ d := by
      simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    have h1 : a ^ u = a ^ g * a ^ d := by rw [hu, Nat.pow_add]
    have h2 : t ^ v * t ^ d = t ^ g := by rw [← Nat.pow_add, ← hv]
    have h3 : b ^ g = 4 ^ g * a ^ g * t ^ g := by rw [← hb, Nat.mul_pow, Nat.mul_pow]
    have e2 : (4 ^ g * a ^ u * t ^ v) * (b * t ^ d) = (b * b ^ g) * a ^ d := by
      rw [h1, h3]
      calc 4 ^ g * (a ^ g * a ^ d) * t ^ v * (b * t ^ d)
          = b * (4 ^ g * a ^ g * (t ^ v * t ^ d)) * a ^ d := by
            simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
        _ = _ := by rw [h2]
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ hpal
  apply shifted_bound_with_factor (A := A) (D := 2 * t) (l := l) ht ha
    (hdec := ratio_power_bound hnum hr hUV hratio hc)
  · have hterm := NumAux.choose_term_le N s a t hsN
    rw [hA] at hterm
    rw [← Nat.mul_assoc]
    have hpow : A ^ N = A * ((b + 1) ^ g) ^ n := by
      rw [hN, Nat.pow_succ, Nat.pow_mul, Nat.pow_two, hAA, NumAux.pw, Nat.mul_comm]
    rw [← hpow]
    exact hterm
  · have htwo : 2 ^ N = 2 * (4 ^ g) ^ n := by
      rw [hN, Nat.pow_succ, Nat.pow_mul, NumAux.pw 4, Nat.mul_comm]
    rw [htwo, pow_shift hs, Nat.mul_assoc (2 * (4 ^ g) ^ n), Nat.mul_assoc ((a ^ u) ^ n * a ^ l),
      pow_decrease hNs, Nat.mul_pow, Nat.mul_pow]
    ac_rfl

private theorem familyTwo_bound (K n c q' e f a2 b2 n1 r al be w z b C Q s N Y l u v : Nat)
    (hY : Y * (al ^ s * be ^ (C + 2 * Q - s)) ≤ w ^ C * (al * z) ^ Q)
    (hC : C = n * c + 1) (hQ : Q = n * q') (hs : s = n * a2 + l)
    (hs2 : C + 2 * Q - s + l = n * b2 + 1) (hN : N = n * n1 + 1)
    (hcf : c + f = 2 * e) (ha2 : a2 = e + q') (hb2 : b2 + f = e + q')
    (hn1 : n1 + f = 2 * e + r)
    (hb : 4 * al * be = b) (hww : w * w = b + 1) (heb : e ≤ b)
    (hal : 0 < al) (hbe : 0 < be) (hz : 0 < z) (hbpos : 0 < b) (hu : 0 < u)
    (hratio : (b * z ^ q' * (2 * be) ^ f) * v ≤
      ((b - e) * w ^ f * 2 ^ r * be ^ q') * u)
    (hc : (K * w * be ^ l) * u ^ n ≤ (2 * be * al ^ l) * v ^ n) :
    K * Y ≤ 2 ^ N := by
  have hnum : 0 < b * z ^ q' * (2 * be) ^ f :=
    Nat.mul_pos (Nat.mul_pos hbpos (Nat.pow_pos hz)) (Nat.pow_pos (by omega))
  have hUV : (w ^ c * (al * z) ^ q') * ((b - e) * w ^ f * 2 ^ r * be ^ q') ≤
      (2 ^ n1 * al ^ a2 * be ^ b2) * (b * z ^ q' * (2 * be) ^ f) := by
    have hpal := pow_add_le 1 b e (by omega)
    rw [Nat.mul_one] at hpal
    have hw2 : w ^ c * w ^ f = (b + 1) ^ e := by
      rw [← Nat.pow_add, hcf, Nat.pow_mul, Nat.pow_two, hww]
    have h2 : 2 ^ n1 * 2 ^ f = 4 ^ e * 2 ^ r := by
      rw [← Nat.pow_add, hn1, Nat.pow_add, Nat.pow_mul]
    have hbb : be ^ b2 * be ^ f = be ^ e * be ^ q' := by
      rw [← Nat.pow_add, hb2, Nat.pow_add]
    have hal2 : al ^ a2 = al ^ e * al ^ q' := by rw [ha2, Nat.pow_add]
    have h3 : b ^ e = 4 ^ e * al ^ e * be ^ e := by rw [← hb, Nat.mul_pow, Nat.mul_pow]
    have e1 : (w ^ c * (al * z) ^ q') * ((b - e) * w ^ f * 2 ^ r * be ^ q') =
        ((b - e) * (w ^ c * w ^ f)) * (al ^ q' * z ^ q' * 2 ^ r * be ^ q') := by
      rw [Nat.mul_pow]; simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    have e2 : (2 ^ n1 * al ^ a2 * be ^ b2) * (b * z ^ q' * (2 * be) ^ f) =
        (b * ((2 ^ n1 * 2 ^ f) * al ^ a2 * (be ^ b2 * be ^ f))) * z ^ q' := by
      rw [Nat.mul_pow]; simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    have e3 : b * ((4 ^ e * 2 ^ r) * (al ^ e * al ^ q') * (be ^ e * be ^ q')) * z ^ q' =
        (b * (4 ^ e * al ^ e * be ^ e)) * (al ^ q' * z ^ q' * 2 ^ r * be ^ q') := by
      simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    rw [e1, e2, h2, hal2, hbb, e3, hw2, ← h3]
    exact Nat.mul_le_mul_right _ hpal
  apply shifted_bound_with_factor (A := w) (D := 2 * be) (l := l) hbe hal
    (hdec := ratio_power_bound hnum hu hUV hratio hc)
  · have hpow : w ^ C * (al * z) ^ Q = w * (w ^ c * (al * z) ^ q') ^ n := by
      rw [hC, hQ, Nat.pow_succ, NumAux.pw, NumAux.pw,
        Nat.mul_pow (w ^ c) ((al * z) ^ q') n]
      ac_rfl
    rw [← hpow]
    exact hY
  · have htwo : 2 ^ N = 2 * (2 ^ n1) ^ n := by
      rw [hN, Nat.pow_succ, NumAux.pw, Nat.mul_comm]
    rw [htwo, pow_shift hs, Nat.mul_assoc (2 * (2 ^ n1) ^ n),
      Nat.mul_assoc ((al ^ a2) ^ n * al ^ l), pow_decrease hs2, Nat.mul_pow, Nat.mul_pow]
    ac_rfl

set_option exponentiation.threshold 400000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem analyticUpper (Y M : Nat)
    (hY : Y * (α ^ (manuscriptMiddle - 1 - P) *
      β ^ (C + 2 * Q - (manuscriptMiddle - 1 - P))) ≤ (α + β) ^ C * (α * (α + 2 * β)) ^ Q)
    (hM : M * L ^ (m - 1) ≤ m * 2 ^ q * L * Λ ^ (m - 1)) :
    2 ^ 102 * (choose N1 (manuscriptMiddle - 1 - Q) + Y + 2 ^ C * M) ≤
      3 * 2 ^ N1 := by
  have hX : 2 ^ 102 * choose N1 (manuscriptMiddle - 1 - Q) ≤ 2 ^ N1 :=
    familyOne_bound (2 ^ 102) m 113549 21 113570 113528 2675 2676 5351 28633200
      N1 (manuscriptMiddle - 1 - Q) 3000 99613203 100000000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hY' : 2 ^ 102 * Y ≤ 2 ^ N1 :=
    familyTwo_bound (2 ^ 102) m 226529 359 113360 191 113719 113528 227098 569
      α β (α + β) (α + 2 * β) 22553000 C Q (manuscriptMiddle - 1 - P) N1 Y
      3000 99593848 100000000 hY
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hZ : 2 ^ 102 * (2 ^ C * M) ≤ 2 ^ N1 :=
    NumAux.Z_bound (2 ^ 102) m C N1 569 q L Λ M 600 30 hM
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Nat.mul_add, Nat.mul_add]
  omega

private theorem block_powers {a b x y u v t : Nat}
    (hblock : a ^ x ≤ b ^ y) (htail : a ^ u ≤ b ^ v) :
    a ^ (x * t + u) ≤ b ^ (y * t + v) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul a, Nat.pow_mul b]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hblock t) htail

set_option exponentiation.threshold 400000 in
private theorem phaseTwo_lower : 2 ^ 27 * 2 ^ (P + Q) ≤ 3 ^ Q := by
  have hblock : 2 ^ (569 * 660 + 1) ≤ 3 ^ (359 * 660) := by decide
  have htail : 2 ^ (569 * 180) ≤ 3 ^ (359 * 180) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    2 ^ 27 * 2 ^ (P + Q) = 2 ^ (27 + (P + Q)) := (Nat.pow_add _ _ _).symm
    _ = 2 ^ ((569 * 660 + 1) * 27 + 569 * 180) := congrArg (Nat.pow 2) (by decide)
    _ ≤ 3 ^ ((359 * 660) * 27 + 359 * 180) :=
      block_powers (a := 2) (b := 3) (x := 569 * 660 + 1) (y := 359 * 660)
        (u := 569 * 180) (v := 359 * 180) (t := 27) hblock htail
    _ = 3 ^ Q := congrArg (Nat.pow 3) (by decide)

private theorem weighted_outer_bound {c p q n peak : Nat}
    (hn : n = c + (p + q)) (hphase : 2 ^ 27 * 2 ^ (p + q) ≤ 3 ^ q)
    (hpeak : choose c (c / 2) * (choose q (q / 3) * 2 ^ (q - q / 3)) ≤ peak)
    (hscale : (c + 1) * (q + 1) ≤ 2 ^ 27 * 2 ^ 32) :
    2 ^ n ≤ 2 ^ 32 * peak := by
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2 ^ 27)
  calc
    2 ^ 27 * 2 ^ n = 2 ^ c * (2 ^ 27 * 2 ^ (p + q)) := by rw [hn, Nat.pow_add]; ac_rfl
    _ ≤ 2 ^ c * 3 ^ q := Nat.mul_le_mul_left _ hphase
    _ ≤ ((c + 1) * choose c (c / 2)) *
          ((q + 1) * (choose q (q / 3) * 2 ^ (q - q / 3))) :=
      Nat.mul_le_mul (central_choose_lower c) (weighted_binom_lower q)
    _ = ((c + 1) * (q + 1)) *
          (choose c (c / 2) * (choose q (q / 3) * 2 ^ (q - q / 3))) := by ac_rfl
    _ ≤ ((c + 1) * (q + 1)) * peak := Nat.mul_le_mul_left _ hpeak
    _ ≤ (2 ^ 27 * 2 ^ 32) * peak := Nat.mul_le_mul_right _ hscale
    _ = 2 ^ 27 * (2 ^ 32 * peak) := by rw [Nat.mul_assoc]

private theorem outer_bounds :
    2 ^ N1 ≤ 2 ^ 32 * totalDomCount theGraph k1 ∧
    2 ^ N1 ≤ 2 ^ 32 * totalDomCount theGraph k3 :=
  ⟨Nat.le_trans (NumAux.lb1 N1 (2 ^ 32) (by decide)) (Nat.mul_le_mul_left _ peak1),
    weighted_outer_bound (c := C) (p := P) (q := Q) (n := N1)
      (peak := totalDomCount theGraph k3) (by decide) phaseTwo_lower peak3 (by decide)⟩

private theorem margin_from_bounds {B X Y : Nat} (hB : 0 < B)
    (hX : 2 ^ 102 * X ≤ 3 * B) (hY : B ≤ 2 ^ 32 * Y) :
    2 ^ 68 * X < Y := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ 102)
  calc
    2 ^ 102 * (2 ^ 68 * X) = 2 ^ 68 * (2 ^ 102 * X) := by ac_rfl
    _ ≤ 2 ^ 68 * (3 * B) := Nat.mul_le_mul_left _ hX
    _ < 2 ^ 70 * B := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide) hB
    _ ≤ 2 ^ 102 * Y := by
      simpa only [← Nat.mul_assoc, ← Nat.pow_add] using Nat.mul_le_mul_left (2 ^ 70) hY

/-- The analytic valley at the indices stated in the manuscript. -/
theorem manuscript_margin :
    2 ^ 68 * totalDomCount theGraph manuscriptMiddle < totalDomCount theGraph k1 ∧
    2 ^ 68 * totalDomCount theGraph manuscriptMiddle < totalDomCount theGraph k3 := by
  have hupper := ub_valley m p q hm0 manuscriptMiddle (by decide)
  rw [hC, hP, hQ, hN1, ← totalDomCount_eq] at hupper
  change totalDomCount theGraph manuscriptMiddle ≤ _ at hupper
  have hchernoff :
      fam2Count m p q hm0 (manuscriptMiddle - 1 - P) *
        (α ^ (manuscriptMiddle - 1 - P) * β ^ (C + 2 * Q - (manuscriptMiddle - 1 - P))) ≤
        (α + β) ^ C * (α * (α + 2 * β)) ^ Q := by
    have h := fam2_chernoff m p q hm0 (manuscriptMiddle - 1 - P) α β (by decide)
    rw [hC, hQ] at h
    exact h
  have hbound := analyticUpper (fam2Count m p q hm0 (manuscriptMiddle - 1 - P))
    (mixedCount m p q hm0) hchernoff mixed_at
  have hB := Nat.le_trans (Nat.mul_le_mul_left (2 ^ 102) hupper) hbound
  exact ⟨margin_from_bounds (Nat.pow_pos (by decide)) hB outer_bounds.1,
    margin_from_bounds (Nat.pow_pos (by decide)) hB outer_bounds.2⟩

end AlikhaniJafariDisproof

#print axioms AlikhaniJafariDisproof.manuscript_margin
