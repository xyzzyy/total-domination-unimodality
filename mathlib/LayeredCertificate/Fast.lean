import LayeredCertificate.Evaluator
import LayeredCertificate.GroupTables
import Mathlib.Algebra.Polynomial.Eval.Degree

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

/-- Binary exponentiation with an explicit recursion fuel `f` (`n < 2 ^ f`). -/
def powBits (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n =>
    strictNat (powBits a f (n / 2)) fun y =>
      if n % 2 = 0 then y * y else y * y * a

theorem powBits_eq (a f n : ℕ) (h : n < 2 ^ f) : powBits a f n = a ^ n := by
  induction f generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powBits]
  | succ f ih =>
    rw [pow_succ] at h
    have hd : n / 2 < 2 ^ f := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [powBits, strictNat_eq, ih _ hd, ← pow_add]
    have hn := Nat.mod_add_div n 2
    have hm := Nat.mod_lt n (by decide : 0 < 2)
    split
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

/-- Change the digit base of a packed polynomial from `small` to `large` via divide-and-conquer. -/
def widenDigits (small large : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, count, x => if count = 0 then 0 else x % small
  | f + 1, count, x =>
    let left := count / 2
    strictNat (powBits small 13 left) fun scale =>
      strictNat (widenDigits small large f left (x % scale)) fun lo =>
        strictNat (widenDigits small large f (count - left) (x / scale)) fun hi =>
          lo + hi * powBits large 13 left

private theorem packedDigit_mod (base x k len : ℕ) (hbase : 0 < base) (h : k < len) :
    (x % base ^ len) / base ^ k % base = x / base ^ k % base := by
  conv_rhs => rw [← Nat.mod_add_div x (base ^ len)]
  rw [show base ^ len = base * base ^ (len - k - 1) * base ^ k by
    rw [← pow_succ', ← pow_add]; congr 1; omega]
  rw [show base * base ^ (len - k - 1) * base ^ k *
        (x / (base * base ^ (len - k - 1) * base ^ k)) =
      base ^ k * (base * (base ^ (len - k - 1) *
        (x / (base * base ^ (len - k - 1) * base ^ k)))) by ac_rfl]
  rw [Nat.add_mul_div_left _ _ (pow_pos hbase _), Nat.add_mul_mod_self_left]

private theorem widenDigits_eq_sum (small large f count x : ℕ)
    (hsmall : 0 < small) (hc : count ≤ 2 ^ f) (h13 : count < 2 ^ 13) :
    widenDigits small large f count x =
      ∑ k ∈ range count, (x / small ^ k % small) * large ^ k := by
  induction f generalizing count x with
  | zero =>
    have h : count = 0 ∨ count = 1 := by simp at hc; omega
    rcases h with rfl | rfl <;> simp [widenDigits]
  | succ f ih =>
    let left := count / 2
    have hle : left ≤ count := Nat.div_le_self _ _
    rw [pow_succ] at hc
    have hl : left ≤ 2 ^ f := by omega
    have hr : count - left ≤ 2 ^ f := by omega
    have hcut : left + (count - left) = count := by omega
    simp only [widenDigits, strictNat_eq]
    rw [powBits_eq _ _ _ (hle.trans_lt h13), powBits_eq _ _ _ (hle.trans_lt h13),
      ih _ _ hl (hle.trans_lt h13), ih _ _ hr (by omega), sum_mul]
    conv_rhs => rw [← hcut, sum_range_add]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [packedDigit_mod _ _ _ _ hsmall (mem_range.mp hk)]
    · refine sum_congr rfl fun k _ => ?_
      rw [Nat.div_div_eq_div_mul, pow_add, pow_add]
      ac_rfl

theorem widenDigits_eq_eval (P : Polynomial ℕ) (small large f count : ℕ)
    (hsmall : 0 < small) (hcoeff : ∀ k, P.coeff k < small) (hdeg : P.natDegree < count)
    (hc : count ≤ 2 ^ f) (h13 : count < 2 ^ 13) :
    widenDigits small large f count (P.eval small) = P.eval large := by
  rw [widenDigits_eq_sum _ _ _ _ _ hsmall hc h13, eval_eq_sum_range' hdeg large]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_of_eval hsmall hcoeff k]

private theorem subsetPolynomial_coeff_le_pow {V : Type*} [Fintype V] (P : Finset V → Prop) (k : ℕ) :
    (subsetPolynomial P).coeff k ≤ 2 ^ Fintype.card V := by
  classical
  have hcoeff : (subsetPolynomial P).coeff k =
      (univ.filter fun S : Finset V => P S ∧ S.card = k).card := by
    rw [card_eq_sum_ones, sum_filter]
    simp only [subsetPolynomial, finset_sum_coeff]
    apply sum_congr rfl
    intro S _
    change (if P S then X ^ S.card else (0 : Polynomial ℕ)).coeff k = _
    split_ifs with hP hBoth hBoth
    · simp [coeff_X_pow, hBoth.2]
    · have hk : S.card ≠ k := fun h => hBoth ⟨hP, h⟩
      simp [coeff_X_pow, Ne.symm hk]
    · exact (hP hBoth.1).elim
    · simp
  rw [hcoeff]
  exact (card_filter_le _ _).trans_eq (by rw [← powerset_univ, card_powerset, card_univ])

private theorem subsetPolynomial_degree_le {V : Type*} [Fintype V] (P : Finset V → Prop) :
    (subsetPolynomial P).natDegree ≤ Fintype.card V := by
  classical
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  simp only [subsetPolynomial, finset_sum_coeff]
  apply sum_eq_zero
  intro S _
  change (if P S then X ^ S.card else (0 : Polynomial ℕ)).coeff k = 0
  split_ifs with hP
  · have hne : S.card ≠ k := ne_of_lt (lt_of_le_of_lt S.card_le_univ hk)
    simp [coeff_X_pow, Ne.symm hne]
  · simp

theorem card_rootLeaf (w : Witness) : Fintype.card (A ⊕ B ⊕ Leaf w) = 2765 := by
  have hLeaf : Fintype.card (Leaf w) = guards w * 2 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_const, card_univ, card_guard, nsmul_eq_mul, Nat.cast_id]
  rw [Fintype.card_sum, Fintype.card_sum, hLeaf]
  simp only [Fintype.card_prod, Fintype.card_fin]
  cases w <;> decide

theorem cyclicMaskCount_coeff_lt (w : Witness) (k : ℕ) :
    (cyclicMaskCount w).coeff k < 2 ^ 2766 := by
  rw [← rootLeaf_maskCount]
  apply (subsetPolynomial_coeff_le_pow _ k).trans_lt
  rw [card_rootLeaf, pow_succ]
  have h : 0 < 2 ^ 2765 := by positivity
  omega

theorem cyclicMaskCount_natDegree_lt (w : Witness) :
    (cyclicMaskCount w).natDegree < 2766 := by
  rw [← rootLeaf_maskCount]
  simpa only [card_rootLeaf, Nat.lt_succ_iff] using
    subsetPolynomial_degree_le (LayeredTransfer.meetsBridgesAndGuards
      (coupled := coupled w) (leaves := fun _ : Guard w => 2))

/-! ### Bitmask key equivalence and verification of precomputed group tables -/

def popcountState (t : State) : ℕ :=
  (List.ofFn fun j : Position => if decode t j then 1 else 0).sum

def bKey (w : Witness) (s t : State) : ℕ × ℕ :=
  (bucketCount w (decode s) (decode t) (false, true),
   bucketCount w (decode s) (decode t) (true, true))

private theorem bucketCount_pair_sum (w : Witness) (s t : Mask) (five : Bool) :
    bucketCount w s t (five, false) + bucketCount w s t (five, true) =
      (univ.filter fun z : Position × Fin 8 =>
        decide ((profile w z.2).guards = 5) = five).card := by
  rw [bucketCount_eq, bucketCount_eq]
  have hdisj : Disjoint
      (univ.filter fun z : Position × Fin 8 => classifyB w s t z = (five, false))
      (univ.filter fun z : Position × Fin 8 => classifyB w s t z = (five, true)) := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2
    rw [h1] at h2
    cases h2
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [mem_union, mem_filter, mem_univ, true_and, classifyB, Prod.mk.injEq]
  cases decide (maskEligible w s t z.1 z.2) <;> simp

theorem bucketCount_sum4 (w : Witness) (s t : State) :
    bucketCount w (decode s) (decode t) (false, false) +
    bucketCount w (decode s) (decode t) (false, true) = 30 := by
  rw [bucketCount_pair_sum]
  have h : ∀ w : Witness, (univ.filter fun z : Position × Fin 8 =>
      decide ((profile w z.2).guards = 5) = false).card = 30 := by decide
  exact h w

theorem bucketCount_sum5 (w : Witness) (s t : State) :
    bucketCount w (decode s) (decode t) (true, false) +
    bucketCount w (decode s) (decode t) (true, true) = 10 := by
  rw [bucketCount_pair_sum]
  have h : ∀ w : Witness, (univ.filter fun z : Position × Fin 8 =>
      decide ((profile w z.2).guards = 5) = true).card = 10 := by decide
  exact h w

theorem popcountState_le : ∀ t : State, popcountState t ≤ 5 := by decide

/-- Bitmask representation of a list of offsets shifted by `j`. -/
def offsetMask (j : Position) (offs : List Position) : ℕ :=
  offs.foldl (fun acc d => acc ||| (1 <<< (j + d).val)) 0

private theorem offsetMask_test (s : State) (j : Position) (offs : List Position) :
    (s.val &&& offsetMask j offs == 0) =
      decide (∀ d ∈ offs, decode s (j + d) = false) := by
  have hfold : ∀ (init : ℕ) (l : List Position),
      (s.val &&& l.foldl (fun acc d => acc ||| (1 <<< (j + d).val)) init == 0) =
        ((s.val &&& init == 0) && decide (∀ d ∈ l, decode s (j + d) = false)) := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons d ds ih =>
      rw [List.foldl_cons, ih]
      have hbit : (s.val &&& (init ||| (1 <<< (j + d).val)) == 0) =
          ((s.val &&& init == 0) && decide (decode s (j + d) = false)) := by
        rw [Nat.and_or_distrib_left]
        have hor : ∀ a b : ℕ, (a ||| b == 0) = ((a == 0) && (b == 0)) := by
          intro a b
          cases ha : (a == 0) <;> cases hb : (b == 0)
          · simp only [Bool.false_and, beq_eq_false_iff_ne] at *
            intro h
            have h0 := congrArg (fun n => n.testBit) h
            apply ha
            apply Nat.eq_of_testBit_eq
            intro i
            have := congrFun h0 i
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
            simpa only [Nat.zero_testBit] using this.1
          · simp only [Bool.false_and, beq_eq_false_iff_ne, beq_iff_eq] at *
            subst hb; simp [ha]
          · simp only [Bool.true_and, beq_eq_false_iff_ne, beq_iff_eq] at *
            subst ha; simp [hb]
          · simp only [Bool.true_and, beq_iff_eq] at *
            subst ha; subst hb; rfl
        rw [hor]
        congr 1
        have h1 : (s.val &&& (1 <<< (j + d).val) == 0) = decide (decode s (j + d) = false) := by
          unfold decode
          cases htb : s.val.testBit (j + d).val
          · simp only [decide_True, beq_iff_eq]
            apply Nat.eq_of_testBit_eq
            intro i
            simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
            by_cases hi : i = (j + d).val
            · subst hi; simp [htb]
            · by_cases hlt : (j + d).val ≤ i
              · have h1lt : 1 < 2 ^ (i - (j + d).val) :=
                  Nat.one_lt_two_pow (by omega)
                simp [hlt, Nat.testBit_lt_two_pow h1lt]
              · simp [hlt]
          · simp only [Bool.true_eq_false, decide_False, beq_eq_false_iff_ne]
            intro h
            have h0 := congrArg (fun n => n.testBit (j + d).val) h
            simp [Nat.testBit_and, Nat.testBit_shiftLeft, htb] at h0
        exact h1
      rw [hbit, Bool.and_assoc]
      congr 1
      by_cases hd : decode s (j + d) = false <;>
        by_cases hds : ∀ x ∈ ds, decode s (j + x) = false <;>
        simp [hd, hds]
  simpa [offsetMask] using hfold 0 offs

/-- Fast bitmask eligibility test matching `maskEligible`. -/
def fastEligible (w : Witness) (s t : State) (j : Position) (r : Fin 8) : Bool :=
  let p := profile w r
  (s.val &&& offsetMask j p.previous == 0) && (t.val &&& offsetMask j p.current == 0)

theorem fastEligible_eq (w : Witness) (s t : State) (j : Position) (r : Fin 8) :
    fastEligible w s t j r = decide (maskEligible w (decode s) (decode t) j r) := by
  rw [fastEligible, offsetMask_test, offsetMask_test]
  have hiff : maskEligible w (decode s) (decode t) j r ↔
      (∀ d ∈ (profile w r).previous, decode s (j + d) = false) ∧
      (∀ d ∈ (profile w r).current, decode t (j + d) = false) := by
    unfold maskEligible allowed
    constructor
    · intro h
      exact ⟨fun d hd => h (true, d) hd, fun d hd => h (false, d) hd⟩
    · rintro ⟨hp, hc⟩ ⟨(_ | _), d⟩ hd
      · exact hc d hd
      · exact hp d hd
  by_cases h1 : ∀ d ∈ (profile w r).previous, decode s (j + d) = false <;>
    by_cases h2 : ∀ d ∈ (profile w r).current, decode t (j + d) = false
  · have hm : maskEligible w (decode s) (decode t) j r := hiff.mpr ⟨h1, h2⟩
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true hm]; rfl
  · have hm : ¬ maskEligible w (decode s) (decode t) j r := fun h => h2 (hiff.mp h).2
    rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hm]; rfl
  · have hm : ¬ maskEligible w (decode s) (decode t) j r := fun h => h1 (hiff.mp h).1
    rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false hm]; rfl
  · have hm : ¬ maskEligible w (decode s) (decode t) j r := fun h => h1 (hiff.mp h).1
    rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hm]; rfl

/-- Fast bitmask computation of `(c4, c5)` matching `bKey` without `List.ofFn` overhead. -/
private def fastPos (w : Witness) (s t : ℕ) (j : ℕ) : ℕ × ℕ :=
  let b0 := 1 <<< j
  let b1 := 1 <<< ((j + 1) % 5)
  let b2 := 1 <<< ((j + 2) % 5)
  let s0 := s &&& b0 == 0
  let s1 := s &&& b1 == 0
  let t0 := t &&& b0 == 0
  let t2 := t &&& b2 == 0
  let p01_c02 := if s0 && s1 && t0 && t2 then 1 else 0
  let p0_c02 := if s0 && t0 && t2 then 1 else 0
  let p1_c02 := if s1 && t0 && t2 then 1 else 0
  match w with
  | .n6580 =>
    let p01_c0 := if s0 && s1 && t0 then 1 else 0
    let p0_c2 := if s0 && t2 then 1 else 0
    (p01_c0 + p0_c2 + p0_c02 + 3 * p1_c02, 2 * p01_c02)
  | .n6685 =>
    (5 * p1_c02 + p0_c02, 2 * p01_c02)
  | .n6790 =>
    (3 * p0_c02 + 3 * p01_c02, 2 * p1_c02)

def fastBKey (w : Witness) (s t : State) : ℕ × ℕ :=
  let p0 := fastPos w s.val t.val 0
  let p1 := fastPos w s.val t.val 1
  let p2 := fastPos w s.val t.val 2
  let p3 := fastPos w s.val t.val 3
  let p4 := fastPos w s.val t.val 4
  (p0.1 + p1.1 + p2.1 + p3.1 + p4.1, p0.2 + p1.2 + p2.2 + p3.2 + p4.2)

private theorem fastPos_eq (w : Witness) (s t : State) (j : Position) :
    fastPos w s.val t.val j.val =
      ((List.ofFn fun r : Fin 8 =>
          if classifyB w (decode s) (decode t) (j, r) = (false, true) then 1 else 0).sum,
       (List.ofFn fun r : Fin 8 =>
          if classifyB w (decode s) (decode t) (j, r) = (true, true) then 1 else 0).sum) := by
  have hbit (u : State) (k : Position) :
      (u.val &&& (1 <<< k.val) = 0) ↔ decode u k = false := by
    have hzk : (0 : Position) + k = k := by
      have : ∀ k : Position, (0 : Position) + k = k := by decide
      exact this k
    have := offsetMask_test u 0 [k]
    simp only [offsetMask, List.foldl_cons, List.foldl_nil, Nat.zero_or, hzk,
      List.mem_singleton, forall_eq] at this
    rw [← beq_iff_eq, this, decide_eq_true_eq]
  have h1 : (j + (1 : Position)).val = (j.val + 1) % 5 := by
    have : ∀ j : Position, (j + 1).val = (j.val + 1) % 5 := by decide
    exact this j
  have h2 : (j + (2 : Position)).val = (j.val + 2) % 5 := by
    have : ∀ j : Position, (j + 2).val = (j.val + 2) % 5 := by decide
    exact this j
  have hElig (r : Fin 8) :
      classifyB w (decode s) (decode t) (j, r) =
        (decide ((profile w r).guards = 5),
         decide (∀ d ∈ (profile w r).previous, decode s (j + d) = false) &&
         decide (∀ d ∈ (profile w r).current, decode t (j + d) = false)) := by
    simp only [classifyB, ← fastEligible_eq, fastEligible, offsetMask_test]
  simp only [hElig, List.sum_ofFn, Fin.sum_univ_eight]
  cases w <;>
    (simp [fastPos, profile]
     simp only [← h1, ← h2, hbit]
     cases decode s j <;> cases decode s (j + 1) <;>
     cases decode t j <;> cases decode t (j + 2) <;>
     simp)

theorem fastBKey_eq (w : Witness) (s t : State) : fastBKey w s t = bKey w s t := by
  unfold fastBKey bKey bucketCount
  simp only [List.sum_ofFn, Fin.sum_univ_five]
  have h0 := fastPos_eq w s t 0
  have h1 := fastPos_eq w s t 1
  have h2 := fastPos_eq w s t 2
  have h3 := fastPos_eq w s t 3
  have h4 := fastPos_eq w s t 4
  simp only [List.sum_ofFn] at h0 h1 h2 h3 h4
  change ((fastPos w s.val t.val (0 : Position).val).1 + (fastPos w s.val t.val (1 : Position).val).1 +
      (fastPos w s.val t.val (2 : Position).val).1 + (fastPos w s.val t.val (3 : Position).val).1 +
      (fastPos w s.val t.val (4 : Position).val).1,
    (fastPos w s.val t.val (0 : Position).val).2 + (fastPos w s.val t.val (1 : Position).val).2 +
      (fastPos w s.val t.val (2 : Position).val).2 + (fastPos w s.val t.val (3 : Position).val).2 +
      (fastPos w s.val t.val (4 : Position).val).2) = _
  rw [h0, h1, h2, h3, h4]

/-- Check that `groupsOf w` partitions all 32 states for every `t` and every key matches `fastBKey`. -/
def checkGroupsOf (w : Witness) : Bool :=
  (groupsOf w).length == 32 &&
  (List.finRange 32).all fun t =>
    let gs := (groupsOf w).getD t.val []
    let flat := gs.flatMap Prod.snd
    (List.finRange 32).all (fun s => flat.count s == 1) &&
    gs.all fun g =>
      g.1 < (keysOf w).length &&
      g.2.all fun s => (keysOf w).getD g.1 (0, 0) == fastBKey w s t

/-- Check that `initIdxOf w` matches `fastBKey w (representative o) t` for all 8 orbits and 32 targets. -/
def checkInitIdxOf (w : Witness) : Bool :=
  (List.finRange 8).all fun o =>
    (List.finRange 32).all fun t =>
      let idx := ((initIdxOf w).getD o.val []).getD t.val 0
      idx < (keysOf w).length &&
      (keysOf w).getD idx (0, 0) == fastBKey w (representative o) t

set_option maxHeartbeats 2000000 in
theorem checkGroupsOf_true (w : Witness) : checkGroupsOf w = true := by
  cases w <;> rfl

theorem checkInitIdxOf_true (w : Witness) : checkInitIdxOf w = true := by
  cases w <;> rfl

/-! ### Power tables and grouped trace using precomputed literal tables -/

theorem aProd_eq_pow (x : ℕ) (t : State) :
    (List.ofFn fun j : Position => aValue x (decode t j)).prod =
      aValue x true ^ popcountState t * aValue x false ^ (5 - popcountState t) := by
  have hcard : popcountState t = (univ.filter fun j : Position => decode t j = true).card := by
    simp only [popcountState, List.sum_ofFn, card_filter]
  have hcompl : 5 - popcountState t = (univ.filter fun j : Position => decode t j = false).card := by
    have hsum : (univ.filter fun j : Position => decode t j = true).card +
        (univ.filter fun j : Position => decode t j = false).card = 5 := by
      have := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (univ : Finset Position)) (p := fun j => decode t j = true)
      simpa [Bool.not_eq_true] using this
    omega
  rw [List.prod_ofFn, hcompl, hcard]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (univ : Finset Position))
    (p := fun j => decode t j = true)]
  congr 1
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(mem_filter.mp hj).2]
  · rw [← Finset.prod_const]
    have heq : univ.filter (fun j : Position => ¬ decode t j = true) =
        univ.filter (fun j : Position => decode t j = false) := by
      ext j; simp [Bool.not_eq_true]
    rw [heq]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(mem_filter.mp hj).2]

/-- Precomputed powers `[cur * a^0, ..., cur * a^n]` in linear time. -/
def powVecAux (a : ℕ) : (n : ℕ) → ℕ → List.Vector ℕ (n + 1)
  | 0, cur => ⟨[cur], rfl⟩
  | n + 1, cur =>
    strictNat (cur * a) fun next =>
      ⟨cur :: (powVecAux a n next).val, by simp [(powVecAux a n next).property]⟩

/-- Precomputed powers `[a^0, a^1, ..., a^n]` by iterated multiplication. -/
def powVec (a : ℕ) (n : ℕ) : List.Vector ℕ (n + 1) :=
  powVecAux a n 1

private theorem powVecAux_get (a : ℕ) : ∀ (n : ℕ) (cur : ℕ) (k : Fin (n + 1)),
    (powVecAux a n cur).get k = cur * a ^ k.val
  | 0, cur, ⟨0, _⟩ => by simp [powVecAux, List.Vector.get]
  | n + 1, cur, ⟨0, _⟩ => by simp [powVecAux, strictNat_eq, List.Vector.get]
  | n + 1, cur, ⟨k + 1, hk⟩ => by
    rw [powVecAux, strictNat_eq]
    have ih := powVecAux_get a n (cur * a) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    simpa [List.Vector.get, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ih

private theorem powVec_get (a : ℕ) (n : ℕ) (k : Fin (n + 1)) :
    (powVec a n).get k = a ^ k.val := by
  simpa [powVec] using powVecAux_get a n 1 k

def aTable (x : ℕ) : List.Vector ℕ 6 :=
  strictNat (aValue x false) fun aF =>
    strictNat (aValue x true) fun aT =>
      strictVector strictNat (powVec aF 5) fun pF =>
        strictVector strictNat (powVec aT 5) fun pT =>
          List.Vector.ofFn fun k : Fin 6 => pT.get k * pF.get ⟨5 - k.val, by omega⟩

theorem aTable_get (x : ℕ) (t : State) :
    (aTable x).get ⟨popcountState t, Nat.lt_succ_of_le (popcountState_le t)⟩ =
      (List.ofFn fun j : Position => aValue x (decode t j)).prod := by
  simp only [aTable, strictNat_eq, strictVector_eq _ strictNat_eq, List.Vector.get_ofFn,
    powVec_get, aProd_eq_pow]

def b4Table (x : ℕ) : List.Vector ℕ 31 :=
  strictNat (bValue x 4 false) fun bF =>
    strictNat (bValue x 4 true) fun bT =>
      strictVector strictNat (powVec bF 30) fun pF =>
        strictVector strictNat (powVec bT 30) fun pT =>
          List.Vector.ofFn fun c : Fin 31 => pF.get ⟨30 - c.val, by omega⟩ * pT.get c

def b5Table (x : ℕ) : List.Vector ℕ 11 :=
  strictNat (bValue x 5 false) fun bF =>
    strictNat (bValue x 5 true) fun bT =>
      strictVector strictNat (powVec bF 10) fun pF =>
        strictVector strictNat (powVec bT 10) fun pT =>
          List.Vector.ofFn fun c : Fin 11 => pF.get ⟨10 - c.val, by omega⟩ * pT.get c

theorem b4Table_get (x : ℕ) (c : Fin 31) :
    (b4Table x).get c = bValue x 4 false ^ (30 - c.val) * bValue x 4 true ^ c.val := by
  simp only [b4Table, strictNat_eq, strictVector_eq _ strictNat_eq, List.Vector.get_ofFn, powVec_get]

theorem b5Table_get (x : ℕ) (c : Fin 11) :
    (b5Table x).get c = bValue x 5 false ^ (10 - c.val) * bValue x 5 true ^ c.val := by
  simp only [b5Table, strictNat_eq, strictVector_eq _ strictNat_eq, List.Vector.get_ofFn, powVec_get]

def bKeyValue (b4 : List.Vector ℕ 31) (b5 : List.Vector ℕ 11) (k : ℕ × ℕ) : ℕ :=
  if h1 : k.1 < 31 then
    if h2 : k.2 < 11 then
      b4.get ⟨k.1, h1⟩ * b5.get ⟨k.2, h2⟩
    else 0
  else 0

theorem bKeyValue_eq (w : Witness) (x : ℕ) (s t : State) :
    (aTable x).get ⟨popcountState t, Nat.lt_succ_of_le (popcountState_le t)⟩ *
      bKeyValue (b4Table x) (b5Table x) (bKey w s t) = packedEntry w x s t := by
  have h4 := bucketCount_sum4 w s t
  have h5 := bucketCount_sum5 w s t
  have h4lt : (bKey w s t).1 < 31 := by unfold bKey; omega
  have h5lt : (bKey w s t).2 < 11 := by unfold bKey; omega
  have h4sub : 30 - (bKey w s t).1 = bucketCount w (decode s) (decode t) (false, false) := by
    unfold bKey; omega
  have h5sub : 10 - (bKey w s t).2 = bucketCount w (decode s) (decode t) (true, false) := by
    unfold bKey; omega
  rw [aTable_get, bKeyValue, dif_pos h4lt, dif_pos h5lt, b4Table_get, b5Table_get, h4sub, h5sub]
  unfold packedEntry bKey
  ring

/-- Precomputed per-target groups with their resolved `b` weights. -/
abbrev StepGroups := List.Vector (List (ℕ × List State)) 32

def buildStepGroups (w : Witness) (bVals : List ℕ) : StepGroups :=
  List.Vector.ofFn fun t : State =>
    ((groupsOf w).getD t.val []).map fun g => (bVals.getD g.1 0, g.2)

/-- Single entry `t` of the forward transfer step using precomputed `StepGroups`. -/
def groupedStepAt (aTbl : List.Vector ℕ 6) (gs : StepGroups) (v : Row) (t : State) : ℕ :=
  aTbl.get ⟨popcountState t, Nat.lt_succ_of_le (popcountState_le t)⟩ *
    ((gs.get t).map fun g => g.1 * (g.2.map fun s => v.get s).sum).sum

/-- One forward transfer step `v_{n+1}[t] = ∑ s, v_n[s] * T[s][t]`. -/
def groupedStep (aTbl : List.Vector ℕ 6) (gs : StepGroups) (v : Row) : Row :=
  List.Vector.ofFn fun t : State => groupedStepAt aTbl gs v t

private theorem list_sum_groups_eq {α : Type*} (gs : List (ℕ × List α)) (f : α → ℕ) (v : α → ℕ)
    (hkey : ∀ g ∈ gs, ∀ s ∈ g.2, g.1 = f s) :
    (gs.map fun g => g.1 * (g.2.map v).sum).sum =
      ((gs.flatMap Prod.snd).map fun s => f s * v s).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨gv, gl⟩
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    rw [ih (fun g' hg' => hkey g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    have hg : ∀ s ∈ gl, gv = f s := hkey (gv, gl) List.mem_cons_self
    clear ih hkey
    induction gl with
    | nil => simp
    | cons s ss ihs =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ihs (fun x hx => hg x (List.mem_cons_of_mem s hx)), hg s List.mem_cons_self]

private theorem groupedStepAt_eq (w : Witness) (x : ℕ) (v : Row) (t : State) :
    groupedStepAt (aTable x) (buildStepGroups w ((keysOf w).map (bKeyValue (b4Table x) (b5Table x)))) v t =
      ∑ s : State, v.get s * packedEntry w x s t := by
  have hchk := checkGroupsOf_true w
  simp only [checkGroupsOf, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  have ht := hchk.2 t (List.mem_finRange t)
  unfold groupedStepAt buildStepGroups
  rw [List.Vector.get_ofFn]
  set gs := (groupsOf w).getD t.val []
  set bVals := (keysOf w).map (bKeyValue (b4Table x) (b5Table x))
  have hkey : ∀ g ∈ gs.map (fun g => (bVals.getD g.1 0, g.2)),
      ∀ s ∈ g.2, g.1 = bKeyValue (b4Table x) (b5Table x) (bKey w s t) := by
    intro g hg s hs
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have hg0' := ht.2 g0 hg0
    have hs' := hg0'.2 s hs
    rw [← fastBKey_eq, ← hs']
    have hlt : g0.1 < (keysOf w).length := hg0'.1
    have hlt' : g0.1 < bVals.length := by simp [bVals, hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt',
      List.getElem?_eq_getElem hlt, Option.getD_some, bVals, List.getElem_map]
  rw [list_sum_groups_eq _ (fun s => bKeyValue (b4Table x) (b5Table x) (bKey w s t)) (fun s => v.get s) hkey]
  have hflat : (gs.map (fun g => (bVals.getD g.1 0, g.2))).flatMap Prod.snd = gs.flatMap Prod.snd := by
    induction gs with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.flatMap_cons, ih]
  rw [hflat]
  have hperm : (gs.flatMap Prod.snd).Perm (List.finRange 32) := by
    rw [List.perm_iff_count]
    intro s
    rw [ht.1 s (List.mem_finRange s)]
    exact (List.count_eq_one_of_mem (List.nodup_finRange 32) (List.mem_finRange s)).symm
  rw [(hperm.map _).sum_eq]
  rw [show ((List.finRange 32).map fun s => bKeyValue (b4Table x) (b5Table x) (bKey w s t) * v.get s).sum =
        ∑ s : State, bKeyValue (b4Table x) (b5Table x) (bKey w s t) * v.get s by
    rw [← List.ofFn_eq_map, List.sum_ofFn]]
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← bKeyValue_eq w x s t]
  ring

/-- Forward path weight `pathWeight T n (representative o) t` computed row-by-row. -/
def groupedWalk (w : Witness) (aTbl : List.Vector ℕ 6) (bVals : List ℕ)
    (gs : StepGroups) (o : Orbit) : ℕ → Row
  | 0 => List.Vector.ofFn fun t =>
      aTbl.get ⟨popcountState t, Nat.lt_succ_of_le (popcountState_le t)⟩ *
        bVals.getD (((initIdxOf w).getD o.val []).getD t.val 0) 0
  | n + 1 =>
    strictVector strictNat (groupedWalk w aTbl bVals gs o n) fun v =>
      groupedStep aTbl gs v

private theorem pathWeight_succ_right {R M : Type*} [Fintype M] [Semiring R]
    (T : M → M → R) (n : ℕ) (s t : M) :
    pathWeight T (n + 1) s t = ∑ u, pathWeight T n s u * T u t := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change ∑ u, T s u * pathWeight T (n + 1) u t =
      ∑ v, (∑ u, T s u * pathWeight T n u v) * T v t
    simp_rw [ih, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

theorem groupedWalk_eq (w : Witness) (x : ℕ) (o : Orbit) (n : ℕ) (t : State) :
    let bVals := (keysOf w).map (bKeyValue (b4Table x) (b5Table x))
    (groupedWalk w (aTable x) bVals (buildStepGroups w bVals) o n).get t =
      pathWeight (packedEntry w x) n (representative o) t := by
  intro bVals
  induction n generalizing t with
  | zero =>
    simp only [groupedWalk, List.Vector.get_ofFn, pathWeight]
    have hchk := checkInitIdxOf_true w
    simp only [checkInitIdxOf, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have ho := hchk o (List.mem_finRange o) t (List.mem_finRange t)
    set idx := ((initIdxOf w).getD o.val []).getD t.val 0
    have hlt : idx < (keysOf w).length := ho.1
    have hlt' : idx < bVals.length := by simp [bVals, hlt]
    have hget : bVals.getD idx 0 = bKeyValue (b4Table x) (b5Table x) (bKey w (representative o) t) := by
      rw [← fastBKey_eq, ← ho.2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt',
        List.getElem?_eq_getElem hlt, Option.getD_some, bVals, List.getElem_map]
    rw [hget]
    exact bKeyValue_eq w x (representative o) t
  | succ n ih =>
    simp only [groupedWalk, strictVector_eq _ strictNat_eq, groupedStep, List.Vector.get_ofFn]
    rw [groupedStepAt_eq, pathWeight_succ_right]
    refine sum_congr rfl fun u _ => ?_
    rw [ih u]

/-- Force evaluation of `StepGroups` so group lists and weights are computed once. -/
def strictStepGroups {α : Type*} (gs : StepGroups) (k : StepGroups → α) : α :=
  strictVector (strictEntries fun g cont => strictNat g.1 fun w => cont (w, g.2)) gs k

theorem strictStepGroups_eq {α : Type*} (gs : StepGroups) (k : StepGroups → α) :
    strictStepGroups gs k = k gs := by
  unfold strictStepGroups
  exact strictVector_eq _ (fun l cont => strictEntries_eq _ (fun g c => by simp [strictNat_eq]) l cont) gs k

/-- Fast grouped trace of `T^7` evaluated at `x`. -/
def groupedTrace (w : Witness) (x : ℕ) : ℕ :=
  strictVector strictNat (aTable x) fun aTbl =>
    strictVector strictNat (b4Table x) fun b4 =>
      strictVector strictNat (b5Table x) fun b5 =>
        strictEntries strictNat ((keysOf w).map (bKeyValue b4 b5)) fun bVals =>
          strictStepGroups (buildStepGroups w bVals) fun gs =>
            (List.ofFn fun o : Orbit =>
              let r := representative o
              strictVector strictNat (groupedWalk w aTbl bVals gs o 5) fun v =>
                orbitSize o * groupedStepAt aTbl gs v r).sum

theorem groupedTrace_eq (w : Witness) (x : ℕ) : groupedTrace w x = packedTrace w x := by
  rw [← fastTrace_eq]
  unfold groupedTrace
  rw [strictVector_eq _ strictNat_eq, strictVector_eq _ strictNat_eq,
    strictVector_eq _ strictNat_eq, strictEntries_eq _ strictNat_eq, strictStepGroups_eq]
  simp only [strictVector_eq _ strictNat_eq, List.sum_ofFn]
  unfold fastTrace
  rw [strictVector_eq _ (strictVector_eq _ strictNat_eq)]
  simp only [strictPathColumn_eq, List.sum_ofFn, pathColumn_correct, packMatrix, List.Vector.get_ofFn]
  refine sum_congr rfl fun o _ => ?_
  refine congrArg (orbitSize o * ·) ?_
  rw [groupedStepAt_eq, pathWeight_succ_right]
  refine sum_congr rfl fun u _ => ?_
  rw [groupedWalk_eq]

/-- Fast bridge factor evaluation using `powBits`. -/
def fastBridgeValue (w : Witness) (x : ℕ) : ℕ :=
  strictNat (powBits x 11 (guards w)) fun p1 =>
    strictNat (powBits (1 + x) 5 (bridgeKinds w) - 1) fun q =>
      p1 * powBits q 7 105

theorem fastBridgeValue_eq (w : Witness) (x : ℕ) : fastBridgeValue w x = bridgeValue w x := by
  have hg : guards w < 2 ^ 11 := by cases w <;> decide
  have hb : bridgeKinds w < 2 ^ 5 := by cases w <;> decide
  simp only [fastBridgeValue, strictNat_eq, bridgeValue]
  rw [powBits_eq _ _ _ hg, powBits_eq _ _ _ hb, powBits_eq _ _ _ (by decide : 105 < 2 ^ 7)]

def smallBase : ℕ := powBits 2 12 2766

theorem smallBase_eq : smallBase = 2 ^ 2766 :=
  powBits_eq 2 12 2766 (by decide)

def fastDigitBase (w : Witness) : ℕ := powBits 2 13 (order w + 1)

theorem fastDigitBase_eq (w : Witness) : fastDigitBase w = digitBase w :=
  powBits_eq 2 13 (order w + 1) (by cases w <;> decide)

/-- Evaluate `cyclicMaskCount` at `2 ^ 2766`, widen to `digitBase w`, and multiply by `bridgeValue`. -/
def fastWidenedPacked (w : Witness) : ℕ :=
  strictNat smallBase fun sb =>
    strictNat (groupedTrace w sb) fun tr =>
      strictNat (fastDigitBase w) fun lb =>
        strictNat (widenDigits sb lb 12 2766 tr) fun widened =>
          fastBridgeValue w lb * widened

theorem fastWidenedPacked_eq (w : Witness) : fastWidenedPacked w = packedPolynomial w := by
  simp only [fastWidenedPacked, strictNat_eq, fastBridgeValue_eq, groupedTrace_eq,
    smallBase_eq, fastDigitBase_eq, packedTrace_correct]
  have hw := widenDigits_eq_eval (cyclicMaskCount w) (2 ^ 2766) (digitBase w) 12 2766
    (by positivity) (cyclicMaskCount_coeff_lt w) (cyclicMaskCount_natDegree_lt w)
    (by decide) (by decide)
  rw [hw, packedPolynomial, packedTrace_correct]

/-- Extract the three target coefficients from `fastWidenedPacked w` using `powBits`. -/
def fastComputedCoefficients (w : Witness) (degrees : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  strictNat (fastWidenedPacked w) fun p =>
    strictNat (fastDigitBase w) fun b =>
      (p / powBits b 13 degrees.1 % b,
       p / powBits b 13 degrees.2.1 % b,
       p / powBits b 13 degrees.2.2 % b)

theorem fastComputedCoefficients_correct (w : Witness) (degrees : ℕ × ℕ × ℕ)
    (h1 : degrees.1 < 2 ^ 13) (h2 : degrees.2.1 < 2 ^ 13) (h3 : degrees.2.2 < 2 ^ 13) :
    fastComputedCoefficients w degrees = graphCoefficients w degrees := by
  simp only [fastComputedCoefficients, strictNat_eq, fastWidenedPacked_eq, fastDigitBase_eq,
    powBits_eq _ _ _ h1, powBits_eq _ _ _ h2, powBits_eq _ _ _ h3]
  change (packedCoeff w degrees.1, packedCoeff w degrees.2.1, packedCoeff w degrees.2.2) = _
  simp only [graphCoefficients, packedCoeff_correct, coeff_totalDomPoly]

#print axioms fastComputedCoefficients_correct

end TotalDomination.LayeredCertificate
