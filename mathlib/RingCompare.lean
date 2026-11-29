import RingWitness
import Mathlib.Algebra.GeomSum

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.RingTransfer

private def slice (bits x start count : ℕ) : ℕ :=
  (x >>> (bits * start)) &&& ((1 <<< (bits * count)) - 1)

private theorem slice_eq (bits x start count : ℕ) :
    slice bits x start count = ∑ j ∈ range count,
      packedDigit (2^bits) x (start + j) * (2^bits)^j := by
  unfold slice
  rw [Nat.one_shiftLeft, Nat.and_pow_two_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    pow_mul, pow_mul]
  induction count with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Nat.mod_pow_succ, ih, sum_range_succ, ← packedDigit_div]
    unfold packedDigit
    rw [mul_comm ((2^bits)^n)]

private def markers (bits count : ℕ) : ℕ :=
  ((1 <<< (bits * count)) - 1) / ((1 <<< bits) - 1)

private theorem markers_eq (bits count : ℕ) (hb : 0 < bits) :
    markers bits count = ∑ j ∈ range count, (2^bits)^j := by
  unfold markers
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  have hbase : 1 < 2^bits := one_lt_pow₀ (by decide) (by omega)
  rw [← geom_sum_mul_of_one_le hbase.le, Nat.mul_div_cancel _ (by omega)]

private def pack (base count : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range count, f j * base^j

private theorem pack_digit (base count : ℕ) (f : ℕ → ℕ) (hbase : 0 < base)
    (hf : ∀ j < count, f j < base) {i : ℕ} (hi : i < count) :
    packedDigit base (pack base count f) i = f i := by
  let P : Polynomial ℕ := ∑ j ∈ range count, monomial j (f j)
  have hcoeff (k : ℕ) : P.coeff k = if k < count then f k else 0 := by
    classical
    simp [P, finset_sum_coeff, coeff_monomial, eq_comm]
  have heval : P.eval base = pack base count f := by
    simp [P, pack, eval_finset_sum, eval_monomial, mul_comm]
  rw [← heval, packedDigit, digit_eq_coeff _ _ _ hbase, hcoeff, if_pos hi]
  intro j
  rw [hcoeff]
  split
  · exact hf _ (by assumption)
  · exact hbase

private theorem digit_top_bit (width x i : ℕ) :
    (packedDigit (2^(width + 1)) x i).testBit width =
      x.testBit ((width + 1) * i + width) := by
  simp only [packedDigit, Nat.testBit_mod_two_pow, Nat.lt_succ_self, Bool.true_and,
    ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  rfl

/-- Check an entire interval with one subtraction. Each coefficient must fit
    below the top bit of its digit. The set top bits prevent borrows across digits. -/
def checkPackedRange (width : ℕ) (rise : Bool) (x start stop : ℕ) : Bool :=
  let bits := width + 1
  let count := stop - start
  let lower := slice bits x start count
  let upper := slice bits x (start + 1) count
  let good := if rise then upper else lower
  let bad := if rise then lower else upper
  let ones := markers bits count
  let guard := ones <<< width
  ((good + guard - bad - ones) &&& guard) == guard

private theorem compare_sound (width good bad count : ℕ)
    (a b : ℕ → ℕ)
    (hgood : good = pack (2^(width + 1)) count a)
    (hbad : bad = pack (2^(width + 1)) count b)
    (ha : ∀ j < count, a j < 2^width) (hb : ∀ j < count, b j < 2^width)
    (h : (((good + (markers (width + 1) count <<< width) - bad -
      markers (width + 1) count) &&& (markers (width + 1) count <<< width))
      == (markers (width + 1) count <<< width)) = true)
    {i : ℕ} (hi : i < count) : b i < a i := by
  let top := 2^width
  let base := 2^(width + 1)
  let guard := markers (width + 1) count <<< width
  let ones := markers (width + 1) count
  let f (j : ℕ) := top + a j - b j - 1
  have htop : 0 < top := by positivity
  have hbase : 0 < base := by positivity
  have hdouble : base = 2 * top := by simp [base, top, pow_succ, mul_comm]
  have hones : ones = pack base count (fun _ => 1) := by simp [ones, base, pack, markers_eq]
  have hguard : guard = pack base count (fun _ => top) := by
    change ones <<< width = _
    rw [Nat.shiftLeft_eq, hones]
    simp only [top, pack, one_mul, sum_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hfit : ∀ j < count, f j < base := by
    intro j hj
    have h := ha j hj
    change a j < top at h
    unfold f
    omega
  have hsum : pack base count f + bad + ones = good + guard := by
    change good = pack base count a at hgood
    change bad = pack base count b at hbad
    rw [hbad, hones, hgood, hguard]
    simp only [pack, ← sum_add_distrib, ← add_mul]
    refine sum_congr rfl fun j hj => ?_
    have h := hb j (mem_range.mp hj)
    change b j < top at h
    congr 1
    unfold f
    omega
  have hdiff : good + guard - bad - ones = pack base count f := by
    rw [← hsum]
    omega
  change (((good + guard - bad - ones) &&& guard) == guard) = true at h
  have hEq := (beq_iff_eq.mp h : (good + guard - bad - ones) &&& guard = guard)
  rw [hdiff] at hEq
  have hgbit : guard.testBit ((width + 1) * i + width) = true := by
    rw [← digit_top_bit, hguard, pack_digit _ _ _ hbase (by omega) hi]
    exact Nat.testBit_two_pow_self
  have hfbit := congrArg (fun z : ℕ => z.testBit ((width + 1) * i + width)) hEq
  simp only [Nat.testBit_and, hgbit, Bool.and_true] at hfbit
  rw [← digit_top_bit, pack_digit _ _ _ hbase hfit hi] at hfbit
  have ht : top ≤ f i := le_of_not_gt fun hn => by
    rw [Nat.testBit_lt_two_pow hn] at hfbit
    contradiction
  unfold f at ht
  omega

theorem checkPackedRange_sound (width : ℕ) (rise : Bool) (x start stop : ℕ)
    (hfit : ∀ j, packedDigit (2^(width + 1)) x j < 2^width)
    (h : checkPackedRange width rise x start stop = true) {k : ℕ}
    (hk : start ≤ k) (hk' : k < stop) :
    if rise then packedDigit (2^(width + 1)) x k < packedDigit (2^(width + 1)) x (k + 1)
    else packedDigit (2^(width + 1)) x (k + 1) < packedDigit (2^(width + 1)) x k := by
  let base := 2^(width + 1)
  let a j := packedDigit base x (start + j)
  let b j := packedDigit base x ((start + 1) + j)
  have hlo : slice (width + 1) x start (stop - start) = pack base (stop - start) a := slice_eq _ _ _ _
  have hhi : slice (width + 1) x (start + 1) (stop - start) = pack base (stop - start) b := slice_eq _ _ _ _
  let i := k - start
  have hi : i < stop - start := by omega
  have hzero : start + i = k := by omega
  have hone : start + 1 + i = k + 1 := by omega
  cases rise
  · have ht := compare_sound width _ _ _ a b hlo hhi (fun j _ => hfit _) (fun j _ => hfit _)
        (by simpa only [checkPackedRange, Bool.false_eq_true, if_false] using h) hi
    simpa only [Bool.false_eq_true, if_false, a, b, base, hzero, hone] using ht
  · have ht := compare_sound width _ _ _ b a hhi hlo (fun j _ => hfit _) (fun j _ => hfit _)
        (by simpa only [checkPackedRange, if_true] using h) hi
    simpa only [if_true, a, b, base, hzero, hone] using ht

theorem totalDom_coeff_lt_pow {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) : (totalDomPoly G).coeff k < 2 ^ Fintype.card V := by
  classical
  rw [coeff_totalDomPoly, totalDomCoeff]
  rw [← card_univ, ← card_powerset, powerset_univ]
  apply card_lt_card
  rw [ssubset_iff_of_subset (filter_subset _ _)]
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨∅, mem_univ _, fun h => by simpa using ((mem_filter.mp h).2.1 v)⟩

/-- Check the three exact counts and the four strict comparison ranges. -/
def checkPackedRing (width packed lo first valley last hi a b c : ℕ) : Bool :=
  (slice (width + 1) packed first 1 == a &&
    slice (width + 1) packed valley 1 == b &&
    slice (width + 1) packed last 1 == c) &&
  (checkPackedRange width true packed lo first &&
    checkPackedRange width false packed first valley &&
    checkPackedRange width true packed valley last &&
    checkPackedRange width false packed last hi)

theorem checkPackedRing_sound (P : Polynomial ℕ) (width packed lo first valley last hi a b c : ℕ)
    (hlo : lo < first) (hf : first < valley) (hv : valley < last) (hl : last < hi)
    (hc : ∀ k, P.coeff k = packedDigit (2^(width + 1)) packed k)
    (hfit : ∀ k, P.coeff k < 2^width)
    (hs : ∀ k, 0 < P.coeff k ↔ lo ≤ k ∧ k ≤ hi)
    (h : checkPackedRing width packed lo first valley last hi a b c = true) :
    P.coeff first = a ∧ P.coeff valley = b ∧ P.coeff last = c ∧
      StrictBimodalOn P lo first valley last hi := by
  have hslice (k : ℕ) : slice (width + 1) packed k 1 = P.coeff k := by
    rw [slice_eq, sum_range_one, hc]
    simp
  simp only [checkPackedRing, hslice, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hfa, hvb⟩, hlc⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  have hd (k : ℕ) : packedDigit (2^(width + 1)) packed k < 2^width := hc k ▸ hfit k
  refine ⟨hfa, hvb, hlc, hs, hlo, hf, hv, hl, ?_, ?_, ?_, ?_⟩
  · intro k hk hk'
    simpa only [if_true, ← hc] using checkPackedRange_sound _ true _ _ _ hd h1 hk hk'
  · intro k hk hk'
    simpa only [Bool.false_eq_true, if_false, ← hc] using checkPackedRange_sound _ false _ _ _ hd h2 hk hk'
  · intro k hk hk'
    simpa only [if_true, ← hc] using checkPackedRange_sound _ true _ _ _ hd h3 hk hk'
  · intro k hk hk'
    simpa only [Bool.false_eq_true, if_false, ← hc] using checkPackedRange_sound _ false _ _ _ hd h4 hk hk'

#print axioms checkPackedRange_sound
#print axioms checkPackedRing_sound

end TotalDomination.RingTransfer
