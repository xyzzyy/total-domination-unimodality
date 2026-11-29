import TotalDomination
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

/-!
The finite cover count adapts the ordinary-domination degree criterion of
Evidence Press (DOI 10.5281/zenodo.24511988) from closed neighborhoods to
open neighborhoods for total domination.
-/

namespace TotalDomination

namespace NeighborhoodCover

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- A set covers a family if it meets every member. -/
def Covers (N : I → Finset V) (S : Finset V) : Prop :=
  ∀ i, ¬ Disjoint (N i) S

omit [Fintype V] [DecidableEq V] [Fintype I] in
private theorem covers_mono {N : I → Finset V} {S T : Finset V}
    (h : Covers N S) (hst : S ⊆ T) : Covers N T :=
  fun i hd => h i (hd.mono_right hst)

private def layer (V : Type*) [Fintype V] (k : ℕ) : Finset (Finset V) :=
  (univ : Finset V).powersetCard k

omit [DecidableEq V] in
private theorem mem_layer {k : ℕ} {S : Finset V} :
    S ∈ layer V k ↔ S.card = k := by
  simp [layer, mem_powersetCard]

private noncomputable def good (N : I → Finset V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact (layer V k).filter (Covers N)

private noncomputable def bad (N : I → Finset V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact (layer V k).filter (fun S => ¬ Covers N S)

/-- The number of size-k sets which cover the family. -/
noncomputable def count (N : I → Finset V) (k : ℕ) : ℕ := (good N k).card

private noncomputable def extensions (N : I → Finset V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x => x ∉ S ∧ Covers N (insert x S))

private noncomputable def pivotal (N : I → Finset V) (k : ℕ) : ℕ :=
  ∑ S ∈ bad N k, (extensions N S).card

omit [Fintype I] in
private theorem extensions_card_of_good {N : I → Finset V} {S : Finset V} (h : Covers N S) :
    (extensions N S).card = Fintype.card V - S.card := by
  classical
  have he : extensions N S = univ \ S := by
    ext x
    simp only [extensions, mem_filter, mem_univ, true_and, mem_sdiff]
    exact ⟨And.left, fun hx => ⟨hx, covers_mono h (subset_insert x S)⟩⟩
  rw [he, card_sdiff (subset_univ S), card_univ]

omit [Fintype I] in
/-- Count the improving single-vertex additions from either end. -/
theorem pivotal_identity (N : I → Finset V) (k : ℕ) :
    (k + 1) * count N (k + 1) = (Fintype.card V - k) * count N k + pivotal N k := by
  classical
  let r (S T : Finset V) : Prop := S ⊆ T
  have above (S : Finset V) (hs : S ∈ layer V k) :
      ((good N (k + 1)).bipartiteAbove r S).card = (extensions N S).card := by
    have hc := mem_layer.mp hs
    symm
    refine card_bij (fun x _ => insert x S) ?_ ?_ ?_
    · intro x hx
      have ⟨hn, hcov⟩ : x ∉ S ∧ Covers N (insert x S) := by simpa [extensions] using hx
      simp [r, good, mem_layer, hcov, subset_insert, card_insert_of_not_mem hn, hc]
    · intro x hx y hy he
      have hny : y ∉ S := (show y ∉ S ∧ Covers N (insert y S) by
        simpa [extensions] using hy).1
      have hnx : x ∉ S := (show x ∉ S ∧ Covers N (insert x S) by
        simpa [extensions] using hx).1
      change insert x S = insert y S at he
      have hm : x ∈ insert y S := he ▸ mem_insert_self x S
      exact (mem_insert.mp hm).resolve_right hnx
    · intro T ht
      have ⟨htg, hst⟩ := (mem_bipartiteAbove r).mp ht
      have ⟨htl, hcov⟩ := mem_filter.mp htg
      have hcard := mem_layer.mp htl
      have hdiff : (T \ S).card = 1 := by
        rw [card_sdiff hst, hcard, hc]
        omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
      have hmem : x ∈ T \ S := hx ▸ mem_singleton_self x
      have he : insert x S = T := by
        calc
          insert x S = {x} ∪ S := by ext y; simp
          _ = (T \ S) ∪ S := by rw [hx]
          _ = T := sdiff_union_of_subset hst
      exact ⟨x, by simp [extensions, (mem_sdiff.mp hmem).2, he, hcov], he⟩
  have below (T : Finset V) (ht : T ∈ good N (k + 1)) :
      ((layer V k).bipartiteBelow r T).card = k + 1 := by
    have hcard := mem_layer.mp (mem_filter.mp ht).1
    have he : (layer V k).bipartiteBelow r T = T.powersetCard k := by
      ext S
      simp only [r, mem_bipartiteBelow, mem_layer, mem_powersetCard, and_comm]
    rw [he, card_powersetCard, hcard, Nat.choose_succ_self_right]
  have hsplit :
      (∑ S ∈ layer V k, (extensions N S).card) =
        (∑ S ∈ good N k, (extensions N S).card) + pivotal N k := by
    rw [good, pivotal, bad, sum_filter_add_sum_filter_not]
  calc
    (k + 1) * count N (k + 1) = ∑ T ∈ good N (k + 1), ((layer V k).bipartiteBelow r T).card := by
      rw [sum_congr rfl below]
      simp [count, Nat.mul_comm]
    _ = ∑ S ∈ layer V k, ((good N (k + 1)).bipartiteAbove r S).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
    _ = ∑ S ∈ layer V k, (extensions N S).card := sum_congr rfl above
    _ = (Fintype.card V - k) * count N k + pivotal N k := by
      rw [hsplit]
      congr 1
      calc
        (∑ S ∈ good N k, (extensions N S).card) = ∑ _S ∈ good N k, (Fintype.card V - k) := by
          refine sum_congr rfl (fun S hs => ?_)
          obtain ⟨hsl, hcov⟩ := mem_filter.mp hs
          rw [extensions_card_of_good hcov, mem_layer.mp hsl]
        _ = _ := by simp [count, Nat.mul_comm]

omit [DecidableEq V] [Fintype I] in
private theorem bad_card_add_count (N : I → Finset V) (k : ℕ) :
    (bad N k).card + count N k = (Fintype.card V).choose k := by
  classical
  rw [add_comm, count, good, bad, filter_card_add_filter_neg_card_eq_card]
  simp [layer]

private theorem missed_eq (A : Finset V) (k : ℕ) :
    ((layer V k).filter (Disjoint A)).card = (Fintype.card V - A.card).choose k := by
  classical
  have he : (layer V k).filter (Disjoint A) = (univ \ A).powersetCard k := by
    ext S
    simp only [mem_filter, mem_layer, mem_powersetCard, disjoint_left,
      subset_iff, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hc, hd⟩
      exact ⟨fun x hx ha => hd ha hx, hc⟩
    · rintro ⟨hd, hc⟩
      exact ⟨hc, fun _ ha hx => hd hx ha⟩
  rw [he, card_powersetCard, card_sdiff (subset_univ A), card_univ]

/-- Each bad set and its repairs are charged to a missed member of the family. -/
theorem pivotal_add_bad_le (N : I → Finset V) (k : ℕ) :
    pivotal N k + (bad N k).card ≤
      ∑ i : I, ((N i).card + 1) * (Fintype.card V - (N i).card).choose k := by
  classical
  let w (S : Finset V) (i : I) : ℕ := if Disjoint (N i) S then (N i).card + 1 else 0
  have per_set (S : Finset V) (hs : S ∈ bad N k) :
      (extensions N S).card + 1 ≤ ∑ i : I, w S i := by
    have hbad := (mem_filter.mp hs).2
    obtain ⟨i, hi⟩ : ∃ i, Disjoint (N i) S := by
      simpa only [Covers, not_forall, not_not] using hbad
    have he : extensions N S ⊆ N i := by
      intro x hx
      have hcov : Covers N (insert x S) :=
        (show x ∉ S ∧ Covers N (insert x S) by simpa [extensions] using hx).2
      by_contra hx'
      apply hcov i
      rw [disjoint_left] at hi ⊢
      intro y hy hy'
      rcases mem_insert.mp hy' with rfl | hy'
      · exact hx' hy
      · exact hi hy hy'
    have hsingle : w S i ≤ ∑ j : I, w S j :=
      single_le_sum (fun j _ => Nat.zero_le (w S j)) (mem_univ i)
    exact (show (extensions N S).card + 1 ≤ w S i by
      simpa [w, hi] using Nat.add_le_add_right (card_le_card he) 1).trans hsingle
  calc
    pivotal N k + (bad N k).card = ∑ S ∈ bad N k, ((extensions N S).card + 1) := by
      simp [pivotal, sum_add_distrib]
    _ ≤ ∑ S ∈ bad N k, ∑ i : I, w S i := sum_le_sum per_set
    _ ≤ ∑ S ∈ layer V k, ∑ i : I, w S i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ i : I, ∑ S ∈ layer V k, w S i := sum_comm
    _ = _ := by
      refine sum_congr rfl (fun i _ => ?_)
      simp_rw [w, ← sum_filter]
      simp [missed_eq, Nat.mul_comm]

private theorem choose_double_le (n k : ℕ) (h : n + 1 ≤ 2 * k) :
    2 * n.choose k ≤ (n + 1).choose k := by
  have hh : (2 * n.choose k) * (n + 1) ≤ (n + 1).choose k * (n + 1) := calc
    _ = 2 * (n.choose k * (n + 1)) := by ac_rfl
    _ = (n + 1).choose k * (2 * (n + 1 - k)) := by
      rw [Nat.choose_mul_succ_eq]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hh (Nat.succ_pos n)

/-- At or above the central rank, avoiding b points costs a factor at least 2^b. -/
private theorem choose_avoid (n k b : ℕ) (hb : b ≤ n) (hk : n ≤ 2 * k) :
    2 ^ b * (n - b).choose k ≤ n.choose k := by
  induction b generalizing n with
  | zero => simp
  | succ b ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hb' : b ≤ n := by omega
      have hk' : n ≤ 2 * k := by omega
      have hs : n + 1 - (b + 1) = n - b := by omega
      rw [hs, pow_succ]
      calc
        _ = 2 * (2 ^ b * (n - b).choose k) := by ac_rfl
        _ ≤ 2 * n.choose k := Nat.mul_le_mul_left _ (ih n hb' hk')
        _ ≤ (n + 1).choose k := choose_double_le n k hk

/-- The weighted budget from the paper, over exact rationals. -/
noncomputable def budget (N : I → Finset V) : ℚ :=
  ∑ i : I, ((N i).card + 1 : ℚ) / 2 ^ (N i).card

/-- A sequence rises weakly to m and falls weakly from m. -/
def HasMode (d : ℕ → ℕ) (m : ℕ) : Prop :=
  MonotoneOn d (Set.Iic m) ∧ AntitoneOn d (Set.Ici m)

omit [Fintype I] in
/-- The count is nondecreasing up to the middle for any cover family. -/
theorem monotoneToMiddle (N : I → Finset V) :
    MonotoneOn (count N) (Set.Iic ((Fintype.card V + 1) / 2)) := by
  intro a _ b hb hab
  change b ≤ (Fintype.card V + 1) / 2 at hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    apply (ih (by omega)).trans
    have hid := pivotal_identity N b
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos b)
    rw [hid]
    exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)


/-- The missed-neighborhood budget guarantees unimodality with a central mode. -/
theorem cover_has_central_mode (N : I → Finset V) (h : budget N ≤ 1) :
    HasMode (count N) ((Fintype.card V + 1) / 2) := by
  classical
  let n := Fintype.card V
  have fall (k : ℕ) (hk : (n + 1) / 2 ≤ k) : count N (k + 1) ≤ count N k := by
    have hcentral : n ≤ 2 * k := by omega
    have hsum :
        (∑ i : I, ((N i).card + 1) * (n - (N i).card).choose k) ≤ n.choose k := by
      have hq (i : I) :
          ((N i).card + 1 : ℚ) * ((n - (N i).card).choose k : ℚ) ≤
            (((N i).card + 1 : ℚ) / 2 ^ (N i).card) * (n.choose k : ℚ) := by
        have hb : (N i).card ≤ n := by
          simpa [n] using (card_le_card (subset_univ (N i)))
        have hc := choose_avoid n k _ hb hcentral
        have hcq : (2 : ℚ) ^ (N i).card * ((n - (N i).card).choose k : ℚ) ≤ (n.choose k : ℚ) := by
          exact_mod_cast hc
        have hpos : 0 < (2 : ℚ) ^ (N i).card := pow_pos (by norm_num) _
        have hdiv : ((n - (N i).card).choose k : ℚ) ≤ (n.choose k : ℚ) / 2 ^ (N i).card :=
          (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hcq)
        have hnon : 0 ≤ ((N i).card + 1 : ℚ) := by positivity
        simpa [div_mul_eq_mul_div, mul_div_assoc] using mul_le_mul_of_nonneg_left hdiv hnon
      have bounds :
          (∑ i : I, ((N i).card + 1 : ℚ) * ((n - (N i).card).choose k : ℚ)) ≤
            (n.choose k : ℚ) := calc
        _ ≤ ∑ i : I, (((N i).card + 1 : ℚ) / 2 ^ (N i).card) * (n.choose k : ℚ) :=
          sum_le_sum (fun i _ => hq i)
        _ = budget N * (n.choose k : ℚ) := by rw [budget, sum_mul]
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h
            (show 0 ≤ (n.choose k : ℚ) by positivity)
      exact_mod_cast bounds
    have hbound := (pivotal_add_bad_le N k).trans hsum
    have hsplit : (bad N k).card + count N k = n.choose k := bad_card_add_count N k
    have hp : pivotal N k ≤ count N k := by omega
    have hid := pivotal_identity N k
    change (k + 1) * count N (k + 1) = (n - k) * count N k + pivotal N k at hid
    have hmul : (k + 1) * count N (k + 1) ≤ (k + 1) * count N k := calc
      _ = _ := hid
      _ ≤ (n - k) * count N k + count N k := Nat.add_le_add_left hp _
      _ = (n - k + 1) * count N k := by rw [add_mul, one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
  refine ⟨monotoneToMiddle N, ?_⟩
  intro a ha b hb hab
  have ha' : (n + 1) / 2 ≤ a := ha
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (fall b (ha'.trans hab)).trans (ih (ha'.trans hab))


/-- The rank-`k` sets that miss exactly the neighborhood at index `i`. -/
noncomputable def uniqueMisses (N : I → Finset V) (k : ℕ) (i : I) : Finset (Finset V) := by
  classical
  exact (layer V k).filter fun S =>
    Disjoint (N i) S ∧ ∀ j, j ≠ i → ¬ Disjoint (N j) S

private theorem mem_uniqueMisses {N : I → Finset V} {k : ℕ} {i : I} {S : Finset V} :
    S ∈ uniqueMisses N k i ↔
      S.card = k ∧ Disjoint (N i) S ∧ ∀ j, j ≠ i → ¬ Disjoint (N j) S := by
  classical
  simp only [uniqueMisses, mem_filter, mem_layer]

omit [Fintype I] in
/-- Every vertex of the unique missed neighborhood repairs the set. -/
private theorem extensions_eq_of_uniqueMiss {N : I → Finset V} {S : Finset V} {i : I}
    (hi : Disjoint (N i) S) (hother : ∀ j, j ≠ i → ¬ Disjoint (N j) S) :
    extensions N S = N i := by
  classical
  ext x
  simp only [extensions, mem_filter, mem_univ, true_and]
  constructor
  · intro ⟨hx, hc⟩
    by_contra hn
    apply hc i
    rw [disjoint_left] at hi ⊢
    intro y hy hys
    rcases mem_insert.mp hys with rfl | hys
    · exact hn hy
    · exact hi hy hys
  · intro hx
    refine ⟨fun hs => (disjoint_left.mp hi) hx hs, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact fun hd => (disjoint_left.mp hd) hx (mem_insert_self x S)
    · exact fun hd => hother j hj (hd.mono_right (subset_insert _ _))

/-- Sets that miss exactly one neighborhood give a lower bound for repairs. -/
theorem sum_uniqueMisses_le_pivotal (N : I → Finset V) (k : ℕ) :
    (∑ i : I, (N i).card * (uniqueMisses N k i).card) ≤ pivotal N k := by
  classical
  let w (S : Finset V) (i : I) := if S ∈ uniqueMisses N k i then (N i).card else 0
  have hsubset (i : I) : uniqueMisses N k i ⊆ bad N k := by
    intro S hS
    obtain ⟨hr, hi, _⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hr, fun hc => hc i hi⟩
  have hsingle (S : Finset V) :
      (∑ i : I, w S i) ≤ (extensions N S).card := by
    by_cases h : ∃ i, S ∈ uniqueMisses N k i
    · obtain ⟨i, hi⟩ := h
      have hmiss := (mem_filter.mp hi).2
      rw [sum_eq_single i]
      · simp [w, hi, extensions_eq_of_uniqueMiss hmiss.1 hmiss.2]
      · intro j _ hji
        have hj : S ∉ uniqueMisses N k j := fun hj =>
          hmiss.2 j hji (mem_filter.mp hj).2.1
        simp [w, hj]
      · simp
    · push_neg at h
      simp [w, h]
  calc
    _ = ∑ i : I, ∑ S ∈ bad N k, w S i := by
      apply sum_congr rfl
      intro i _
      rw [show (∑ S ∈ bad N k, w S i) =
        ∑ S ∈ (bad N k).filter (fun S => S ∈ uniqueMisses N k i), (N i).card by
          rw [sum_filter]]
      rw [filter_mem_eq_inter, inter_eq_right.mpr (hsubset i)]
      simp [Nat.mul_comm]
    _ = ∑ S ∈ bad N k, ∑ i : I, w S i := sum_comm
    _ ≤ pivotal N k := sum_le_sum (fun S _ => hsingle S)

/-- A union bound for the rank-`k` sets that miss only neighborhood `i`. -/
theorem choose_le_uniqueMisses_add_pairMisses [DecidableEq I] (N : I → Finset V) (k : ℕ) (i : I) :
    (Fintype.card V - (N i).card).choose k ≤ (uniqueMisses N k i).card +
      ∑ j ∈ (univ.erase i), (Fintype.card V - (N i ∪ N j).card).choose k := by
  classical
  let pair (j : I) := (layer V k).filter (Disjoint (N i ∪ N j))
  let others : Finset I := univ.erase i
  have hsub : (layer V k).filter (Disjoint (N i)) ⊆
      uniqueMisses N k i ∪ others.biUnion pair := by
    intro S hS
    obtain ⟨hk, hi⟩ := mem_filter.mp hS
    by_cases h : ∀ j, j ≠ i → ¬ Disjoint (N j) S
    · exact mem_union_left _ (mem_uniqueMisses.mpr ⟨mem_layer.mp hk, hi, h⟩)
    · push_neg at h
      obtain ⟨j, hji, hj⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩,
        mem_filter.mpr ⟨hk, disjoint_union_left.mpr ⟨hi, hj⟩⟩⟩)
  rw [← missed_eq]
  calc
    _ ≤ (uniqueMisses N k i ∪ others.biUnion pair).card := card_le_card hsub
    _ ≤ (uniqueMisses N k i).card + (others.biUnion pair).card := card_union_le _ _
    _ ≤ (uniqueMisses N k i).card + ∑ j ∈ others, (pair j).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ = _ := by simp only [pair, others, missed_eq]

omit [Fintype I] in
/-- Conditional on missing one neighborhood, missing another has a power-of-two cost. -/
theorem scaled_pairMiss_le (N : I → Finset V) (k : ℕ) (hk : Fintype.card V ≤ 2 * k)
    (i j : I) :
    2 ^ (N j \ N i).card * (Fintype.card V - (N i ∪ N j).card).choose k ≤
      (Fintype.card V - (N i).card).choose k := by
  classical
  have hcard : (N i ∪ N j).card = (N i).card + (N j \ N i).card := by
    calc
      (N i ∪ N j).card = (N j \ N i ∪ N i).card := by
        rw [sdiff_union_self_eq_union, union_comm]
      _ = (N j \ N i).card + (N i).card := card_union_of_disjoint sdiff_disjoint
      _ = _ := Nat.add_comm _ _
  have hle : (N i ∪ N j).card ≤ Fintype.card V := (N i ∪ N j).card_le_univ
  rw [hcard] at hle ⊢
  rw [← Nat.sub_sub]
  exact choose_avoid _ k _ (by omega) (by omega)

/-- The unique missed neighborhoods suffice to certify a rise past the middle. -/
theorem increase_after_middle_of_uniqueMisses (N : I → Finset V)
    (h : 2 * (Fintype.card V).choose ((Fintype.card V + 1) / 2) <
      ∑ i : I, (N i).card * (uniqueMisses N ((Fintype.card V + 1) / 2) i).card) :
    count N ((Fintype.card V + 1) / 2) < count N ((Fintype.card V + 1) / 2 + 1) := by
  let n := Fintype.card V
  let k := (n + 1) / 2
  have hk : k ≤ n := by omega
  have hp := h.trans_le (sum_uniqueMisses_le_pivotal N k)
  have hd : count N k ≤ n.choose k := by
    have he : (bad N k).card + count N k = n.choose k := bad_card_add_count N k
    omega
  have ht : 2 * count N k < pivotal N k := (Nat.mul_le_mul_left 2 hd).trans_lt hp
  have hs : k + 1 ≤ n - k + 2 := by omega
  have hm : (k + 1) * count N k < (k + 1) * count N (k + 1) := calc
    _ ≤ (n - k + 2) * count N k := Nat.mul_le_mul_right _ hs
    _ = (n - k) * count N k + 2 * count N k := Nat.add_mul _ _ _
    _ < (n - k) * count N k + pivotal N k := Nat.add_lt_add_left ht _
    _ = _ := (pivotal_identity N k).symm
  exact Nat.lt_of_mul_lt_mul_left hm

omit [Fintype I] [DecidableEq V] in
private theorem count_le_choose (N : I → Finset V) (k : ℕ) :
    count N k ≤ (Fintype.card V).choose k := by
  have h := bad_card_add_count N k
  omega

omit [Fintype I] [DecidableEq V] in
private theorem count_pos_of_le (N : I → Finset V) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V) (ha : 0 < count N a) : 0 < count N b := by
  classical
  obtain ⟨S, hS⟩ := card_pos.mp ha
  have ⟨hr, hcover⟩ := mem_filter.mp hS
  have hcard := mem_layer.mp hr
  obtain ⟨T, hST, _, hcardT⟩ :=
    exists_subsuperset_card_eq (subset_univ S) (hcard ▸ hab) (by simpa using hb)
  exact card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_layer.mpr hcardT, covers_mono hcover hST⟩⟩

omit [Fintype I] in
theorem cover_unimodal_of_card_le_five (N : I → Finset V) (hn : Fintype.card V ≤ 5) :
    ∃ m : ℕ, HasMode (count N) m := by
  let n := Fintype.card V
  let middle := (n + 1) / 2
  have hzero {r : ℕ} (hr : n < r) : count N r = 0 :=
    Nat.eq_zero_of_le_zero ((count_le_choose N r).trans (Nat.choose_eq_zero_of_lt hr).le)
  have noValley (i j l : ℕ) (hij : i < j) (hjl : j < l) :
      min (count N i) (count N l) ≤ count N j := by
    by_cases hmid : j ≤ middle
    · exact (min_le_left _ _).trans
        (monotoneToMiddle N (show i ≤ middle by omega) hmid hij.le)
    by_cases hl : l ≤ n
    · have hln : l = n := by omega
      have hlast : count N l ≤ 1 := by
        subst l
        exact (count_le_choose N n).trans (by simp [n])
      by_cases hi : 0 < count N i
      · exact (min_le_right _ _).trans (hlast.trans
          (count_pos_of_le N hij.le (by omega) hi))
      · have hz : count N i = 0 := by omega
        simp [hz]
    · simp [hzero (Nat.lt_of_not_ge hl)]
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (n + 1)) (count N)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  have hmax' (r : ℕ) : count N r ≤ count N m := by
    by_cases hr : r ≤ n
    · exact hmax r (mem_range.mpr (by omega))
    · simp [hzero (Nat.lt_of_not_ge hr)]
  refine ⟨m, ?_, ?_⟩
  · intro a ha b hb hab
    change b ≤ m at hb
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    rcases eq_or_lt_of_le hb with rfl | hbm
    · exact hmax' a
    simpa only [min_eq_left (hmax' a)] using noValley a b m hab hbm
  · intro a ha b hb hab
    change m ≤ a at ha
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    rcases eq_or_lt_of_le ha with rfl | hma
    · exact hmax' b
    simpa only [min_eq_right (hmax' b)] using noValley m a b hma hab

end NeighborhoodCover

open NeighborhoodCover

variable {V : Type*} [Fintype V]

def openNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  G.neighborFinset v

theorem totalDomCoeff_eq_coverCount (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    totalDomCoeff G k = NeighborhoodCover.count (openNeighborhood G) k := by
  classical
  unfold totalDomCoeff NeighborhoodCover.count NeighborhoodCover.good
  congr 1
  ext S
  simp only [mem_filter, mem_univ, true_and, NeighborhoodCover.mem_layer, Covers,
    disjoint_left, not_forall, _root_.not_imp, not_not, openNeighborhood, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨h, hk⟩ => ⟨hk, fun v => let ⟨u, hu, ha⟩ := h v; ⟨u, ha, hu⟩⟩,
    fun ⟨hk, h⟩ => ⟨fun v => let ⟨u, ha, hu⟩ := h v; ⟨u, hu, ha⟩, hk⟩⟩

private theorem weight_antitone (a b : ℕ) (hab : a ≤ b) :
    ((b : ℚ) + 1) / 2 ^ b ≤ ((a : ℚ) + 1) / 2 ^ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    apply le_trans _ ih
    have hp : 0 < (2 : ℚ) ^ b := by positivity
    rw [pow_succ]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_nonneg (show 0 ≤ (b : ℚ) by positivity) hp.le]

/-- The weighted open-neighborhood budget from the proof of Theorem C. -/
theorem totalDomPoly_has_central_mode_of_weighted_degrees (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h : (∑ v : V, ((G.degree v : ℚ) + 1) / 2 ^ G.degree v) ≤ 1) :
    HasMode (totalDomPoly G).coeff ((Fintype.card V + 1) / 2) := by
  classical
  simp only [show (totalDomPoly G).coeff = NeighborhoodCover.count (openNeighborhood G) from
    funext (fun k => (coeff_totalDomPoly G k).trans (totalDomCoeff_eq_coverCount G k))]
  apply cover_has_central_mode
  simpa only [budget, openNeighborhood, SimpleGraph.card_neighborFinset_eq_degree,
    Nat.cast_add, Nat.cast_one] using h

/-- A uniform degree lower bound that meets the open-neighborhood budget. -/
theorem totalDomPoly_has_central_mode_of_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hdeg : ∀ v, d ≤ G.degree v)
    (h : Fintype.card V * (d + 1) ≤ 2 ^ d) :
    HasMode (totalDomPoly G).coeff ((Fintype.card V + 1) / 2) := by
  apply totalDomPoly_has_central_mode_of_weighted_degrees
  calc
    _ ≤ ∑ _v : V, ((d : ℚ) + 1) / 2 ^ d :=
      sum_le_sum (fun v _ => weight_antitone _ _ (hdeg v))
    _ = (Fintype.card V : ℚ) * ((d : ℚ) + 1) / 2 ^ d := by
      simp [nsmul_eq_mul, mul_div_assoc]
    _ ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast h

/-- Coefficients up to the middle are nondecreasing for every finite graph. -/
theorem totalDomPoly_monotone_to_middle (G : SimpleGraph V) :
    MonotoneOn (totalDomPoly G).coeff (Set.Iic ((Fintype.card V + 1) / 2)) := by
  classical
  have he : (totalDomPoly G).coeff = NeighborhoodCover.count (openNeighborhood G) :=
    funext (fun k => (coeff_totalDomPoly G k).trans (totalDomCoeff_eq_coverCount G k))
  rw [he]
  exact NeighborhoodCover.monotoneToMiddle _

/-- Exclusion of total domination counterexamples on at most five vertices. -/
theorem totalDomPoly_unimodal_of_order_le_five (G : SimpleGraph V) (hn : Fintype.card V ≤ 5) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  classical
  have he : (totalDomPoly G).coeff = NeighborhoodCover.count (openNeighborhood G) :=
    funext (fun k => (coeff_totalDomPoly G k).trans (totalDomCoeff_eq_coverCount G k))
  rw [he]
  exact cover_unimodal_of_card_le_five _ hn

end TotalDomination

#print axioms TotalDomination.totalDomPoly_has_central_mode_of_weighted_degrees
#print axioms TotalDomination.totalDomPoly_has_central_mode_of_budget
#print axioms TotalDomination.totalDomPoly_monotone_to_middle

#print axioms TotalDomination.NeighborhoodCover.choose_le_uniqueMisses_add_pairMisses
#print axioms TotalDomination.NeighborhoodCover.scaled_pairMiss_le
#print axioms TotalDomination.NeighborhoodCover.increase_after_middle_of_uniqueMisses

#print axioms TotalDomination.totalDomPoly_unimodal_of_order_le_five
