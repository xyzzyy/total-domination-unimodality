import CentralModeBudget
import Mathlib.Tactic.IntervalCases
import Mathlib.Combinatorics.SetFamily.KruskalKatona

open Finset
open scoped FinsetFamily
open TotalDomination.NeighborhoodCover

namespace TotalDomination

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A singleton open neighborhood forces its vertex into every total dominating set. -/
noncomputable def forcedVertices : Finset V := by
  classical
  exact univ.filter (fun v => ∃ w, openNeighborhood G w = {v})

/-- Open neighborhoods that are disjoint from the forced vertices. -/
noncomputable def remainingNeighborhoods : Finset (Finset V) :=
  (univ.image (openNeighborhood G)).filter (Disjoint (forcedVertices G))

private theorem mem_forcedVertices {v : V} :
    v ∈ forcedVertices G ↔ ∃ w, openNeighborhood G w = {v} := by
  classical
  simp [forcedVertices]

private theorem mem_remainingNeighborhoods {A : Finset V} :
    A ∈ remainingNeighborhoods G ↔ (∃ w, openNeighborhood G w = A) ∧
      Disjoint (forcedVertices G) A := by
  simp [remainingNeighborhoods]

/-- At most one forbidden set remains per vertex outside the forced set. -/
theorem card_remainingNeighborhoods_le :
    (remainingNeighborhoods G).card ≤ Fintype.card V - (forcedVertices G).card := by
  let singletons := (forcedVertices G).image (fun v => ({v} : Finset V))
  have single_card : singletons.card = (forcedVertices G).card :=
    card_image_iff.mpr (fun _ _ _ _ h => singleton_inj.mp h)
  have hdisj : Disjoint singletons (remainingNeighborhoods G) := by
    rw [disjoint_left]
    intro A hsingle hremain
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hsingle
    exact disjoint_left.mp ((mem_remainingNeighborhoods G).mp hremain).2 hv
      (mem_singleton_self v)
  have hsub : singletons ∪ remainingNeighborhoods G ⊆ univ.image (openNeighborhood G) := by
    intro A hA
    rcases mem_union.mp hA with hsingle | hremain
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hsingle
      obtain ⟨w, hw⟩ := (mem_forcedVertices G).mp hv
      exact mem_image.mpr ⟨w, mem_univ w, hw⟩
    · exact mem_image.mpr
        (let ⟨w, hw⟩ := ((mem_remainingNeighborhoods G).mp hremain).1
         ⟨w, mem_univ w, hw⟩)
  have hc := (card_le_card hsub).trans (card_image_le (s := (univ : Finset V)))
  rw [card_union_of_disjoint hdisj, single_card, card_univ] at hc
  omega

theorem two_le_card_of_mem_remainingNeighborhoods
    (hG : ∀ v, ∃ w, G.Adj v w) {A : Finset V}
    (hA : A ∈ remainingNeighborhoods G) : 2 ≤ A.card := by
  obtain ⟨⟨v, rfl⟩, hd⟩ := (mem_remainingNeighborhoods G).mp hA
  obtain ⟨w, hw⟩ := hG v
  have hw' : w ∈ openNeighborhood G v := (G.mem_neighborFinset v w).mpr hw
  have hpos := card_pos.mpr ⟨w, hw'⟩
  by_contra! hlt
  obtain ⟨u, hu⟩ := card_eq_one.mp (show (openNeighborhood G v).card = 1 by omega)
  have hforced := (mem_forcedVertices G).mpr ⟨v, hu⟩
  exact (disjoint_left.mp hd) hforced (hu ▸ mem_singleton_self u)

private theorem dominates_complement_iff (T : Finset V) :
    (∀ v, ∃ w ∈ Tᶜ, G.Adj v w) ↔
      Disjoint (forcedVertices G) T ∧
      (∀ A ∈ remainingNeighborhoods G, ¬ A ⊆ T) := by
  have hdom (v : V) : (∃ w ∈ Tᶜ, G.Adj v w) ↔ ¬ openNeighborhood G v ⊆ T := by
    simp only [mem_compl, subset_iff, not_forall, _root_.not_imp]
    apply exists_congr
    intro w
    rw [openNeighborhood, G.mem_neighborFinset]
    exact ⟨fun ⟨hn, ha⟩ => ⟨ha, hn⟩, fun ⟨ha, hn⟩ => ⟨hn, ha⟩⟩
  simp only [hdom]
  constructor
  · intro h
    refine ⟨disjoint_left.mpr (fun v hv hvT => ?_), ?_⟩
    · obtain ⟨w, hw⟩ := (mem_forcedVertices G).mp hv
      apply h w
      simpa [hw] using hvT
    · intro A hA
      obtain ⟨w, rfl⟩ := ((mem_remainingNeighborhoods G).mp hA).1
      exact h w
  · rintro ⟨hF, hA⟩ v hsub
    have hd : Disjoint (forcedVertices G) (openNeighborhood G v) :=
      hF.mono_right hsub
    exact hA _ ((mem_remainingNeighborhoods G).mpr ⟨⟨v, rfl⟩, hd⟩) hsub

/-- The coefficient equals the number of complements that avoid the forbidden sets. -/
theorem coeff_eq_card_avoiding_neighborhoods (r : ℕ) (hr : r ≤ Fintype.card V) :
    (totalDomPoly G).coeff (Fintype.card V - r) =
      ((univ : Finset (Finset V)).filter fun T =>
        T.card = r ∧ Disjoint (forcedVertices G) T ∧
          ∀ A ∈ remainingNeighborhoods G, ¬ A ⊆ T).card := by
  classical
  rw [coeff_totalDomPoly, totalDomCoeff]
  let e : Finset V ≃ Finset V := ⟨compl, compl, compl_compl, compl_compl⟩
  apply card_equiv e
  intro S
  simp only [mem_filter, mem_univ, true_and]
  change ((∀ v, ∃ w ∈ S, G.Adj v w) ∧ S.card = Fintype.card V - r) ↔
    Sᶜ.card = r ∧ Disjoint (forcedVertices G) Sᶜ ∧
      ∀ A ∈ remainingNeighborhoods G, ¬ A ⊆ Sᶜ
  have hdom := dominates_complement_iff G Sᶜ
  rw [compl_compl] at hdom
  rw [hdom, and_comm, card_compl]
  have hs := S.card_le_univ
  exact and_congr_left (fun _ => by omega)

section AvoidingLayers

variable (U : Finset V) (B : Finset (Finset V))

/-- The subsets of a fixed ground set that contain none of the forbidden sets. -/
noncomputable def avoidingLayer (r : ℕ) : Finset (Finset V) := by
  classical
  exact (U.powersetCard r).filter fun T => ∀ A ∈ B, ¬ A ⊆ T

theorem mem_avoidingLayer {r : ℕ} {T : Finset V} :
    T ∈ avoidingLayer U B r ↔ T ⊆ U ∧ T.card = r ∧ ∀ A ∈ B, ¬ A ⊆ T := by
  simp [avoidingLayer, mem_powersetCard, and_assoc]

/-- Counting inclusions between adjacent ranks gives the downward rank bound. -/
theorem avoidingLayer_card_mul_le (r : ℕ) :
    (avoidingLayer U B (r + 1)).card * (r + 1) ≤
      (avoidingLayer U B r).card * (U.card - r) := by
  classical
  refine card_mul_le_card_mul' (· ⊆ ·) (fun T hT => ?_) (fun S hS => ?_)
  · obtain ⟨hTU, hTr, hTB⟩ := (mem_avoidingLayer U B).mp hT
    rw [← hTr, ← card_image_of_injOn T.erase_injOn]
    apply card_le_card
    intro S hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    have hsub := erase_subset x T
    exact (mem_bipartiteBelow (· ⊆ ·)).mpr ⟨(mem_avoidingLayer U B).mpr
      ⟨hsub.trans hTU, by rw [card_erase_of_mem hx, hTr]; omega,
        fun A hA ha => hTB A hA (ha.trans hsub)⟩, hsub⟩
  · obtain ⟨hSU, hSr, _⟩ := (mem_avoidingLayer U B).mp hS
    have hinj : Set.InjOn (fun x => insert x S) (↑(U \ S) : Set V) := by
      intro x hx y _ h
      exact (insert_inj (mem_sdiff.mp hx).2).mp h
    have hground : (U \ S).card = U.card - r := by rw [card_sdiff hSU, hSr]
    rw [← hground, ← card_image_of_injOn hinj]
    apply card_le_card
    intro T hT
    obtain ⟨hTL, hST⟩ := (mem_bipartiteAbove (· ⊆ ·)).mp hT
    obtain ⟨hTU, hTr, _⟩ := (mem_avoidingLayer U B).mp hTL
    have hST' : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hST, by
      intro he
      rw [he] at hSr
      omega⟩
    obtain ⟨x, hxS, hsub⟩ := Finset.ssubset_iff.mp hST'
    have hxT := hsub (mem_insert_self x S)
    have he := eq_of_subset_of_card_le hsub (by rw [card_insert_of_not_mem hxS, hSr, hTr])
    exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hTU hxT, hxS⟩, he⟩

theorem avoidingLayer_antitoneFrom :
    AntitoneOn (fun r => (avoidingLayer U B r).card) (Set.Ici (U.card / 2)) := by
  intro a ha b _ hab
  apply Nat.rel_of_forall_rel_succ_of_le_of_le (· ≥ ·) _ (Set.mem_Ici.mp ha) hab
  intro r hr
  have hq : U.card - r ≤ r + 1 := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  exact (avoidingLayer_card_mul_le U B r).trans (Nat.mul_le_mul_left _ hq)

private theorem avoidingLayer_card_of_lt_two (hB : ∀ A ∈ B, 2 ≤ A.card)
    {r : ℕ} (hr : r < 2) :
    (avoidingLayer U B r).card = U.card.choose r := by
  classical
  rw [avoidingLayer, filter_eq_self.mpr, card_powersetCard]
  intro T hT A hA hAT
  have hc := (card_le_card hAT).trans_eq (mem_powersetCard.mp hT).2
  exact (not_le_of_gt hr) ((hB A hA).trans hc)

private theorem choose_two_le_avoidingLayer_add (hB : ∀ A ∈ B, 2 ≤ A.card) :
    U.card.choose 2 ≤ (avoidingLayer U B 2).card + B.card := by
  classical
  have he : avoidingLayer U B 2 = U.powersetCard 2 \ B := by
    ext T
    simp only [mem_avoidingLayer, mem_sdiff, mem_powersetCard]
    constructor
    · rintro ⟨hTU, hTc, hTB⟩
      exact ⟨⟨hTU, hTc⟩, fun ht => hTB T ht Subset.rfl⟩
    · rintro ⟨⟨hTU, hTc⟩, hT⟩
      refine ⟨hTU, hTc, fun A hA hAT => ?_⟩
      have he := eq_of_subset_of_card_le hAT (hTc.symm ▸ hB A hA)
      exact hT (he ▸ hA)
  rw [he, ← card_powersetCard]
  exact card_le_card_sdiff_add_card

private theorem hasMode_of_adjacent {c : ℕ → ℕ} {m : ℕ}
    (hlo : ∀ r < m, c r ≤ c (r + 1)) (hhi : ∀ r ≥ m, c (r + 1) ≤ c r) :
    HasMode c m := by
  constructor
  · intro a _ b hb hab
    have hbm : b ≤ m := hb
    clear hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (hlo b (by omega))
  · intro a ha b _ hab
    exact Nat.rel_of_forall_rel_succ_of_le_of_le (· ≥ ·) hhi (Set.mem_Ici.mp ha) hab

/-- For ground sets of size at most seven, at most one forbidden set per point
suffices for unimodality when each forbidden set has at least two points. -/
theorem avoidingLayer_hasMode_of_card_le_seven (hU : U.card ≤ 7) (hBC : B.card ≤ U.card)
    (hB : ∀ A ∈ B, 2 ≤ A.card) :
    ∃ m, m ≤ U.card ∧ HasMode (fun r => (avoidingLayer U B r).card) m := by
  let c := fun r => (avoidingLayer U B r).card
  have h0 : c 0 = 1 := by simp [c, avoidingLayer_card_of_lt_two U B hB (by decide : 0 < 2)]
  have h1 : c 1 = U.card := by simp [c, avoidingLayer_card_of_lt_two U B hB (by decide : 1 < 2)]
  have hdown (r : ℕ) (hr : U.card / 2 ≤ r) : c (r + 1) ≤ c r :=
    avoidingLayer_antitoneFrom U B (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr (by omega)) (Nat.le_succ _)
  have hjunction (r : ℕ) (hrU : r + 1 ≤ U.card)
      (hlo : ∀ j < r, c j ≤ c (j + 1)) (hhi : U.card / 2 ≤ r + 1) :
      ∃ j, j ≤ U.card ∧ HasMode c j := by
    by_cases h : c r ≤ c (r + 1)
    · refine ⟨r + 1, hrU, hasMode_of_adjacent (fun j hj => ?_) (fun j hj => hdown j (by omega))⟩
      rcases eq_or_lt_of_le (show j ≤ r by omega) with rfl | hj
      · exact h
      · exact hlo _ hj
    · refine ⟨r, by omega, hasMode_of_adjacent hlo (fun j hj => ?_)⟩
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact le_of_not_ge h
      · exact hdown j (by omega)
  rcases Nat.eq_zero_or_pos U.card with hz | hp
  · exact ⟨0, by omega, hasMode_of_adjacent (fun _ h => by omega) (fun r _ => hdown r (by omega))⟩
  have h01 : c 0 ≤ c 1 := by omega
  have hlo1 : ∀ j < 1, c j ≤ c (j + 1) := fun j hj => by
    obtain rfl : j = 0 := by omega
    exact h01
  by_cases h3 : U.card ≤ 3
  · exact ⟨1, hp, hasMode_of_adjacent hlo1 (fun j hj => hdown j (by omega))⟩
  by_cases h4 : U.card = 4
  · exact hjunction 1 (by omega) hlo1 (by omega)
  have hc2 := choose_two_le_avoidingLayer_add U B hB
  have hchoose : 2 * U.card ≤ U.card.choose 2 := by
    have hq : U.card = 5 ∨ U.card = 6 ∨ U.card = 7 := by omega
    rcases hq with hq | hq | hq <;> rw [hq] <;> decide
  have h12 : c 1 ≤ c 2 := by dsimp [c] at *; omega
  exact hjunction 2 (by omega) (fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact h01
    · exact h12) (by omega)

private theorem exists_colex_segment_card {n k : ℕ} {A : Finset (Finset (Fin n))}
    (hA : Colex.IsInitSeg A k) {c : ℕ} (hc : c ≤ A.card) :
    ∃ C : Finset (Finset (Fin n)), C ⊆ A ∧ Colex.IsInitSeg C k ∧ C.card = c := by
  classical
  generalize he : A.card = d
  induction d generalizing A with
  | zero => exact ⟨A, Subset.rfl, hA, by omega⟩
  | succ d ih =>
    by_cases hs : A.card = c
    · exact ⟨A, Subset.rfl, hA, hs⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image A Colex.toColex
      (card_pos.mp (by omega : 0 < A.card))
    have ha : Colex.IsInitSeg (A.erase x) k := by
      refine ⟨hA.1.mono (by exact erase_subset x A), ?_⟩
      intro s t hs hts
      refine mem_erase.mpr ⟨?_, hA.2 (mem_of_mem_erase hs) hts⟩
      rintro rfl
      exact (not_le_of_gt hts.1) (hmax _ (mem_of_mem_erase hs))
    have hd : (A.erase x).card = d := by rw [card_erase_of_mem hx, he]; omega
    obtain ⟨C, hsub, hC, hc'⟩ := ih ha (by omega) hd
    exact ⟨C, hsub.trans (erase_subset _ _), hC, hc'⟩

private theorem colex_lt_of_prefix {n p : ℕ} {s t : Finset (Fin n)}
    (hs : ∀ x ∈ s, x.val < p) (ht : ∃ x ∈ t, p ≤ x.val) :
    Colex.toColex s < Colex.toColex t := by
  obtain ⟨x, hx, hp⟩ := ht
  exact Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
    ⟨x, hx, fun h => (not_le_of_gt (hs x h)) hp, fun y hy _ => (hs y hy).trans_le hp⟩

private theorem shadow_card_ge_of_prefix {n r : ℕ} (D : Finset (Fin n))
    (hD : D.card = 2 * r + 1) {C : Finset (Finset (Fin n))}
    (hC : C ⊆ D.powersetCard (r + 1)) : C.card ≤ (∂ C).card := by
  classical
  have hbound : C.card * (r + 1) ≤ (∂ C).card * (r + 1) := by
    refine card_mul_le_card_mul' (· ⊆ ·) (fun T hT => ?_) (fun S hS => ?_)
    · have hTr := (mem_powersetCard.mp (hC hT)).2
      rw [← hTr, ← card_image_of_injOn T.erase_injOn]
      apply card_le_card
      rintro A hA
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
      exact (mem_bipartiteBelow (· ⊆ ·)).mpr ⟨erase_mem_shadow hT hx, erase_subset _ _⟩
    · obtain ⟨T, hT, x, hx, rfl⟩ := mem_shadow_iff.mp hS
      obtain ⟨hTD, hTr⟩ := mem_powersetCard.mp (hC hT)
      have hSD : T.erase x ⊆ D := (erase_subset _ _).trans hTD
      have hSr : (T.erase x).card = r := by rw [card_erase_of_mem hx, hTr, Nat.add_sub_cancel]
      have hdiff : (D \ T.erase x).card = r + 1 := by rw [card_sdiff hSD, hD, hSr]; omega
      have hinj : Set.InjOn (fun y => insert y (T.erase x)) (↑(D \ T.erase x) : Set (Fin n)) := by
        intro y hy z _ h
        exact (insert_inj (mem_sdiff.mp hy).2).mp h
      rw [← hdiff, ← card_image_of_injOn hinj]
      apply card_le_card
      intro A hA
      obtain ⟨hAC, hSA⟩ := (mem_bipartiteAbove (· ⊆ ·)).mp hA
      obtain ⟨hAD, hAr⟩ := mem_powersetCard.mp (hC hAC)
      have hs : T.erase x ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hSA, by
        intro heq
        rw [heq, hAr] at hSr
        omega⟩
      obtain ⟨y, hy, hsub⟩ := Finset.ssubset_iff.mp hs
      have heq := eq_of_subset_of_card_le hsub (by rw [card_insert_of_not_mem hy, hSr, hAr])
      exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hAD (hsub (mem_insert_self _ _)), hy⟩, heq⟩
  exact Nat.le_of_mul_le_mul_right hbound (Nat.succ_pos _)

set_option maxHeartbeats 1000000 in
/-- A small lower rank forces the next rank to be no larger. -/
theorem avoidingLayer_next_le_of_small_rank {r : ℕ} (hr : 1 ≤ r)
    (hsmall : (avoidingLayer U B r).card ≤ (2 * r + 1).choose r) :
    (avoidingLayer U B (r + 1)).card ≤ (avoidingLayer U B r).card := by
  classical
  let q := 2 * r + 1
  let n := Fintype.card V + q + 1
  let emb : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb (by omega))
  let F (j : ℕ) := (avoidingLayer U B j).map (mapEmbedding emb).toEmbedding
  have hsized : (F (r + 1) : Set (Finset (Fin n))).Sized (r + 1) := by
    intro t ht
    obtain ⟨T, hT, rfl⟩ := mem_map.mp ht
    change (T.map emb).card = r + 1
    rw [card_map]
    exact ((mem_avoidingLayer U B).mp hT).2.1
  have hsub : ∂ (F (r + 1)) ⊆ F r := by
    intro t ht
    obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.mp ht
    obtain ⟨S, hS, rfl⟩ := mem_map.mp hs
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
    obtain ⟨hSU, hSc, hSkip⟩ := (mem_avoidingLayer U B).mp hS
    refine mem_map.mpr ⟨S.erase v, (mem_avoidingLayer U B).mpr ?_, map_erase emb S v⟩
    have hsub := erase_subset v S
    exact ⟨hsub.trans hSU, by rw [card_erase_of_mem hv, hSc, Nat.add_sub_cancel],
      fun A hA hA' => hSkip A hA (hA'.trans hsub)⟩
  let prefixEmb : Fin q ↪ Fin n := Fin.castLEEmb (by omega)
  let D := (univ : Finset (Fin q)).map prefixEmb
  have hD : D.card = q := by simp [D]
  have memD (x : Fin n) : x ∈ D ↔ x.val < q := by
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact y.isLt
    · intro hx
      exact mem_map.mpr ⟨⟨x.val, hx⟩, mem_univ _, Fin.ext rfl⟩
  let A := D.powersetCard (r + 1)
  have hA : Colex.IsInitSeg A (r + 1) := by
    refine ⟨Set.sized_powersetCard _ _, ?_⟩
    intro s t hs ht
    apply mem_powersetCard.mpr
    refine ⟨?_, ht.2⟩
    intro x hx
    by_contra hn
    have hlt := colex_lt_of_prefix
      (fun y hy => (memD y).mp ((mem_powersetCard.mp hs).1 hy))
      ⟨x, hx, Nat.le_of_not_gt (fun h => hn ((memD x).mpr h))⟩
    exact (not_le_of_gt ht.1) hlt.le
  have hcA : A.card = q.choose r := by
    rw [card_powersetCard, hD, ← Nat.choose_symm (show r ≤ q by omega),
      show q - r = r + 1 by omega]
  let c := (F r).card
  have hc : c ≤ A.card := by simpa only [hcA, c, F, card_map] using hsmall
  have hshadow : (∂ (F (r + 1))).card ≤ c := card_le_card hsub
  have heqDec : (fun a b : Fin n =>
      @LinearOrder.toDecidableEq (Fin n) (@Fin.instLinearOrder n) a b) =
      instDecidableEqFin n := Subsingleton.elim _ _
  by_contra! hnext
  have hnxt : c + 1 ≤ (F (r + 1)).card := by simpa [c, F] using hnext
  by_cases hlt : c + 1 ≤ A.card
  · obtain ⟨C, hCA, hC, hcC⟩ := exists_colex_segment_card hA hlt
    have hCsmall : C.card ≤ (F (r + 1)).card := hcC.symm ▸ hnxt
    have hkk := kruskal_katona hsized hCsmall hC
    rw [heqDec] at hkk
    have h1 := (shadow_card_ge_of_prefix D hD hCA).trans (hkk.trans hshadow)
    omega
  have hca : c = A.card := by omega
  let outside := (univ : Finset (Fin (n))).powersetCard (r + 1) \ A
  have hnot : ¬ F (r + 1) ⊆ A := fun h => by have := card_le_card h; omega
  classical
  have hex : outside.Nonempty := by
    rw [subset_iff, not_forall] at hnot
    obtain ⟨T, hT⟩ := hnot
    rw [_root_.not_imp] at hT
    exact ⟨T, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hsized hT.1⟩, hT.2⟩⟩
  obtain ⟨t, ht, htmin⟩ := exists_min_image outside Colex.toColex hex
  obtain ⟨htRank, hta⟩ := mem_sdiff.mp ht
  have htr := (mem_powersetCard.mp htRank).2
  let C := insert t A
  have hC : Colex.IsInitSeg C (r + 1) := by
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact htr
      · exact hA.1 hx
    · intro s v hs hv
      rcases mem_insert.mp hs with rfl | hs
      · by_cases h : v ∈ A
        · exact mem_insert_of_mem h
        · exact ((not_le_of_gt hv.1) (htmin v (mem_sdiff.mpr
            ⟨mem_powersetCard.mpr ⟨subset_univ _, hv.2⟩, h⟩))).elim
      · exact mem_insert_of_mem (hA.2 hs hv)
  have hCard : C.card = c + 1 := by rw [card_insert_of_not_mem hta, hca]
  have hbelow : D.powersetCard r ⊆ ∂ C := by
    intro s hs
    obtain ⟨hsD, hsr⟩ := mem_powersetCard.mp hs
    obtain ⟨T, hsT, hTD, hTr⟩ := exists_subsuperset_card_eq hsD (by omega : s.card ≤ r + 1)
      (by rw [hD]; omega)
    exact mem_shadow_iff_exists_mem_card_add_one.mpr
      ⟨T, mem_insert_of_mem (mem_powersetCard.mpr ⟨hTD, hTr⟩), hsT, hTr.trans (by rw [hsr])⟩
  have htOutside : ¬ t ⊆ D := fun h => hta (mem_powersetCard.mpr ⟨h, htr⟩)
  obtain ⟨x, hx, hxD⟩ := not_subset.mp htOutside
  have hNonempty : (t.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx, htr]; omega)
  obtain ⟨y, hy⟩ := hNonempty
  have hextra : t.erase y ∈ ∂ C := erase_mem_shadow (mem_insert_self _ _) (mem_of_mem_erase hy)
  have hnmem : t.erase y ∉ D.powersetCard r := fun h =>
    hxD ((mem_powersetCard.mp h).1 (mem_erase.mpr ⟨(mem_erase.mp hy).1.symm, hx⟩))
  have hCsmall : C.card ≤ (F (r + 1)).card := hCard.symm ▸ hnxt
  have hkk := kruskal_katona hsized hCsmall hC
  rw [heqDec] at hkk
  have hincl := (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hbelow, fun he => hnmem (he ▸ hextra)⟩)).trans_le
    (hkk.trans hshadow)
  rw [card_powersetCard, hD, ← hcA, ← hca] at hincl
  exact (lt_irrefl _ hincl)

theorem avoidingLayer_hasMode_of_card_le_nine (hu : U.card ≤ 9)
    (hBC : B.card ≤ U.card) (hB : ∀ A ∈ B, 2 ≤ A.card) :
    ∃ m, m ≤ U.card ∧ HasMode (fun r => (avoidingLayer U B r).card) m := by
  by_cases hU : U.card ≤ 7
  · exact avoidingLayer_hasMode_of_card_le_seven U B hU hBC hB
  let c := fun r => (avoidingLayer U B r).card
  have hchoose : 2 * U.card ≤ U.card.choose 2 := by
    have hq : U.card = 8 ∨ U.card = 9 := by omega
    rcases hq with hq | hq <;> rw [hq] <;> decide
  have h01 : c 0 ≤ c 1 := by
    dsimp [c]
    rw [avoidingLayer_card_of_lt_two U B hB (by decide : 0 < 2),
      avoidingLayer_card_of_lt_two U B hB (by decide : 1 < 2)]
    simpa using (show 1 ≤ U.card by omega)
  have h12 : c 1 ≤ c 2 := by
    have hc2 := choose_two_le_avoidingLayer_add U B hB
    dsimp [c]
    rw [avoidingLayer_card_of_lt_two U B hB (by decide : 1 < 2), Nat.choose_one_right]
    omega
  have hlow : ∀ j < 2, c j ≤ c (j + 1) := by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact h01
    · exact h12
  have hdown (r : ℕ) (hr : 4 ≤ r) : c (r + 1) ≤ c r :=
    avoidingLayer_antitoneFrom U B (Set.mem_Ici.mpr (by omega))
      (Set.mem_Ici.mpr (by omega)) (Nat.le_succ _)
  by_cases h23 : c 2 ≤ c 3
  · have hlo3 : ∀ j < 3, c j ≤ c (j + 1) := fun j hj => by
      rcases eq_or_lt_of_le (show j ≤ 2 by omega) with rfl | hj
      · exact h23
      · exact hlow _ hj
    by_cases h34 : c 3 ≤ c 4
    · refine ⟨4, by omega, hasMode_of_adjacent (fun j hj => ?_) hdown⟩
      rcases eq_or_lt_of_le (show j ≤ 3 by omega) with rfl | hj
      · exact h34
      · exact hlo3 _ hj
    · refine ⟨3, by omega, hasMode_of_adjacent hlo3 (fun j hj => ?_)⟩
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact le_of_not_ge h34
      · exact hdown _ hj
  · have hc2 : c 2 ≤ 36 := by
      have hbase : c 2 ≤ U.card.choose 2 :=
        (card_filter_le _ _).trans_eq (card_powersetCard _ _)
      have hq : U.card = 8 ∨ U.card = 9 := by omega
      rcases hq with hq | hq <;> rw [hq] at hbase <;> exact hbase.trans (by decide)
    have h43 := avoidingLayer_next_le_of_small_rank U B (r := 3) (by decide)
      (by change c 3 ≤ 35; omega)
    refine ⟨2, by omega, hasMode_of_adjacent hlow (fun j hj => ?_)⟩
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact le_of_not_ge h23
    · rcases eq_or_lt_of_le (show 3 ≤ j by omega) with rfl | hj'
      · exact h43
      · exact hdown _ hj'

/-- With ten available vertices, the third rank has at least as many sets as the second. -/
private theorem avoidingLayer_two_le_three_of_ten (hU : U.card = 10)
    (hBC : B.card ≤ U.card) (hB : ∀ A ∈ B, 2 ≤ A.card)
    (hBU : ∀ A ∈ B, A ⊆ U) :
    (avoidingLayer U B 2).card ≤ (avoidingLayer U B 3).card := by
  classical
  let E := B.filter (fun A => A.card = 2)
  have hEC : E ⊆ U.powersetCard 2 := by
    intro A hA
    obtain ⟨hB, hc⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨hBU _ hB, hc⟩
  have ht : avoidingLayer U B 2 = U.powersetCard 2 \ E := by
    ext T
    simp only [mem_sdiff, mem_avoidingLayer, mem_powersetCard, E, mem_filter]
    refine ⟨fun ⟨hU, hc, hT⟩ => ⟨⟨hU, hc⟩, fun h => hT T h.1 Subset.rfl⟩, ?_⟩
    rintro ⟨⟨hU, hc⟩, hT⟩
    refine ⟨hU, hc, fun A hA hsub => ?_⟩
    have he : A = T := eq_of_subset_of_card_le hsub (hc.symm ▸ hB A hA)
    subst A
    exact hT ⟨hA, hc⟩
  have hc2 : (avoidingLayer U B 2).card = 45 - E.card := by
    rw [ht, card_sdiff hEC, card_powersetCard, hU]
    rfl
  let contains (A : Finset V) := (U.powersetCard 3).filter (fun T => A ⊆ T)
  have hcover : U.powersetCard 3 ⊆ avoidingLayer U B 3 ∪ B.biUnion contains := by
    intro T hT
    obtain ⟨hTU, hTc⟩ := mem_powersetCard.mp hT
    by_cases h : ∀ A ∈ B, ¬ A ⊆ T
    · exact mem_union_left _ ((mem_avoidingLayer U B).mpr ⟨hTU, hTc, h⟩)
    · push_neg at h
      obtain ⟨A, hA, hAT⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨hT, hAT⟩⟩)
  have hper (A : Finset V) (hA : A ∈ B) :
      (contains A).card ≤ if A ∈ E then 8 else 1 := by
    split_ifs with hE
    · have h2 := (mem_filter.mp hE).2
      change A.card = 2 at h2
      have hsub : contains A ⊆ (U \ A).image (fun x => insert x A) := by
        intro T hT
        obtain ⟨hTl, hAT⟩ := mem_filter.mp hT
        obtain ⟨hTU, hTc⟩ := mem_powersetCard.mp hTl
        have hstrict : A ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hAT, by
          rintro rfl
          omega⟩
        obtain ⟨x, hx, hxT⟩ := Finset.ssubset_iff.mp hstrict
        have heq := eq_of_subset_of_card_le hxT (by rw [card_insert_of_not_mem hx, h2, hTc])
        exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hTU (hxT (mem_insert_self _ _)), hx⟩, heq⟩
      refine (card_le_card hsub).trans (card_image_le.trans ?_)
      rw [card_sdiff (hBU _ hA), hU, h2]
    · have h3 : 3 ≤ A.card := by
        have hn : A.card ≠ 2 := fun h => hE (mem_filter.mpr ⟨hA, h⟩)
        have := hB A hA
        omega
      have hsub : contains A ⊆ {A} := by
        intro T hT
        obtain ⟨hTl, hAT⟩ := mem_filter.mp hT
        have hTc := (mem_powersetCard.mp hTl).2
        exact mem_singleton.mpr (eq_of_subset_of_card_le hAT (hTc.symm ▸ h3)).symm
      exact (card_le_card hsub).trans_eq (card_singleton _)
  have hsum : (∑ A ∈ B, (contains A).card) ≤ 8 * E.card + (B \ E).card := calc
    _ ≤ ∑ A ∈ B, if A ∈ E then 8 else 1 := sum_le_sum hper
    _ = _ := by
      have hEB : E ⊆ B := filter_subset _ _
      have he : B.filter (fun A => A ∉ E) = B \ E := by ext; simp
      rw [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hEB, he]
      simp [smul_eq_mul, Nat.mul_comm]
  have hc3 := (card_le_card hcover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans hsum) _))
  have hEB : E ⊆ B := filter_subset _ _
  have hE := card_le_card hEB
  have hd : (B \ E).card = B.card - E.card := card_sdiff hEB
  rw [card_powersetCard, hU, hd] at hc3
  have hc : Nat.choose 10 3 = 120 := by decide
  rw [hc] at hc3
  rw [hc2]
  omega

theorem avoidingLayer_hasMode_of_card_le_ten (hU : U.card ≤ 10) (hBC : B.card ≤ U.card)
    (hB : ∀ A ∈ B, 2 ≤ A.card) (hBU : ∀ A ∈ B, A ⊆ U) :
    ∃ m, m ≤ U.card ∧ HasMode (fun r => (avoidingLayer U B r).card) m := by
  by_cases h : U.card ≤ 9
  · exact avoidingLayer_hasMode_of_card_le_nine U B h hBC hB
  have h10 : U.card = 10 := by omega
  let c := fun r => (avoidingLayer U B r).card
  have h01 : c 0 ≤ c 1 := by
    simp [c, avoidingLayer_card_of_lt_two U B hB (by decide : 0 < 2),
      avoidingLayer_card_of_lt_two U B hB (by decide : 1 < 2), h10]
  have h12 : c 1 ≤ c 2 := by
    have hc2 := choose_two_le_avoidingLayer_add U B hB
    rw [h10] at hc2 hBC
    have hc : Nat.choose 10 2 = 45 := by decide
    rw [hc] at hc2
    simp [c, avoidingLayer_card_of_lt_two U B hB (by decide : 1 < 2), h10]
    omega
  have h23 : c 2 ≤ c 3 := avoidingLayer_two_le_three_of_ten U B h10 hBC hB hBU
  have hlo : ∀ j < 3, c j ≤ c (j + 1) := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
  have hdown (j : ℕ) (hj : 5 ≤ j) : c (j + 1) ≤ c j :=
    avoidingLayer_antitoneFrom U B (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
      (Nat.le_succ _)
  by_cases h34 : c 3 ≤ c 4
  · have hlo4 : ∀ j < 4, c j ≤ c (j + 1) := by
      intro j hj
      rcases eq_or_lt_of_le (show j ≤ 3 by omega) with rfl | hj'
      · exact h34
      · exact hlo _ hj'
    by_cases h45 : c 4 ≤ c 5
    · refine ⟨5, by omega, hasMode_of_adjacent (fun j hj => ?_) hdown⟩
      rcases eq_or_lt_of_le (show j ≤ 4 by omega) with rfl | hj'
      · exact h45
      · exact hlo4 _ hj'
    · refine ⟨4, by omega, hasMode_of_adjacent hlo4 (fun j hj => ?_)⟩
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact le_of_not_ge h45
      · exact hdown _ hj'
  · have h4 : c 4 ≤ (2 * 4 + 1).choose 4 := by
      have h3 : c 3 ≤ U.card.choose 3 := (card_filter_le _ _).trans_eq (card_powersetCard _ _)
      rw [h10] at h3
      have hc : Nat.choose 10 3 ≤ (2 * 4 + 1).choose 4 := by decide
      exact (le_of_not_ge h34).trans (h3.trans hc)
    have h45 := avoidingLayer_next_le_of_small_rank U B (r := 4) (by decide) h4
    refine ⟨3, by omega, hasMode_of_adjacent hlo (fun j hj => ?_)⟩
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact le_of_not_ge h34
    · rcases eq_or_lt_of_le (show 4 ≤ j by omega) with rfl | hj''
      · exact h45
      · exact hdown _ hj''

omit [Fintype V] in
private theorem upwardLayer_card_le (W : Finset V) (P : Finset V → Prop) [DecidablePred P]
    (hP : ∀ {S T}, S ⊆ T → P S → P T) (k : ℕ) (hk : 2 * k + 1 ≤ W.card) :
    ((W.powersetCard k).filter P).card ≤ ((W.powersetCard (k + 1)).filter P).card := by
  classical
  let L (j : ℕ) := (W.powersetCard j).filter P
  have hb : (L k).card * (W.card - k) ≤ (L (k + 1)).card * (k + 1) := by
    refine card_mul_le_card_mul' (fun T S : Finset V => S ⊆ T) (fun S hS => ?_) (fun T hT => ?_)
    · obtain ⟨⟨hSW, hSk⟩, hSP⟩ := mem_filter.mp hS |>.imp_left mem_powersetCard.mp
      have hinj : Set.InjOn (fun x => insert x S) (↑(W \ S) : Set V) := by
        intro x hx y _ h
        exact (insert_inj (mem_sdiff.mp hx).2).mp h
      rw [← show (W \ S).card = W.card - k by rw [card_sdiff hSW, hSk],
        ← card_image_of_injOn hinj]
      apply card_le_card
      intro T hT
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
      have hsub : S ⊆ insert x S := subset_insert _ _
      have hx' := mem_sdiff.mp hx
      exact (mem_bipartiteBelow _).mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hx'.1 hSW, by rw [card_insert_of_not_mem hx'.2, hSk]⟩,
          hP hsub hSP⟩, hsub⟩
    · obtain ⟨⟨_, hTk⟩, _⟩ := mem_filter.mp hT |>.imp_left mem_powersetCard.mp
      refine (card_le_card ?_).trans ((card_image_le (s := T) (f := T.erase)).trans_eq hTk)
      intro S hS
      obtain ⟨hSL, hST⟩ := (mem_bipartiteAbove _).mp hS
      have hSk := (mem_powersetCard.mp (mem_filter.mp hSL).1).2
      have hstrict : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hST, by
        intro he
        rw [he, hTk] at hSk
        omega⟩
      obtain ⟨x, hx, hsub⟩ := Finset.ssubset_iff.mp hstrict
      have heq := eq_of_subset_of_card_le hsub (by rw [card_insert_of_not_mem hx, hSk, hTk])
      exact mem_image.mpr ⟨x, hsub (mem_insert_self _ _), by rw [← heq]; simp [hx]⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  exact (Nat.mul_le_mul_left _ (show k + 1 ≤ W.card - k by omega)).trans hb

/-- Number of sets of rank `r` in a ground set of size `q` containing a fixed `d`-set. -/
def containingRankCount (q r d : ℕ) : ℕ :=
  if d ≤ r then (q - d).choose (r - d) else 0

omit [Fintype V] in
private theorem card_bad_rankContaining (U A : Finset V) (hAU : A ⊆ U) (r : ℕ)
    (hr : A.card ≤ r) (P : Finset V → Prop) [DecidablePred P] :
    ((U.powersetCard r).filter (fun T => A ⊆ T ∧ P T)).card =
      (((U \ A).powersetCard (r - A.card)).filter (fun S => P (A ∪ S))).card := by
  classical
  refine card_bij (fun T _ => T \ A) (fun T hT => ?_) (fun T hT S hS h => ?_)
    (fun S hS => ?_)
  · obtain ⟨⟨hTU, hTc⟩, hAT, hTP⟩ := (mem_filter.mp hT).imp_left mem_powersetCard.mp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(fun _ hx => mem_sdiff.mpr ⟨hTU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩), by
      rw [card_sdiff hAT, hTc]⟩, (union_sdiff_of_subset hAT).symm ▸ hTP⟩
  · have hAT := (mem_filter.mp hT).2.1
    have hAS := (mem_filter.mp hS).2.1
    change T \ A = S \ A at h
    rw [← union_sdiff_of_subset hAT, ← union_sdiff_of_subset hAS, h]
  · obtain ⟨⟨hSU, hSc⟩, hSP⟩ := (mem_filter.mp hS).imp_left mem_powersetCard.mp
    have hd : Disjoint A S := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hSU hy)).2 hx
    refine ⟨A ∪ S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, subset_union_left, hSP⟩, ?_⟩
    · exact union_subset hAU (hSU.trans sdiff_subset)
    · rw [card_union_of_disjoint hd, hSc]
      omega
    · ext x
      simp only [mem_sdiff, mem_union, or_and_right, and_not_self, false_or]
      exact and_iff_left_of_imp (fun hx => (mem_sdiff.mp (hSU hx)).2)

omit [Fintype V] in
private theorem card_rankContaining (U A : Finset V) (hAU : A ⊆ U) (r : ℕ) :
    ((U.powersetCard r).filter (A ⊆ ·)).card = containingRankCount U.card r A.card := by
  classical
  by_cases hr : A.card ≤ r
  · simpa [containingRankCount, hr, card_sdiff hAU] using
      card_bad_rankContaining U A hAU r hr (fun _ => True)
  · rw [containingRankCount, if_neg hr, card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro T hT
    apply hr
    exact (card_le_card (mem_filter.mp hT).2).trans_eq (mem_powersetCard.mp (mem_filter.mp hT).1).2

private theorem avoidingLayer_insert_partition (U B : Finset V) (F : Finset (Finset V))
    (hBU : B ⊆ U) (j : ℕ) :
    (avoidingLayer U F j).card +
      ((U.powersetCard j).filter (fun T => B ⊆ T ∧ ∃ A ∈ F, A ⊆ T)).card =
      (avoidingLayer U (insert B F) j).card + containingRankCount U.card j B.card := by
  classical
  let P (T : Finset V) := ∃ A ∈ F, A ⊆ T
  let bad (j : ℕ) := ((U.powersetCard j).filter (fun T => B ⊆ T ∧ P T)).card
  change (avoidingLayer U F j).card + bad j = _
  have hl : avoidingLayer U (insert B F) j ⊆ avoidingLayer U F j := by
    intro T hT
    simp only [mem_avoidingLayer, mem_insert, forall_eq_or_imp, and_assoc] at hT ⊢
    exact ⟨hT.1, hT.2.1, hT.2.2.2⟩
  have ht : ((U.powersetCard j).filter (fun T => B ⊆ T ∧ P T)) ⊆
      (U.powersetCard j).filter (B ⊆ ·) := fun T hT =>
    mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.1⟩
  have he : avoidingLayer U F j \ avoidingLayer U (insert B F) j =
      (U.powersetCard j).filter (B ⊆ ·) \ ((U.powersetCard j).filter (fun T => B ⊆ T ∧ P T)) := by
    ext T
    simp only [mem_sdiff, mem_avoidingLayer, mem_filter, mem_powersetCard,
      mem_insert, forall_eq_or_imp, P]
    constructor
    · rintro ⟨⟨hTU, hTc, hF⟩, hn⟩
      have hBT : B ⊆ T := by
        by_contra h
        exact hn ⟨hTU, hTc, h, hF⟩
      exact ⟨⟨⟨hTU, hTc⟩, hBT⟩, fun ht =>
        let ⟨A, hAF, hAT⟩ := ht.2.2
        hF A hAF hAT⟩
    · rintro ⟨⟨⟨hTU, hTc⟩, hBT⟩, hn⟩
      exact ⟨⟨hTU, hTc, fun A hAF hAT => hn ⟨⟨hTU, hTc⟩, hBT, A, hAF, hAT⟩⟩,
        fun ht => ht.2.2.1 hBT⟩
  have hleft := card_sdiff_add_card_eq_card hl
  have hright := card_sdiff_add_card_eq_card ht
  rw [← he, card_rankContaining U B hBU j] at hright
  change _ + bad j = _ at hright
  omega

private theorem avoidingLayer_insert_increment (U B : Finset V) (F : Finset (Finset V))
    (hBU : B ⊆ U) (r : ℕ) (hr : 2 * r + 1 ≤ U.card) :
    ((avoidingLayer U (insert B F) (r + 1)).card : ℤ) - (avoidingLayer U (insert B F) r).card ≥
      ((avoidingLayer U F (r + 1)).card : ℤ) - (avoidingLayer U F r).card -
        ((containingRankCount U.card (r + 1) B.card : ℤ) - containingRankCount U.card r B.card) := by
  classical
  let P (T : Finset V) := ∃ A ∈ F, A ⊆ T
  let bad (j : ℕ) := ((U.powersetCard j).filter (fun T => B ⊆ T ∧ P T)).card
  have hpart := avoidingLayer_insert_partition U B F hBU
  have hmono : bad r ≤ bad (r + 1) := by
    by_cases hb : B.card ≤ r
    · simp only [bad, card_bad_rankContaining U B hBU _ hb,
        card_bad_rankContaining U B hBU _ (show B.card ≤ r + 1 by omega)]
      rw [show r + 1 - B.card = r - B.card + 1 by omega]
      apply upwardLayer_card_le
      · rintro S T hST ⟨A, hAF, hA⟩
        exact ⟨A, hAF, hA.trans (union_subset_union Subset.rfl hST)⟩
      · rw [card_sdiff hBU]
        omega
    · have hb0 : bad r = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_not_mem.mpr
        intro T hT
        apply hb
        exact (card_le_card (mem_filter.mp hT).2.1).trans_eq
          (mem_powersetCard.mp (mem_filter.mp hT).1).2
      simp [hb0]
  have hlow := hpart r
  have hhigh := hpart (r + 1)
  change _ + bad r = _ at hlow
  change _ + bad (r + 1) = _ at hhigh
  omega

/-- Bound an adjacent-rank difference by adding one forbidden set at a time. -/
theorem avoidingLayer_increment_bound (U : Finset V) (B : Finset (Finset V))
    (hBU : ∀ A ∈ B, A ⊆ U) (r : ℕ) (hr : 2 * r + 1 ≤ U.card) :
    ((avoidingLayer U B (r + 1)).card : ℤ) - (avoidingLayer U B r).card ≥
      (U.card.choose (r + 1) : ℤ) - U.card.choose r -
        ∑ A ∈ B, ((containingRankCount U.card (r + 1) A.card : ℤ) -
          containingRankCount U.card r A.card) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [avoidingLayer]
  | @insert A B hA ih =>
    rw [sum_insert hA]
    have hstep := avoidingLayer_insert_increment U A B (hBU A (mem_insert_self _ _)) r hr
    have hrec := ih (fun T hT => hBU T (mem_insert_of_mem hT))
    omega

omit [Fintype V] in
private theorem card_biUnion_lower {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (X : ι → Finset V) (L : ℕ)
    (hL : ∀ A ∈ D, L ≤ (X A).card)
    (hI : ∀ A ∈ D, ∀ C ∈ D, A ≠ C → ((X A) ∩ (X C)).card ≤ 1) :
    D.card * L ≤ (D.biUnion X).card + D.card.choose 2 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert A D hA ih =>
    rw [card_insert_of_not_mem hA, biUnion_insert, Nat.choose_succ_succ]
    have hi : ((X A) ∩ D.biUnion X).card ≤ D.card := by
      have he : (X A) ∩ D.biUnion X = D.biUnion (fun C => X A ∩ X C) := by
        ext x
        simp only [mem_inter, mem_biUnion]
        tauto
      rw [he]
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s := D) (g := fun _ => 1) (fun C hC =>
        hI A (mem_insert_self _ _) C (mem_insert_of_mem hC)
          (fun he => hA (he.symm ▸ hC)))
    have hrec := ih (fun C hC => hL C (mem_insert_of_mem hC))
      (fun C hC E hE => hI C (mem_insert_of_mem hC) E (mem_insert_of_mem hE))
    have hu := card_union_add_card_inter (X A) (D.biUnion X)
    have hLA := hL A (mem_insert_self _ _)
    simp only [Nat.add_mul, one_mul, Nat.choose_one_right]
    change D.card * L + L ≤ (X A ∪ D.biUnion X).card + (D.card + D.card.choose 2)
    omega

omit [Fintype V] in
private theorem card_biUnion_containing_lower (D : Finset (Finset V)) (r : ℕ)
    (hD : ∀ A ∈ D, A ⊆ U ∧ A.card + 1 = r) :
    D.card * (U.card - (r - 1)) ≤
      (D.biUnion (fun A => (U.powersetCard r).filter (A ⊆ ·))).card + D.card.choose 2 := by
  classical
  apply card_biUnion_lower
  · intro A hA
    obtain ⟨hAU, hAr⟩ := hD A hA
    rw [card_rankContaining _ _ hAU, containingRankCount,
      if_pos (by omega), show r - A.card = 1 by omega, Nat.choose_one_right,
      show r - 1 = A.card by omega]
  · intro A hA C hC hne
    obtain ⟨hAU, hAr⟩ := hD A hA
    obtain ⟨hCU, hCr⟩ := hD C hC
    have hlt : A.card < (A ∪ C).card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun he => hne ?_⟩
      exact (eq_of_subset_of_card_le (he ▸ (subset_union_right : C ⊆ A ∪ C)) (by omega)).symm
    have hsub : (U.powersetCard r).filter (A ⊆ ·) ∩ (U.powersetCard r).filter (C ⊆ ·) ⊆
        {A ∪ C} := by
      intro T hT
      obtain ⟨hAt, hCt⟩ := mem_inter.mp hT
      have hTr := (mem_powersetCard.mp (mem_filter.mp hAt).1).2
      exact mem_singleton.mpr
        (eq_of_subset_of_card_le (union_subset (mem_filter.mp hAt).2 (mem_filter.mp hCt).2)
          (by omega)).symm
    exact (card_le_card hsub).trans_eq (card_singleton _)

private noncomputable def minimalForbidden (B : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact B.filter (fun A => ∀ C ∈ B, C ⊆ A → A ⊆ C)

private theorem avoidingLayer_minimalForbidden (r : ℕ) :
    avoidingLayer U (minimalForbidden B) r = avoidingLayer U B r := by
  classical
  ext T
  simp only [mem_avoidingLayer, minimalForbidden, mem_filter]
  refine and_congr_right (fun _ => and_congr_right fun _ => ⟨?_, ?_⟩)
  · intro h A hAB hAT
    have hn : (B.filter (· ⊆ A)).Nonempty := ⟨A, mem_filter.mpr ⟨hAB, Subset.rfl⟩⟩
    obtain ⟨C, hC, hmin⟩ := exists_min_image _ card hn
    obtain ⟨hCB, hCA⟩ := mem_filter.mp hC
    apply h C ⟨hCB, fun D hDB hDC => ?_⟩ (hCA.trans hAT)
    apply (eq_of_subset_of_card_le hDC (hmin D (mem_filter.mpr ⟨hDB, hDC.trans hCA⟩))).ge
  · exact fun h A hA => h A hA.1

private theorem hasMode_of_no_increase_after_drop {c : ℕ → ℕ} {u : ℕ}
    (hdown : ∀ j ≥ u, c (j + 1) ≤ c j)
    (hnd : ∀ a b, a < b → c (a + 1) < c a → c (b + 1) ≤ c b) :
    ∃ m, m ≤ u ∧ HasMode c m := by
  classical
  by_cases h : ∃ a < u, c (a + 1) < c a
  · have hm := Nat.find_spec h
    refine ⟨Nat.find h, hm.1.le, hasMode_of_adjacent (fun j hj => ?_) (fun j hj => ?_)⟩
    · by_contra! hdrop
      exact Nat.not_lt_of_ge (Nat.find_min' h ⟨by omega, hdrop⟩) hj
    · rcases eq_or_lt_of_le hj with rfl | hj
      · exact hm.2.le
      · exact hnd _ _ hj hm.2
  · exact ⟨u, le_rfl, hasMode_of_adjacent (fun j hj => by
      by_contra! hd
      exact h ⟨j, hj, hd⟩) hdown⟩

omit [Fintype V] [DecidableEq V] in
private theorem sum_rank_indicator (d : ℕ) :
    (∑ A ∈ B, (if A.card = d then (1 : ℤ) else 0)) =
      ((B.filter (fun A => A.card = d)).card : ℤ) := by
  classical
  rw [sum_ite]
  simp

private theorem avoidingLayer_increment_le_weight (r : ℕ) (hr : 2 * r + 1 ≤ U.card)
    (hBU : ∀ A ∈ B, A ⊆ U) (w : Finset V → ℤ)
    (hw : ∀ A ∈ B, (containingRankCount U.card (r + 1) A.card : ℤ) -
      containingRankCount U.card r A.card ≤ w A) :
    (U.card.choose (r + 1) : ℤ) - U.card.choose r - ∑ A ∈ B, w A ≤
      ((avoidingLayer U B (r + 1)).card : ℤ) - (avoidingLayer U B r).card := by
  have hstep := avoidingLayer_increment_bound U B hBU r hr
  have hsum := sum_le_sum hw
  omega

private theorem avoidingLayer_prefix_three (hU : 11 ≤ U.card) (hU' : U.card ≤ 12)
    (hBC : B.card ≤ U.card) (hB : ∀ A ∈ B, 2 ≤ A.card)
    (hBU : ∀ A ∈ B, A ⊆ U) :
    ∀ j < 3, (avoidingLayer U B j).card ≤ (avoidingLayer U B (j + 1)).card := by
  have h2 := choose_two_le_avoidingLayer_add U B hB
  have h0 := avoidingLayer_card_of_lt_two U B hB (by decide : 0 < 2)
  have h1 := avoidingLayer_card_of_lt_two U B hB (by decide : 1 < 2)
  rw [Nat.choose_zero_right] at h0
  rw [Nat.choose_one_right] at h1
  have hstep := avoidingLayer_increment_le_weight U B 2 (by omega) hBU (fun _ => 9)
    (fun A hA => by
      have hlow := hB A hA
      have hhigh := (card_le_card (hBU A hA)).trans hU'
      change (containingRankCount U.card 3 A.card : ℤ) - containingRankCount U.card 2 A.card ≤ 9
      interval_cases U.card <;> interval_cases A.card <;> decide)
  simp only [sum_const, nsmul_eq_mul] at hstep
  intro j hj
  interval_cases j
  · change (avoidingLayer U B 0).card ≤ (avoidingLayer U B 1).card
    omega
  · change (avoidingLayer U B 1).card ≤ (avoidingLayer U B 2).card
    interval_cases U.card <;> norm_num [Nat.choose] at h2 <;> omega
  · change (avoidingLayer U B 2).card ≤ (avoidingLayer U B 3).card
    interval_cases U.card <;> norm_num [Nat.choose] at hstep <;> omega

private theorem card_uncovered_add_le_choose (r : ℕ) (X : Finset (Finset V))
    (hX : ∀ T ∈ X, T ∈ U.powersetCard r ∧ ∃ A ∈ B, A ⊆ T) :
    (avoidingLayer U B r).card + X.card ≤ U.card.choose r := by
  classical
  have hd : Disjoint (avoidingLayer U B r) X := disjoint_left.mpr fun T hT hTx => by
    obtain ⟨_, A, hA, hAT⟩ := hX T hTx
    exact ((mem_avoidingLayer U B).mp hT).2.2 A hA hAT
  rw [← card_union_of_disjoint hd, ← card_powersetCard]
  apply card_le_card
  apply union_subset
  · exact filter_subset _ _
  · exact fun T hT => (hX T hT).1

private theorem avoidingLayer_upper_from_two_sizes (hBU : ∀ A ∈ B, A ⊆ U)
    {r : ℕ} (D C : Finset (Finset V)) (hD : D ⊆ B) (hC : C ⊆ B)
    (hDr : ∀ A ∈ D, A.card + 1 = r) (hCr : ∀ A ∈ C, A.card = r)
    (hDC : ∀ A ∈ D, ∀ T ∈ C, ¬ A ⊆ T) :
    (avoidingLayer U B r).card + D.card * (U.card - (r - 1)) + C.card ≤
      U.card.choose r + D.card.choose 2 := by
  classical
  let X := D.biUnion (fun A => (U.powersetCard r).filter (A ⊆ ·))
  have hlower := card_biUnion_containing_lower U D r
    (fun A hA => ⟨hBU A (hD hA), hDr A hA⟩)
  change _ ≤ X.card + _ at hlower
  have hd : Disjoint X C := disjoint_left.mpr (fun T hTX hTC => by
    obtain ⟨A, hA, hAT⟩ := mem_biUnion.mp hTX
    exact hDC A hA T hTC (mem_filter.mp hAT).2)
  have hu := card_uncovered_add_le_choose U B r (X ∪ C) (fun T hT => by
    rcases mem_union.mp hT with hX | hT
    · obtain ⟨A, hA, hAT⟩ := mem_biUnion.mp hX
      exact ⟨(mem_filter.mp hAT).1, A, hD hA, (mem_filter.mp hAT).2⟩
    · exact ⟨mem_powersetCard.mpr ⟨hBU T (hC hT), hCr T hT⟩, T, hC hT, Subset.rfl⟩)
  rw [card_union_of_disjoint hd] at hu
  omega

theorem avoidingLayer_hasMode_of_card_le_eleven (hu : U.card ≤ 11)
    (hBC : B.card ≤ U.card) (hB : ∀ A ∈ B, 2 ≤ A.card)
    (hBU : ∀ A ∈ B, A ⊆ U) :
    ∃ m, m ≤ U.card ∧ HasMode (fun r => (avoidingLayer U B r).card) m := by
  classical
  by_cases h : U.card ≤ 10
  · exact avoidingLayer_hasMode_of_card_le_ten U B h hBC hB hBU
  have hU : U.card = 11 := by omega
  let F := minimalForbidden B
  let c := fun r => (avoidingLayer U F r).card
  have hFB : F ⊆ B := filter_subset _ _
  have hFC : F.card ≤ 11 := (card_le_card hFB).trans (hU ▸ hBC)
  have hF : ∀ A ∈ F, 2 ≤ A.card := fun A hA => hB A (hFB hA)
  have hFU : ∀ A ∈ F, A ⊆ U := fun A hA => hBU A (hFB hA)
  have hprefix := avoidingLayer_prefix_three U F (by omega) (by omega)
    (by omega) hF hFU
  have htail : ∀ j ≥ 5, c (j + 1) ≤ c j := by
    intro j hj
    apply avoidingLayer_antitoneFrom U F _ _ (Nat.le_succ _)
    all_goals simp only [Set.mem_Ici, hU]; omega
  have hdrop : c 4 < c 3 → c 5 ≤ c 4 := by
    intro hdrop
    let E := F.filter (fun A => A.card = 2)
    let T := F.filter (fun A => A.card = 3)
    let w := fun A : Finset V => (1 : ℤ) +
      26 * (if A.card = 2 then 1 else 0) + 6 * (if A.card = 3 then 1 else 0)
    have hinc := avoidingLayer_increment_le_weight U F 3 (by omega) hFU w
      (fun A hA => by
        rw [hU]
        have hlow := hF A hA
        have hhigh := (card_le_card (hFU A hA)).trans_eq hU
        dsimp only [w]
        interval_cases A.card <;> decide)
    simp only [w, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      sum_rank_indicator, hU, mul_one] at hinc
    change (165 : ℤ) - ((F.card : ℤ) + 26 * E.card + 6 * T.card) ≤
      (c 4 : ℤ) - c 3 at hinc
    have hsub : E.card + T.card ≤ F.card := by
      rw [← card_union_of_disjoint (show Disjoint E T from disjoint_left.mpr
        (fun A hE hT => by
          have h2 := (mem_filter.mp hE).2
          have h3 := (mem_filter.mp hT).2
          omega))]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hcases : 6 ≤ E.card ∨ (E.card = 5 ∧ 5 ≤ T.card) := by omega
    have hc3 : c 3 ≤ 126 := by
      rcases hcases with hsix | ⟨hE, hfive⟩
      · obtain ⟨D, hDE, hD⟩ := exists_subset_card_eq hsix
        have h := avoidingLayer_upper_from_two_sizes U F hFU (r := 3) D ∅
          (hDE.trans (filter_subset _ _)) (empty_subset _)
          (fun A hA => by simp [(mem_filter.mp (hDE hA)).2])
          (by simp) (by simp)
        rw [hD, hU, card_empty] at h
        change c 3 + 54 + 0 ≤ 165 + 15 at h
        omega
      · have h := avoidingLayer_upper_from_two_sizes U F hFU (r := 3) E T
          (filter_subset _ _) (filter_subset _ _)
          (fun A hA => by simp [(mem_filter.mp hA).2])
          (fun A hA => (mem_filter.mp hA).2) (fun A hA C hC hAC => by
            obtain ⟨hAF, hA2⟩ := mem_filter.mp hA
            obtain ⟨hCF, hC3⟩ := mem_filter.mp hC
            obtain ⟨_, hminimal⟩ := mem_filter.mp hCF
            have hc := card_le_card (hminimal A (hFB hAF) hAC)
            omega)
        rw [hE, hU] at h
        change c 3 + 45 + T.card ≤ 165 + 10 at h
        omega
    exact avoidingLayer_next_le_of_small_rank U F (r := 4) (by decide)
      (show c 4 ≤ 126 by omega)
  obtain ⟨m, hm, hmode⟩ := hasMode_of_no_increase_after_drop htail (fun a b hab ha => by
    have ha3 : 3 ≤ a := by
      by_contra! h
      exact (not_lt_of_ge (hprefix _ h)) ha
    by_cases hb : 5 ≤ b
    · exact htail b hb
    · obtain rfl : a = 3 := by omega
      obtain rfl : b = 4 := by omega
      exact hdrop ha)
  exact ⟨m, by omega, by simpa only [c, F, avoidingLayer_minimalForbidden] using hmode⟩

private theorem avoidingLayer_rank_six_le_of_rank_five_le (hU : U.card = 12)
    (hBC : B.card ≤ 12) (hB : ∀ A ∈ B, 2 ≤ A.card) (hBU : ∀ A ∈ B, A ⊆ U)
    (h54 : (avoidingLayer U B 5).card ≤ (avoidingLayer U B 4).card) :
    (avoidingLayer U B 6).card ≤ (avoidingLayer U B 5).card := by
  classical
  apply avoidingLayer_next_le_of_small_rank U B (r := 5) (by decide)
  change (avoidingLayer U B 5).card ≤ 462
  apply h54.trans
  by_cases hp : ∃ A ∈ B, A.card = 2
  · obtain ⟨A, hA, hA2⟩ := hp
    let X := (U.powersetCard 4).filter (A ⊆ ·)
    have hx := card_uncovered_add_le_choose U B 4 X (fun T hT =>
      ⟨(mem_filter.mp hT).1, A, hA, (mem_filter.mp hT).2⟩)
    have hc : X.card = 45 := by
      dsimp only [X]
      rw [card_rankContaining U A (hBU A hA), hU, hA2]
      decide
    rw [hc, hU] at hx
    change (avoidingLayer U B 4).card + 45 ≤ 495 at hx
    omega
  · let D := B.filter (fun A => A.card = 3)
    let w := fun A : Finset V => (7 : ℤ) + 20 * (if A.card = 3 then 1 else 0)
    have hinc := avoidingLayer_increment_le_weight U B 4 (by omega) hBU w
      (fun A hA => by
        rw [hU]
        have hlow : 3 ≤ A.card := by
          have hne : A.card ≠ 2 := fun he => hp ⟨A, hA, he⟩
          have := hB A hA
          omega
        have hhigh := (card_le_card (hBU A hA)).trans_eq hU
        dsimp only [w]
        interval_cases A.card <;> decide)
    simp only [w, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      sum_rank_indicator, hU, mul_comm (↑B.card : ℤ) 7] at hinc
    change (297 : ℤ) - (7 * B.card + 20 * D.card) ≤
      ((avoidingLayer U B 5).card : ℤ) - (avoidingLayer U B 4).card at hinc
    have hD : 5 ≤ D.card := by omega
    obtain ⟨E, hED, hE⟩ := exists_subset_card_eq hD
    have h := avoidingLayer_upper_from_two_sizes U B hBU (r := 4) E ∅
      (hED.trans (filter_subset _ _)) (empty_subset _)
      (fun A hA => by simp [(mem_filter.mp (hED hA)).2]) (by simp) (by simp)
    rw [hE, hU, card_empty] at h
    change (avoidingLayer U B 4).card + 45 + 0 ≤ 495 + 10 at h
    omega

private theorem seven_pairs_of_rank_four_drop (hU : U.card = 12)
    (hBC : B.card ≤ 12) (hB : ∀ A ∈ B, 2 ≤ A.card) (hBU : ∀ A ∈ B, A ⊆ U)
    (h43 : (avoidingLayer U B 4).card < (avoidingLayer U B 3).card) :
    7 ≤ (B.filter (fun A => A.card = 2)).card := by
  let w := fun A : Finset V => (8 : ℤ) + 27 * (if A.card = 2 then 1 else 0)
  have hinc := avoidingLayer_increment_le_weight U B 3 (by omega) hBU w
    (fun A hA => by
      rw [hU]
      have hlow := hB A hA
      have hhigh := (card_le_card (hBU A hA)).trans_eq hU
      dsimp only [w]
      interval_cases A.card <;> decide)
  simp only [w, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    sum_rank_indicator, hU, mul_comm (↑B.card : ℤ) 8] at hinc
  change (275 : ℤ) - (8 * B.card + 27 * (B.filter (fun A => A.card = 2)).card) ≤
    ((avoidingLayer U B 4).card : ℤ) - (avoidingLayer U B 3).card at hinc
  omega

private theorem avoidingLayer_hasMode_of_card_twelve_of_no_middle_valley (hU : U.card = 12)
    (hBC : B.card ≤ 12) (hB : ∀ A ∈ B, 2 ≤ A.card) (hBU : ∀ A ∈ B, A ⊆ U)
    (hno : (avoidingLayer U B 4).card < (avoidingLayer U B 3).card →
      (avoidingLayer U B 5).card ≤ (avoidingLayer U B 4).card) :
    ∃ m, m ≤ U.card ∧ HasMode (fun r => (avoidingLayer U B r).card) m := by
  let c := fun r => (avoidingLayer U B r).card
  have hprefix := avoidingLayer_prefix_three U B (by omega) (by omega) (by omega) hB hBU
  have htail : ∀ j ≥ 6, c (j + 1) ≤ c j := by
    intro j hj
    apply avoidingLayer_antitoneFrom U B _ _ (Nat.le_succ _)
    all_goals simp only [Set.mem_Ici, hU]; omega
  obtain ⟨m, hm, hmode⟩ := hasMode_of_no_increase_after_drop htail (fun a b hab ha => by
    have ha3 : 3 ≤ a := by
      by_contra! h
      exact (not_lt_of_ge (hprefix _ h)) ha
    by_cases hb : 6 ≤ b
    · exact htail b hb
    · have hb45 : b = 4 ∨ b = 5 := by omega
      rcases hb45 with rfl | rfl
      · obtain rfl : a = 3 := by omega
        exact hno ha
      · have hc : c 5 ≤ c 4 := by
          have ha34 : a = 3 ∨ a = 4 := by omega
          rcases ha34 with rfl | rfl
          · exact hno ha
          · exact ha.le
        exact avoidingLayer_rank_six_le_of_rank_five_le U B hU hBC hB hBU hc)
  exact ⟨m, by omega, hmode⟩

private theorem avoidingLayer_anti_forbidden {U : Finset V} {D B : Finset (Finset V)}
    (hDB : D ⊆ B) (r : ℕ) : avoidingLayer U B r ⊆ avoidingLayer U D r := by
  intro S hS
  obtain ⟨hSU, hSr, hSB⟩ := (mem_avoidingLayer _ _).mp hS
  exact (mem_avoidingLayer _ _).mpr ⟨hSU, hSr, fun A hA => hSB A (hDB hA)⟩

private theorem avoidingLayer_rank_four_increment_of_pairs
    {U : Finset V} {D F : Finset (Finset V)} (hU : U.card = 12)
    (hF : ∀ A ∈ F, 3 ≤ A.card ∧ A ⊆ U) :
    ((avoidingLayer U D 4).card : ℤ) - (avoidingLayer U D 3).card - 8 * F.card ≤
      ((avoidingLayer U (F ∪ D) 4).card : ℤ) - (avoidingLayer U (F ∪ D) 3).card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert A F hA ih =>
    obtain ⟨hA3, hAU⟩ := hF A (mem_insert_self _ _)
    have hstep := avoidingLayer_insert_increment U A (F ∪ D) hAU 3 (by omega)
    have hrec := ih (fun C hC => hF C (mem_insert_of_mem hC))
    have hweight : (containingRankCount U.card 4 A.card : ℤ) -
        containingRankCount U.card 3 A.card ≤ 8 := by
      rw [hU]
      have hhigh := (card_le_card hAU).trans_eq hU
      interval_cases A.card <;> decide
    rw [card_insert_of_not_mem hA, insert_union]
    norm_num at hstep
    omega

/-- The forbidden pairs alone suffice if their rank-three count is small or
their increase into rank four covers the possible loss from the larger sets. -/
theorem avoidingLayer_hasMode_of_pair_certificate
    {U : Finset V} {B : Finset (Finset V)} (hU : U.card = 12)
    (hBC : B.card ≤ 12) (hB : ∀ A ∈ B, 2 ≤ A.card) (hBU : ∀ A ∈ B, A ⊆ U)
    (hcert : let D := B.filter (fun A => A.card = 2)
      (avoidingLayer U D 3).card ≤ 127 ∨
      (avoidingLayer U D 3).card + 8 * (B \ D).card ≤ (avoidingLayer U D 4).card) :
    ∃ m, m ≤ U.card ∧ HasMode (fun r => (avoidingLayer U B r).card) m := by
  classical
  let D := B.filter (fun A => A.card = 2)
  have hDB : D ⊆ B := filter_subset _ _
  apply avoidingLayer_hasMode_of_card_twelve_of_no_middle_valley U B hU hBC hB hBU
  intro hdrop
  change (avoidingLayer U D 3).card ≤ 127 ∨
    (avoidingLayer U D 3).card + 8 * (B \ D).card ≤ (avoidingLayer U D 4).card at hcert
  rcases hcert with hlo | hhi
  · have h3 := card_le_card (avoidingLayer_anti_forbidden (U := U) hDB 3)
    exact avoidingLayer_next_le_of_small_rank U B (r := 4) (by decide)
      (show (avoidingLayer U B 4).card ≤ 126 by omega)
  · have hinc := avoidingLayer_rank_four_increment_of_pairs (D := D) (F := B \ D)
      hU (fun A hA => by
        obtain ⟨hAB, hAD⟩ := mem_sdiff.mp hA
        have hc := hB A hAB
        have hne : A.card ≠ 2 := fun h => hAD (mem_filter.mpr ⟨hAB, h⟩)
        exact ⟨by omega, hBU A hAB⟩)
    rw [sdiff_union_self_eq_union, union_eq_left.mpr hDB] at hinc
    omega

private theorem pair_bad_step (U A : Finset V) (F : Finset (Finset V))
    (hU : U.card = 12) (hA : A.card = 2) (hAU : A ⊆ U) (hAF : A ∉ F)
    (hF : ∀ C ∈ F, C.card = 2 ∧ C ⊆ U) :
    let d := fun D r => ((avoidingLayer U D r).card : ℤ)
    d F 4 - d F 3 - 35 +
      (if ∃ C ∈ F, ¬ Disjoint A C then (8 : ℤ) else F.card) ≤
      d (insert A F) 4 - d (insert A F) 3 := by
  classical
  let W := U \ A
  let P (S : Finset V) := ∃ C ∈ F, C ⊆ A ∪ S
  let bad (r : ℕ) := ((W.powersetCard r).filter P).card
  have hW : W.card = 10 := by simp [W, card_sdiff hAU, hU, hA]
  have h3 := avoidingLayer_insert_partition U A F hAU 3
  have h4 := avoidingLayer_insert_partition U A F hAU 4
  rw [card_bad_rankContaining _ _ hAU 3 (by omega), hU, hA] at h3
  rw [card_bad_rankContaining _ _ hAU 4 (by omega), hU, hA] at h4
  change _ + bad 1 = _ + 10 at h3
  change _ + bad 2 = _ + 45 at h4
  dsimp only
  split
  · rename_i h
    obtain ⟨C, hCF, hnd⟩ := h
    obtain ⟨hC, hCU⟩ := hF C hCF
    have hCA : ¬ C ⊆ A := fun h => hAF (eq_of_subset_of_card_le h (by omega) ▸ hCF)
    have hpos : 0 < (C \ A).card := by
      rw [card_pos, nonempty_iff_ne_empty]
      exact fun he => hCA (sdiff_eq_empty_iff_subset.mp he)
    have hlt : (C \ A).card < 2 := by
      have hcap : (C ∩ A).Nonempty := by
        simpa [not_disjoint_iff_nonempty_inter, inter_comm] using hnd
      have hsum := card_sdiff_add_card_inter C A
      have := card_pos.mpr hcap
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (C \ A).card = 1 by omega)
    have hxW : x ∈ W := by
      have hx' : x ∈ C \ A := by simp [hx]
      exact mem_sdiff.mpr ⟨hCU (mem_sdiff.mp hx').1, (mem_sdiff.mp hx').2⟩
    have hP (S : Finset V) (hS : x ∈ S) : P S := by
      refine ⟨C, hCF, fun v hv => ?_⟩
      by_cases hvA : v ∈ A
      · exact mem_union_left _ hvA
      · have hv' := mem_sdiff.mpr ⟨hv, hvA⟩
        rw [hx, mem_singleton] at hv'
        exact mem_union_right _ (hv' ▸ hS)
    let Q := W.erase x
    have hQ : Q.card = 9 := by rw [card_erase_of_mem hxW, hW]
    let extra (r : ℕ) := ((Q.powersetCard r).filter P).card
    have hsplit (r : ℕ) : bad r =
        containingRankCount W.card r 1 + extra r := by
      let X := (W.powersetCard r).filter (({x} : Finset V) ⊆ ·)
      let Y := (Q.powersetCard r).filter P
      have he : (W.powersetCard r).filter P = X ∪ Y := by
        ext S
        simp only [X, Y, Q, mem_filter, mem_union, mem_powersetCard, singleton_subset_iff,
          subset_erase]
        exact ⟨fun ⟨⟨hs, hr⟩, hp⟩ => by
          by_cases h : x ∈ S
          · exact Or.inl ⟨⟨hs, hr⟩, h⟩
          · exact Or.inr ⟨⟨by exact ⟨hs, h⟩, hr⟩, hp⟩,
          fun h => h.elim (fun ⟨hs, hx⟩ => ⟨hs, hP _ hx⟩)
            (fun ⟨⟨⟨hs, _⟩, hr⟩, hp⟩ => ⟨⟨hs, hr⟩, hp⟩)⟩
      have hdis : Disjoint X Y := by
        refine disjoint_left.mpr (fun S hX hY => ?_)
        have := (mem_powersetCard.mp (mem_filter.mp hY).1).1
          ((singleton_subset_iff.mp (mem_filter.mp hX).2))
        exact not_mem_erase _ _ this
      dsimp only [bad, extra]
      rw [he, card_union_of_disjoint hdis, card_rankContaining _ _ (singleton_subset_iff.mpr hxW),
        card_singleton]
    have hm : extra 1 ≤ extra 2 := upwardLayer_card_le Q P (fun hst ⟨E, he, hES⟩ =>
      ⟨E, he, hES.trans (union_subset_union Subset.rfl hst)⟩) 1 (by omega)
    have hb1 := hsplit 1
    have hb2 := hsplit 2
    rw [hW] at hb1 hb2
    change bad 1 = 1 + extra 1 at hb1
    change bad 2 = 9 + extra 2 at hb2
    omega
  · rename_i h
    push_neg at h
    have he (S : Finset V) : P S ↔ ∃ C ∈ F, C ⊆ S := by
      refine exists_congr fun C => and_congr_right fun hC => ⟨fun hc v hv => ?_, ?_⟩
      · rcases mem_union.mp (hc hv) with hvA | hvS
        · exact (disjoint_left.mp (h C hC) hvA hv).elim
        · exact hvS
      · exact fun hsub => hsub.trans subset_union_right
    have hb1 : bad 1 = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_not_mem.mpr
      intro S hS
      obtain ⟨⟨_, hS1⟩, hSP⟩ := (mem_filter.mp hS).imp_left mem_powersetCard.mp
      obtain ⟨C, hCF, hCS⟩ := (he S).mp hSP
      have := card_le_card hCS
      have := (hF C hCF).1
      omega
    have hb2 : bad 2 = F.card := by
      unfold bad
      apply congrArg Finset.card
      ext S
      simp only [mem_filter, mem_powersetCard, he]
      refine ⟨fun ⟨⟨_, hS⟩, C, hCF, hCS⟩ => ?_, fun hS => ?_⟩
      · have hC := (hF C hCF).1
        exact eq_of_subset_of_card_le hCS (by omega) ▸ hCF
      · obtain ⟨hSc, hSU⟩ := hF S hS
        exact ⟨⟨fun v hv => mem_sdiff.mpr ⟨hSU hv, fun hvA =>
          disjoint_left.mp (h S hS) hvA hv⟩, hSc⟩, S, hS, Subset.rfl⟩
    omega

private theorem pair_extend_bound (U : Finset V) (hU : U.card = 12)
    {C D : Finset (Finset V)} (hCD : C ⊆ D) (hD8 : D.card ≤ 8)
    (hD : ∀ A ∈ D, A.card = 2 ∧ A ⊆ U) :
    let score := fun F : Finset (Finset V) =>
      ((avoidingLayer U F 4).card : ℤ) - (avoidingLayer U F 3).card +
        35 * F.card - (F.card.choose 2 : ℤ)
    score C ≤ score D := by
  classical
  let score := fun F : Finset (Finset V) =>
      ((avoidingLayer U F 4).card : ℤ) - (avoidingLayer U F 3).card +
        35 * F.card - (F.card.choose 2 : ℤ)
  change score C ≤ score D
  have hi (F : Finset (Finset V)) :
      Disjoint F C → (F ∪ C).card ≤ 8 →
      (∀ A ∈ F ∪ C, A.card = 2 ∧ A ⊆ U) → score C ≤ score (F ∪ C) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert A F hAF ih =>
      rw [insert_union]
      intro hd hc hFC
      have ha : A ∉ F ∪ C := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hAF h
        · exact disjoint_left.mp hd (mem_insert_self _ _) h
      have hsize : (F ∪ C).card ≤ 7 := by rw [card_insert_of_not_mem ha] at hc; omega
      have hr := ih (hd.mono_left (subset_insert _ _)) (by omega)
        (fun T hT => hFC T (mem_insert_of_mem hT))
      apply hr.trans
      obtain ⟨hA, hAU⟩ := hFC A (mem_insert_self _ _)
      have hs := pair_bad_step U A (F ∪ C) hU hA hAU ha
        (fun T hT => hFC T (mem_insert_of_mem hT))
      dsimp only at hs
      dsimp only [score]
      rw [card_insert_of_not_mem ha, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      simp only [show Nat.succ 1 = 2 from rfl]
      split at hs <;> omega
  simpa [sdiff_union_of_subset hCD] using hi (D \ C) disjoint_sdiff_self_left
    (by rwa [sdiff_union_of_subset hCD])
    (by rwa [sdiff_union_of_subset hCD])

/-- Eight forbidden pairs on twelve vertices cannot cause a decrease into
rank four, even after adding up to four forbidden sets of larger size. -/
theorem avoidingLayer_hasMode_of_at_most_eight_pairs
    {U : Finset V} {B : Finset (Finset V)} (hU : U.card = 12)
    (hBC : B.card ≤ 12) (hB : ∀ A ∈ B, 2 ≤ A.card) (hBU : ∀ A ∈ B, A ⊆ U)
    (h8 : (B.filter (fun A => A.card = 2)).card ≤ 8) :
    ∃ m, m ≤ U.card ∧ HasMode (fun r => (avoidingLayer U B r).card) m := by
  classical
  let D := B.filter (fun A => A.card = 2)
  have hDB : D ⊆ B := filter_subset _ _
  have hD : ∀ A ∈ D, A.card = 2 ∧ A ⊆ U := fun A hA =>
    ⟨(mem_filter.mp hA).2, hBU A (hDB hA)⟩
  have hrem : (B \ D).card = B.card - D.card := card_sdiff hDB
  have hempty (r : ℕ) : (avoidingLayer U ∅ r).card = U.card.choose r := by
    rw [show avoidingLayer U ∅ r = U.powersetCard r by ext S; simp [mem_avoidingLayer]]
    exact card_powersetCard _ _
  have h35 (r : ℕ) : (avoidingLayer U (∅ : Finset (Finset V)) r).card = Nat.choose 12 r := by
    rw [hempty, hU]
  have hbase := pair_extend_bound U hU (empty_subset D) h8 hD
  simp only [h35, card_empty] at hbase
  change (275 : ℤ) ≤ ((avoidingLayer U D 4).card : ℤ) - (avoidingLayer U D 3).card +
    35 * D.card - (D.card.choose 2 : ℤ) at hbase
  apply avoidingLayer_hasMode_of_pair_certificate hU hBC hB hBU
  right
  change (avoidingLayer U D 3).card + 8 * (B \ D).card ≤ (avoidingLayer U D 4).card
  change D.card ≤ 8 at h8
  by_cases h7 : D.card ≤ 7
  · interval_cases hdc : D.card
    all_goals
      try rw [hdc] at hrem
      norm_num [Nat.choose] at hbase
      omega
  have hdc : D.card = 8 := by omega
  have exists_inter (F : Finset (Finset V)) (hFD : F ⊆ D) (hF : 6 ≤ F.card)
      (hb : 12 < F.card * 2) :
      ∃ A ∈ F, ∃ C ∈ F, A ≠ C ∧ ¬ Disjoint A C := by
    by_contra! h
    have hsum : (F.biUnion id).card = F.card * 2 := by
      rw [card_biUnion (by intro A hA C hC hne; exact h A hA C hC hne)]
      have he : ∀ A ∈ F, (id A).card = 2 := fun A hA => (hD A (hFD hA)).1
      rw [sum_congr rfl he, sum_const, smul_eq_mul]
    have := (card_le_card (s := F.biUnion id) (t := U) (by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      exact (hD A (hFD hA)).2 hxA))
    omega
  obtain ⟨A, hAD, C, hCD, hAC, hnon⟩ := exists_inter D Subset.rfl (by omega) (by omega)
  let E := ({A, C} : Finset (Finset V))
  have hE : E ⊆ D := insert_subset hAD (singleton_subset_iff.mpr hCD)
  have hEc : E.card = 2 := card_pair hAC
  let R := D \ E
  have hRD : R ⊆ D := sdiff_subset
  have hRc : R.card = 6 := by rw [card_sdiff hE, hdc, hEc]
  have hDR : Disjoint R E := disjoint_sdiff_self_left
  have hmore : (∃ P ∈ R, ¬ Disjoint P A ∨ ¬ Disjoint P C) ∨
      ∃ P ∈ R, ∃ Q ∈ R, P ≠ Q ∧ ¬ Disjoint P Q := by
    by_contra! h
    have hsum : (R.biUnion id).card = 12 := by
      rw [card_biUnion (by intro P hP Q hQ hne; exact h.2 P hP Q hQ hne)]
      have he : ∀ P ∈ R, (id P).card = 2 := fun P hP => (hD P (hRD hP)).1
      rw [sum_congr rfl he, sum_const, smul_eq_mul, hRc]
    have hu : R.biUnion id = U := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨P, hP, hPx⟩ := mem_biUnion.mp hx
        exact (hD P (hRD hP)).2 hPx
      · omega
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by have := (hD A hAD).1; omega)
    have haU := (hD A hAD).2 ha
    obtain ⟨P, hP, haP⟩ := mem_biUnion.mp (hu ▸ haU)
    exact disjoint_left.mp (h.1 P hP).1 haP ha
  let score := fun F : Finset (Finset V) =>
      ((avoidingLayer U F 4).card : ℤ) - (avoidingLayer U F 3).card +
        35 * F.card - (F.card.choose 2 : ℤ)
  have baseScore (F : Finset (Finset V)) (hFD : F ⊆ D) : 275 ≤ score F := by
    have h := pair_extend_bound U hU (empty_subset F) ((card_le_card hFD).trans h8)
      (fun T hT => hD T (hFD hT))
    simp only [h35, card_empty] at h
    exact h
  have step (F : Finset (Finset V)) (T : Finset V) (hFD : F ⊆ D) (hTD : T ∈ D)
      (hTF : T ∉ F) (ht : ∃ P ∈ F, ¬ Disjoint T P) :
      score F + 8 - F.card ≤ score (insert T F) := by
    obtain ⟨hT, hTU⟩ := hD T hTD
    have h := pair_bad_step U T F hU hT hTU hTF (fun Q hQ => hD Q (hFD hQ))
    dsimp only at h
    rw [if_pos ht] at h
    dsimp only [score]
    rw [card_insert_of_not_mem hTF, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
    simp only [show Nat.succ 1 = 2 from rfl]
    omega
  have hcore : 282 ≤ score E := by
    have hs := step {C} A (singleton_subset_iff.mpr hCD) hAD (by simpa using hAC)
      ⟨C, mem_singleton_self _, hnon⟩
    have h0 := baseScore {C} (singleton_subset_iff.mpr hCD)
    change _ ≤ score E at hs
    simp only [card_singleton, Nat.cast_one] at hs
    omega
  have hfinal : 287 ≤ score D := by
    rcases hmore with ⟨P, hPR, hP⟩ | ⟨P, hPR, Q, hQR, hPQ, hn⟩
    · have hPn := (mem_sdiff.mp hPR).2
      have ht : ∃ T ∈ E, ¬ Disjoint P T := hP.elim
        (fun h => ⟨A, by simp [E], h⟩) (fun h => ⟨C, by simp [E], h⟩)
      have hs := step E P hE (hRD hPR) hPn ht
      have hr := pair_extend_bound U hU (insert_subset (hRD hPR) hE) h8 hD
      change score (insert P E) ≤ score D at hr
      omega
    · have hPn := (mem_sdiff.mp hPR).2
      have hQn := (mem_sdiff.mp hQR).2
      have hsub : insert P E ⊆ D := insert_subset (hRD hPR) hE
      have h0 := pair_extend_bound U hU (subset_insert P E)
        ((card_le_card hsub).trans h8) (fun T hT => hD T (hsub hT))
      change score E ≤ score (insert P E) at h0
      have hs := step (insert P E) Q hsub (hRD hQR) (by simp [hQn, hPQ.symm])
        ⟨P, mem_insert_self _ _, fun hd => hn hd.symm⟩
      have hc : (insert P E).card = 3 := by simp [card_insert_of_not_mem hPn, hEc]
      have hr := pair_extend_bound U hU (insert_subset (hRD hQR) hsub) h8 hD
      change score (insert Q (insert P E)) ≤ score D at hr
      omega
  dsimp only [score] at hfinal
  rw [hdc] at hfinal hrem
  change 287 ≤ ((avoidingLayer U D 4).card : ℤ) - (avoidingLayer U D 3).card +
    280 - 28 at hfinal
  omega

end AvoidingLayers

theorem coeff_eq_card_avoidingLayer (r : ℕ) (hr : r ≤ Fintype.card V) :
    (totalDomPoly G).coeff (Fintype.card V - r) =
      (avoidingLayer (forcedVertices G)ᶜ (remainingNeighborhoods G) r).card := by
  classical
  rw [coeff_eq_card_avoiding_neighborhoods G r hr]
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_avoidingLayer]
  have hd : Disjoint (forcedVertices G) T ↔ T ⊆ (forcedVertices G)ᶜ := by
    simp only [disjoint_left, subset_iff, mem_compl]
    exact ⟨fun h _ ht hf => h hf ht, fun h _ hf ht => h ht hf⟩
  rw [hd, and_left_comm]

private theorem totalDomPoly_unimodal_of_avoidingMode
    (hMode : ∃ m, m ≤ ((forcedVertices G)ᶜ : Finset V).card ∧
      HasMode (fun r => (avoidingLayer (forcedVertices G)ᶜ (remainingNeighborhoods G) r).card) m) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  let n := Fintype.card V
  let U := (forcedVertices G)ᶜ
  let c := fun r => (avoidingLayer U (remainingNeighborhoods G) r).card
  obtain ⟨m, hm, hmode⟩ := hMode
  have hmN : m ≤ n := hm.trans U.card_le_univ
  have he (k : ℕ) (hk : k ≤ n) : (totalDomPoly G).coeff k = c (n - k) := by
    have h := coeff_eq_card_avoidingLayer G (n - k) (Nat.sub_le _ _)
    change (totalDomPoly G).coeff (n - (n - k)) = c (n - k) at h
    rwa [Nat.sub_sub_self hk] at h
  have hz (k : ℕ) (hk : n < k) : (totalDomPoly G).coeff k = 0 := by
    classical
    rw [coeff_totalDomPoly, totalDomCoeff]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro S hS
    simp only [mem_filter] at hS
    exact (not_le_of_gt hk) (hS.2.2 ▸ S.card_le_univ)
  refine ⟨n - m, ?_, ?_⟩
  · intro a _ b hb hab
    have hb' : b ≤ n - m := hb
    rw [he a (by omega), he b (by omega)]
    exact hmode.2 (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  · intro a ha b _ hab
    by_cases hb : b ≤ n
    · have ha' := Set.mem_Ici.mp ha
      rw [he a (by omega), he b hb]
      exact hmode.1 (by change n - b ≤ m; omega) (by change n - a ≤ m; omega) (by omega)
    · rw [hz b (by omega)]
      exact Nat.zero_le _

/-- If the forced vertices leave at most seven other vertices, the polynomial is unimodal. -/
theorem totalDomPoly_unimodal_of_unforced_le_seven
    (hG : ∀ v, ∃ w, G.Adj v w)
    (hU : Fintype.card V - (forcedVertices G).card ≤ 7) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m :=
  totalDomPoly_unimodal_of_avoidingMode G
    (avoidingLayer_hasMode_of_card_le_seven _ _ (by rwa [card_compl])
      (by rw [card_compl]; exact card_remainingNeighborhoods_le G)
      (fun _ => two_le_card_of_mem_remainingNeighborhoods G hG))

/-- Exclusion of counterexamples of order at most ten, including isolated vertices. -/
theorem totalDomPoly_unimodal_of_order_le_ten (hn : Fintype.card V ≤ 10) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  classical
  by_cases hG : ∀ v, ∃ w, G.Adj v w
  · exact totalDomPoly_unimodal_of_avoidingMode G
      (avoidingLayer_hasMode_of_card_le_ten _ _ (card_le_univ _ |>.trans hn)
        (by rw [card_compl]; exact card_remainingNeighborhoods_le G)
        (fun _ => two_le_card_of_mem_remainingNeighborhoods G hG)
        (fun A hA x hx => mem_compl.mpr
          (fun hF => disjoint_left.mp ((mem_remainingNeighborhoods G).mp hA).2 hF hx)))
  · push_neg at hG
    obtain ⟨v, hv⟩ := hG
    have hz (k : ℕ) : (totalDomPoly G).coeff k = 0 := by
      rw [coeff_totalDomPoly, totalDomCoeff]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_not_mem.mpr
      intro S hS
      simp only [mem_filter] at hS
      obtain ⟨w, _, hw⟩ := hS.2.1 v
      exact hv w hw
    exact ⟨0, fun a _ b _ _ => by rw [hz a, hz b],
      fun a _ b _ _ => by rw [hz a, hz b]⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem totalDomPoly_unimodal_of_isolated {v : V} (hv : ∀ w, ¬ G.Adj v w) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  classical
  have hz (k : ℕ) : (totalDomPoly G).coeff k = 0 := by
    rw [coeff_totalDomPoly, totalDomCoeff]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro S hS
    simp only [mem_filter] at hS
    obtain ⟨w, _, hw⟩ := hS.2.1 v
    exact hv w hw
  exact ⟨0, fun a _ b _ _ => by rw [hz a, hz b],
    fun a _ b _ _ => by rw [hz a, hz b]⟩

/-- The number of distinct size-two remaining neighborhoods is at most the
number of degree-two vertices. -/
theorem card_remaining_pairs_le_card_degree_two :
    ((remainingNeighborhoods G).filter (fun A => A.card = 2)).card ≤
      ((univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)).card := by
  classical
  refine (card_le_card (t :=
    ((univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)).image
      (openNeighborhood G)) ?_).trans card_image_le
  intro A hA
  obtain ⟨hA, hA2⟩ := mem_filter.mp hA
  obtain ⟨v, rfl⟩ := ((mem_remainingNeighborhoods G).mp hA).1
  exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hA2⟩, rfl⟩

/-- A degree-one vertex would force its sole neighbor into all total dominating sets. -/
theorem two_le_openNeighborhood_card_of_no_forced
    (hG : ∀ v, ∃ w, G.Adj v w) (hF : forcedVertices G = ∅) (v : V) :
    2 ≤ (openNeighborhood G v).card := by
  classical
  obtain ⟨w, hw⟩ := hG v
  have hp : 0 < (openNeighborhood G v).card :=
    card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  by_contra! h
  obtain ⟨u, hu⟩ := card_eq_one.mp (by omega : (openNeighborhood G v).card = 1)
  have hm := (mem_forcedVertices G).mpr ⟨v, hu⟩
  rw [hF] at hm
  exact not_mem_empty _ hm

/-- Exclusion of counterexamples of order at most eleven, including isolated vertices. -/
theorem totalDomPoly_unimodal_of_order_le_eleven (hn : Fintype.card V ≤ 11) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  classical
  by_cases hG : ∀ v, ∃ w, G.Adj v w
  · exact totalDomPoly_unimodal_of_avoidingMode G
      (avoidingLayer_hasMode_of_card_le_eleven _ _ (card_le_univ _ |>.trans hn)
        (by rw [card_compl]; exact card_remainingNeighborhoods_le G)
        (fun _ => two_le_card_of_mem_remainingNeighborhoods G hG)
        (fun A hA x hx => mem_compl.mpr
          (fun hF => disjoint_left.mp ((mem_remainingNeighborhoods G).mp hA).2 hF hx)))
  · push_neg at hG
    obtain ⟨v, hv⟩ := hG
    exact totalDomPoly_unimodal_of_isolated G hv

/-- At order twelve, a counterexample can only occur with minimum degree at least
two, at least seven degree-two vertices, and a strict valley at rank four. -/
theorem totalDomPoly_order_twelve_reduction (hn : Fintype.card V ≤ 12)
    (h : ¬ ∃ m : ℕ, HasMode (totalDomPoly G).coeff m) :
    Fintype.card V = 12 ∧ forcedVertices G = ∅ ∧
      (∀ v, 2 ≤ (openNeighborhood G v).card) ∧
      7 ≤ ((univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)).card ∧
      (avoidingLayer (forcedVertices G)ᶜ (remainingNeighborhoods G) 4).card <
        (avoidingLayer (forcedVertices G)ᶜ (remainingNeighborhoods G) 3).card ∧
      (avoidingLayer (forcedVertices G)ᶜ (remainingNeighborhoods G) 4).card <
        (avoidingLayer (forcedVertices G)ᶜ (remainingNeighborhoods G) 5).card := by
  classical
  let U := (forcedVertices G)ᶜ
  let B := remainingNeighborhoods G
  have hG : ∀ v, ∃ w, G.Adj v w := by
    by_contra! hG
    obtain ⟨v, hv⟩ := hG
    exact h (totalDomPoly_unimodal_of_isolated G hv)
  have hBC : B.card ≤ U.card := by
    rw [show U.card = Fintype.card V - (forcedVertices G).card from card_compl _]
    exact card_remainingNeighborhoods_le G
  have hB : ∀ A ∈ B, 2 ≤ A.card := fun _ => two_le_card_of_mem_remainingNeighborhoods G hG
  have hBU : ∀ A ∈ B, A ⊆ U := fun A hA x hx => mem_compl.mpr
    (fun hF => disjoint_left.mp ((mem_remainingNeighborhoods G).mp hA).2 hF hx)
  have hU : U.card = 12 := by
    by_contra hu
    have hu' := (card_le_univ U).trans hn
    exact h (totalDomPoly_unimodal_of_avoidingMode G
      (avoidingLayer_hasMode_of_card_le_eleven U B (by omega) hBC hB hBU))
  have hn12 : Fintype.card V = 12 := by
    have := card_le_univ U
    omega
  have hF : forcedVertices G = ∅ := by
    apply card_eq_zero.mp
    have hc : U.card = Fintype.card V - (forcedVertices G).card := card_compl _
    omega
  have hvalley : (avoidingLayer U B 4).card < (avoidingLayer U B 3).card ∧
      (avoidingLayer U B 4).card < (avoidingLayer U B 5).card := by
    by_contra! hvalley
    exact h (totalDomPoly_unimodal_of_avoidingMode G
      (avoidingLayer_hasMode_of_card_twelve_of_no_middle_valley U B hU
        (by omega) hB hBU hvalley))
  exact ⟨hn12, hF, two_le_openNeighborhood_card_of_no_forced G hG hF,
    (seven_pairs_of_rank_four_drop U B hU (by omega) hB hBU hvalley.1).trans
      (card_remaining_pairs_le_card_degree_two G), hvalley⟩

/-- The rank test can use just the neighborhoods of the degree-two vertices.
The number of other vertices bounds the loss from larger neighborhoods. -/
theorem totalDomPoly_unimodal_of_order_twelve_pair_certificate
    (hn : Fintype.card V = 12)
    (hdegree : ∀ v, 2 ≤ (openNeighborhood G v).card)
    (hcert : let W := (univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)
      let D := W.image (openNeighborhood G)
      (avoidingLayer univ D 3).card ≤ 127 ∨
      (avoidingLayer univ D 3).card + 8 * (Fintype.card V - W.card) ≤
        (avoidingLayer univ D 4).card) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  classical
  let W := (univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)
  let D := W.image (openNeighborhood G)
  have hF : forcedVertices G = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨w, hw⟩ := (mem_forcedVertices G).mp hv
    have := hdegree w
    rw [hw, card_singleton] at this
    omega
  have hN : remainingNeighborhoods G = univ.image (openNeighborhood G) := by
    rw [remainingNeighborhoods, hF, filter_eq_self.mpr (fun s _ => disjoint_empty_left s)]
  let B := (univ : Finset V).image (openNeighborhood G)
  have hB : ∀ A ∈ B, 2 ≤ A.card := by
    intro A hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hA
    exact hdegree v
  have hCB : B.card ≤ 12 := card_image_le.trans_eq (card_univ.trans hn)
  have heq : B.filter (fun A => A.card = 2) = D := by
    ext A
    simp only [B, D, W, mem_filter, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨⟨v, hv⟩, hA⟩ => ⟨v, hv.symm ▸ hA, hv⟩,
      fun ⟨v, hv, hA⟩ => ⟨⟨v, hA⟩, hA ▸ hv⟩⟩
  have hBD : (B \ D).card ≤ Fintype.card V - W.card := by
    rw [← card_compl W]
    apply le_trans (card_le_card (t := Wᶜ.image (openNeighborhood G)) ?_) card_image_le
    intro A hA
    obtain ⟨hAB, hAD⟩ := mem_sdiff.mp hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hAB
    exact mem_image.mpr ⟨v, mem_compl.mpr (fun hv => hAD (mem_image_of_mem _ hv)), rfl⟩
  apply totalDomPoly_unimodal_of_avoidingMode G
  rw [hF, compl_empty, hN]
  apply avoidingLayer_hasMode_of_pair_certificate (card_univ.trans hn) hCB hB
    (fun A _ => subset_univ A)
  dsimp only
  rw [heq]
  change (avoidingLayer univ D 3).card ≤ 127 ∨
      (avoidingLayer univ D 3).card + 8 * (Fintype.card V - W.card) ≤
        (avoidingLayer univ D 4).card at hcert
  exact hcert.imp_right (fun h => (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hBD) _).trans h)

/-- The order-twelve cases with at most eight degree-two vertices follow
from the rank-four increment bound for forbidden pairs. -/
theorem totalDomPoly_unimodal_of_order_twelve_at_most_eight_degree_two
    (hn : Fintype.card V = 12) (hF : forcedVertices G = ∅)
    (hdegree : ∀ v, 2 ≤ (openNeighborhood G v).card)
    (hW : ((univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)).card ≤ 8) :
    ∃ m : ℕ, HasMode (totalDomPoly G).coeff m := by
  classical
  have hG : ∀ v, ∃ w, G.Adj v w := by
    intro v
    have hpos : 0 < (openNeighborhood G v).card := by have := hdegree v; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩
  apply totalDomPoly_unimodal_of_avoidingMode G
  rw [hF, compl_empty]
  apply avoidingLayer_hasMode_of_at_most_eight_pairs (card_univ.trans hn)
  · exact (card_remainingNeighborhoods_le G).trans (by omega)
  · exact fun _ => two_le_card_of_mem_remainingNeighborhoods G hG
  · exact fun A _ => subset_univ A
  · exact (card_remaining_pairs_le_card_degree_two G).trans hW

end TotalDomination

#print axioms TotalDomination.card_remainingNeighborhoods_le
#print axioms TotalDomination.two_le_card_of_mem_remainingNeighborhoods
#print axioms TotalDomination.coeff_eq_card_avoiding_neighborhoods

#print axioms TotalDomination.avoidingLayer_card_mul_le
#print axioms TotalDomination.totalDomPoly_unimodal_of_unforced_le_seven
#print axioms TotalDomination.avoidingLayer_next_le_of_small_rank
#print axioms TotalDomination.totalDomPoly_unimodal_of_order_le_ten

#print axioms TotalDomination.avoidingLayer_increment_bound
#print axioms TotalDomination.totalDomPoly_unimodal_of_order_le_eleven
#print axioms TotalDomination.totalDomPoly_order_twelve_reduction

#print axioms TotalDomination.totalDomPoly_unimodal_of_order_twelve_pair_certificate

#print axioms TotalDomination.totalDomPoly_unimodal_of_order_twelve_at_most_eight_degree_two
