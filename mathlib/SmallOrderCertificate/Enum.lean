import SmallOrderCounts

namespace TotalDomination.SmallOrder

private def mod5 : ℕ := base ^ 5

@[inline] private def mul5 (a b : ℕ) : ℕ := (a * b) % mod5

private theorem packedRank_mod5 (v r : ℕ) (hr : r < 5) :
    packedRank (v % mod5) r = packedRank v r := by
  have hpow : mod5 = base ^ r * (base * base ^ (4 - r)) := by
    dsimp only [mod5]
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [packedRank, packedRank, hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private def shapeTypesDesc (j n : ℕ) : List Shape :=
  (List.range n).reverse.flatMap fun t =>
    let k := t + 1
    let paths := (List.range j).flatMap fun a => (List.range j).flatMap fun b =>
      if a ≤ b ∧ (a ≠ b ∨ 2 ≤ k) then [.path a b k] else []
    if 3 ≤ k then .cycle k :: paths else paths

private theorem mem_shapeTypesDesc {j n : ℕ} {s : Shape}
    (hs : s.Valid j) (hl : s.length ≤ n) : s ∈ shapeTypesDesc j n := by
  rw [shapeTypesDesc, List.mem_flatMap]
  cases s with
  | path a b k =>
    obtain ⟨hab, hbj, hk, hloop⟩ := hs
    have hl' : k ≤ n := hl
    refine ⟨k - 1, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
    have hmem : Shape.path a b (k - 1 + 1) ∈
        ((List.range j).flatMap fun a => (List.range j).flatMap fun b =>
          if a ≤ b ∧ (a ≠ b ∨ 2 ≤ k - 1 + 1) then [Shape.path a b (k - 1 + 1)] else []) := by
      rw [List.mem_flatMap]
      refine ⟨a, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
      refine ⟨b, List.mem_range.mpr hbj, ?_⟩
      have hcond : a ≤ b ∧ (a ≠ b ∨ 2 ≤ k - 1 + 1) := by
        refine ⟨hab, ?_⟩
        by_cases h : a = b
        · exact Or.inr (by have := hloop h; omega)
        · exact Or.inl h
      rw [if_pos hcond]
      simp
    rw [show k - 1 + 1 = k by omega] at hmem ⊢
    dsimp only
    split_ifs
    · exact List.mem_cons_of_mem _ hmem
    · exact hmem
  | cycle k =>
    have h3 : 3 ≤ k := hs
    have hl' : k ≤ n := hl
    refine ⟨k - 1, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
    dsimp only
    rw [show k - 1 + 1 = k by omega, if_pos h3]
    simp

private theorem pos_of_mem_shapeTypesDesc {j n : ℕ} {s : Shape}
    (hs : s ∈ shapeTypesDesc j n) : 0 < s.length := by
  rw [shapeTypesDesc, List.mem_flatMap] at hs
  obtain ⟨t, _, ht⟩ := hs
  dsimp only at ht
  split_ifs at ht with h3
  · rcases List.mem_cons.mp ht with rfl | ht
    · change 0 < t + 1; omega
    · rw [List.mem_flatMap] at ht
      obtain ⟨a, _, ht⟩ := ht
      rw [List.mem_flatMap] at ht
      obtain ⟨b, _, ht⟩ := ht
      split_ifs at ht
      · have he : s = .path a b (t + 1) := by simpa using ht
        subst s; change 0 < t + 1; omega
      · simp at ht
  · rw [List.mem_flatMap] at ht
    obtain ⟨a, _, ht⟩ := ht
    rw [List.mem_flatMap] at ht
    obtain ⟨b, _, ht⟩ := ht
    split_ifs at ht
    · have he : s = .path a b (t + 1) := by simpa using ht
      subst s; change 0 < t + 1; omega
    · simp at ht

private def initAccM (j : ℕ) : List ℕ :=
  (masks j).map (fun bits => maskWeight bits % mod5)

private def checkLeafM (j : ℕ) (acc : List ℕ) : Bool :=
  let v := acc.sum % mod5
  let r3 := v / (base ^ 3) % base
  let r4 := v / (base ^ 4) % base
  (r3 <= 127) || (r3 + 8 * j <= r4)

private def checkLoopM (go : ℕ → List ℕ → Bool) (len : ℕ) (vals : List ℕ) :
    ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k + 1, rem, cur =>
    go rem cur &&
    if len ≤ rem then
      checkLoopM go len vals k (rem - len) (List.zipWith mul5 cur vals)
    else true

private def checkTreeM (j : ℕ) : List (ℕ × List ℕ) → ℕ → List ℕ → Bool
  | _, 0, acc => checkLeafM j acc
  | [], _, _ => true
  | (len, vals) :: ss, n, acc =>
    if n < len then checkTreeM j ss n acc
    else checkLoopM (checkTreeM j ss) len vals (n + 1) n acc

private def checkOrderM (j : ℕ) : Bool :=
  let ms := masks j
  let pre := (shapeTypesDesc j (12 - j)).map
    (fun s => (s.length, ms.map (fun bits => shapeValue bits s % mod5)))
  checkTreeM j pre (12 - j) (initAccM j)

private def accMatches (j : ℕ) (ps : List Shape) (acc : List ℕ) : Prop :=
  List.Forall₂
    (fun a bits => a % mod5 = (maskWeight bits * (ps.map (shapeValue bits)).prod) % mod5)
    acc (masks j)

private theorem accMatches_init (j : ℕ) : accMatches j [] (initAccM j) := by
  unfold accMatches initAccM
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr (fun bits _ => by simp [Nat.mod_mod])

private theorem accMatches_perm {j : ℕ} {ps qs : List Shape} {acc : List ℕ}
    (hp : ps.Perm qs) (h : accMatches j ps acc) : accMatches j qs acc :=
  h.imp (fun {a bits} ha => by rw [ha, (hp.map (shapeValue bits)).prod_eq])

private theorem accMatches_cons {j : ℕ} {s : Shape} {ps : List Shape} {acc : List ℕ}
    (h : accMatches j ps acc) :
    accMatches j (s :: ps)
      (List.zipWith mul5 acc ((masks j).map (fun bits => shapeValue bits s % mod5))) := by
  unfold accMatches at h ⊢
  generalize masks j = ms at h ⊢
  induction h with
  | nil => simp
  | @cons a bits acc' ms' ha _ ih =>
    refine List.Forall₂.cons ?_ ih
    simp only [mul5, List.map_cons, List.prod_cons]
    rw [Nat.mod_mod, Nat.mul_mod, ha, Nat.mod_mod, ← Nat.mul_mod]
    ring_nf

private theorem sum_mod_eq_packedCount_mod {j : ℕ} {ps : List Shape} {acc : List ℕ}
    (h : accMatches j ps acc) :
    acc.sum % mod5 = packedCount j ps % mod5 := by
  unfold packedCount
  unfold accMatches at h
  generalize masks j = ms at h ⊢
  induction h with
  | nil => simp
  | @cons a bits acc' ms' ha _ ih =>
    simp only [List.sum_cons, List.map_cons]
    rw [Nat.add_mod, ha, ih, ← Nat.add_mod]

private theorem pairCheck_of_checkLeafM {j : ℕ} {ps : List Shape} {acc : List ℕ}
    (hacc : accMatches j ps acc) (hleaf : checkLeafM j acc = true) :
    pairCheck j ps = true := by
  have hsum := sum_mod_eq_packedCount_mod hacc
  have h3 : acc.sum % mod5 / base ^ 3 % base = packedRank (packedCount j ps) 3 := by
    rw [hsum]
    exact packedRank_mod5 (packedCount j ps) 3 (by decide)
  have h4 : acc.sum % mod5 / base ^ 4 % base = packedRank (packedCount j ps) 4 := by
    rw [hsum]
    exact packedRank_mod5 (packedCount j ps) 4 (by decide)
  unfold checkLeafM at hleaf
  dsimp only at hleaf
  rw [h3, h4] at hleaf
  simpa only [pairCheck, Bool.or_eq_true, decide_eq_true_eq] using hleaf

private theorem checkLoopM_spec {j : ℕ} {go : ℕ → List ℕ → Bool} {s : Shape} :
    ∀ (k fuel rem : ℕ) (cur : List ℕ) (pre : List Shape),
      k < fuel → k * s.length ≤ rem → accMatches j pre cur →
      checkLoopM go s.length ((masks j).map (fun bits => shapeValue bits s % mod5)) fuel rem cur = true →
      ∃ cur', accMatches j (List.replicate k s ++ pre) cur' ∧ go (rem - k * s.length) cur' = true := by
  intro k
  induction k with
  | zero =>
    intro fuel rem cur pre hlt _ hacc hloop
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [checkLoopM, Bool.and_eq_true] at hloop
      exact ⟨cur, by simpa using hacc, by simpa using hloop.1⟩
  | succ k ih =>
    intro fuel rem cur pre hlt hle hacc hloop
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [checkLoopM, Bool.and_eq_true] at hloop
      have hlen : s.length ≤ rem := by
        rw [Nat.succ_mul] at hle
        omega
      rw [if_pos hlen] at hloop
      have hle' : k * s.length ≤ rem - s.length := by
        rw [Nat.succ_mul] at hle
        omega
      obtain ⟨cur', hacc', hgo⟩ :=
        ih fuel (rem - s.length) _ (s :: pre) (by omega) hle' (accMatches_cons hacc) hloop.2
      refine ⟨cur', ?_, ?_⟩
      · have hp : (List.replicate k s ++ s :: pre).Perm (List.replicate (k + 1) s ++ pre) := by
          rw [List.replicate_succ, List.cons_append]
          exact List.perm_middle
        exact accMatches_perm hp hacc'
      · rwa [Nat.sub_sub, Nat.add_comm, ← Nat.succ_mul] at hgo

private theorem shapeLists_zero_eq :
    ∀ (ts : List Shape) (qs : List Shape), qs ∈ shapeLists ts 0 → qs = [] := by
  intro ts
  induction ts with
  | nil =>
    intro qs hqs
    simpa [shapeLists] using hqs
  | cons t ts ih =>
    intro qs hqs
    simp only [shapeLists, Nat.zero_div, List.range_succ, List.range_zero, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_mul, Nat.sub_zero,
      List.replicate_zero, List.mem_map] at hqs
    obtain ⟨rest, hrest, rfl⟩ := hqs
    exact ih rest hrest

private theorem checkTreeM_spec (j : ℕ) :
    ∀ (ts : List Shape) (n : ℕ) (pre : List Shape) (acc : List ℕ),
      (∀ t ∈ ts, 0 < t.length) →
      accMatches j pre acc →
      checkTreeM j (ts.map (fun s => (s.length, (masks j).map (fun bits => shapeValue bits s % mod5)))) n acc = true →
      ∀ qs ∈ shapeLists ts n, pairCheck j (qs ++ pre) = true := by
  intro ts
  induction ts with
  | nil =>
    intro n pre acc _ hacc htree qs hqs
    simp only [shapeLists] at hqs
    split_ifs at hqs with hn
    · subst n
      have hnil : qs = [] := by simpa using hqs
      subst qs
      exact pairCheck_of_checkLeafM hacc (by simpa [checkTreeM] using htree)
    · simp at hqs
  | cons s ts ih =>
    intro n pre acc hpos hacc htree qs hqs
    have hspos : 0 < s.length := hpos s (by simp)
    have htspos : ∀ t ∈ ts, 0 < t.length := fun t ht => hpos t (by simp [ht])
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hnil := shapeLists_zero_eq (s :: ts) qs hqs
      subst qs
      exact pairCheck_of_checkLeafM hacc (by simpa [checkTreeM] using htree)
    · rw [shapeLists, List.mem_flatMap] at hqs
      obtain ⟨k, hk, hrest⟩ := hqs
      rw [List.mem_range] at hk
      rw [List.mem_map] at hrest
      obtain ⟨rest, hrest, rfl⟩ := hrest
      have hkle : k * s.length ≤ n := by
        have hk' : k ≤ n / s.length := by omega
        exact (Nat.le_div_iff_mul_le hspos).mp hk'
      have htree' : checkTreeM j ((s.length, (masks j).map (fun bits => shapeValue bits s % mod5)) ::
          ts.map (fun s => (s.length, (masks j).map (fun bits => shapeValue bits s % mod5)))) n acc = true := htree
      cases hne : n with
      | zero => omega
      | succ m =>
        rw [hne] at htree' hkle hrest hk
        simp only [checkTreeM] at htree'
        split_ifs at htree' with hlt
        · have hk0 : k = 0 := by
            by_contra h
            have : s.length ≤ k * s.length := Nat.le_mul_of_pos_left s.length (Nat.pos_of_ne_zero h)
            omega
          subst k
          simp only [Nat.zero_mul, Nat.sub_zero, List.replicate_zero, List.nil_append] at hrest ⊢
          exact ih (m + 1) pre acc htspos hacc htree' rest hrest
        · have hklt : k < m + 1 + 1 := by
            have := Nat.div_le_self (m + 1) s.length
            omega
          obtain ⟨cur', hacc', hgo⟩ :=
            checkLoopM_spec k (m + 1 + 1) (m + 1) acc pre hklt hkle hacc htree'
          have hpc := ih (m + 1 - k * s.length) (List.replicate k s ++ pre) cur' htspos hacc' hgo rest hrest
          have hp : (rest ++ (List.replicate k s ++ pre)).Perm ((List.replicate k s ++ rest) ++ pre) := by
            rw [← List.append_assoc]
            exact List.perm_append_comm.append_right pre
          rw [← pairCheck_perm j hp]
          exact hpc

private structure Vec8 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ

private def Vec8.toList (a : Vec8) : List ℕ :=
  [a.v0, a.v1, a.v2, a.v3, a.v4, a.v5, a.v6, a.v7]

private def Vec8.mul (a b : Vec8) : Vec8 :=
  ⟨mul5 a.v0 b.v0, mul5 a.v1 b.v1, mul5 a.v2 b.v2, mul5 a.v3 b.v3,
   mul5 a.v4 b.v4, mul5 a.v5 b.v5, mul5 a.v6 b.v6, mul5 a.v7 b.v7⟩

private def Vec8.sum (a : Vec8) : ℕ :=
  a.v0 + a.v1 + a.v2 + a.v3 + a.v4 + a.v5 + a.v6 + a.v7

private def checkLeaf3 (a : Vec8) : Bool :=
  let v := a.sum % mod5
  let r3 := v / (base ^ 3) % base
  let r4 := v / (base ^ 4) % base
  (r3 <= 127) || (r3 + 24 <= r4)

private def checkLoop3 (go : ℕ → Vec8 → Bool) (len : ℕ) (vals : Vec8) :
    ℕ → ℕ → Vec8 → Bool
  | 0, _, _ => true
  | k + 1, rem, cur =>
    go rem cur &&
    if len ≤ rem then
      checkLoop3 go len vals k (rem - len) (cur.mul vals)
    else true

private def checkTree3 : List (ℕ × Vec8) → ℕ → Vec8 → Bool
  | _, 0, acc => checkLeaf3 acc
  | [], _, _ => true
  | (len, vals) :: ss, n, acc =>
    if n < len then checkTree3 ss n acc
    else checkLoop3 (checkTree3 ss) len vals (n + 1) n acc

private def shapeVec8 (s : Shape) : Vec8 :=
  match (masks 3).map (fun bits => shapeValue bits s % mod5) with
  | [v0, v1, v2, v3, v4, v5, v6, v7] => ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def initVec8 : Vec8 :=
  match (masks 3).map (fun bits => maskWeight bits % mod5) with
  | [v0, v1, v2, v3, v4, v5, v6, v7] => ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def checkOrder3 : Bool :=
  let pre := (shapeTypesDesc 3 9).map (fun s => (s.length, shapeVec8 s))
  checkTree3 pre 9 initVec8

private theorem shapeVec8_toList (s : Shape) :
    (shapeVec8 s).toList = (masks 3).map (fun bits => shapeValue bits s % mod5) := by
  simp [shapeVec8, Vec8.toList, masks]

private theorem initVec8_toList : initVec8.toList = initAccM 3 := by
  decide

private theorem checkLeaf3_eq (a : Vec8) : checkLeaf3 a = checkLeafM 3 a.toList := by
  have hsum : a.sum = a.toList.sum := by
    simp [Vec8.sum, Vec8.toList, Nat.add_assoc]
  simp [checkLeaf3, checkLeafM, hsum]

private theorem checkLoop3_eq (go3 : ℕ → Vec8 → Bool) (goM : ℕ → List ℕ → Bool)
    (hgo : ∀ rem acc, go3 rem acc = goM rem acc.toList)
    (len : ℕ) (vals : Vec8) :
    ∀ k rem cur,
      checkLoop3 go3 len vals k rem cur =
        checkLoopM goM len vals.toList k rem cur.toList := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro rem cur
    simp only [checkLoop3, checkLoopM, hgo]
    split_ifs
    · have hmul : (cur.mul vals).toList = List.zipWith mul5 cur.toList vals.toList := rfl
      rw [ih, hmul]
    · rfl

private theorem checkTree3_eq :
    ∀ (ts : List Shape) (n : ℕ) (acc : Vec8),
      checkTree3 (ts.map (fun s => (s.length, shapeVec8 s))) n acc =
        checkTreeM 3 (ts.map (fun s => (s.length, (masks 3).map (fun bits => shapeValue bits s % mod5)))) n acc.toList := by
  intro ts
  induction ts with
  | nil =>
    intro n acc
    cases n with
    | zero => exact checkLeaf3_eq acc
    | succ n => rfl
  | cons s ts ih =>
    intro n acc
    cases n with
    | zero => exact checkLeaf3_eq acc
    | succ n =>
      simp only [List.map_cons, checkTree3, checkTreeM]
      split_ifs
      · exact ih (n + 1) acc
      · rw [checkLoop3_eq _ _ ih, shapeVec8_toList]

private theorem checkOrderM_0 : checkOrderM 0 = true := by decide
private theorem checkOrderM_1 : checkOrderM 1 = true := by decide
private theorem checkOrderM_2 : checkOrderM 2 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkOrder3_true : checkOrder3 = true := by decide

private theorem checkOrderM_3 : checkOrderM 3 = true := by
  have h := checkOrder3_true
  unfold checkOrder3 at h
  rw [checkTree3_eq, initVec8_toList] at h
  exact h

/-- Certified kernel enumeration: every valid multiset of paths and cycles on
at most three junctions with `12 - j` degree-two vertices passes `pairCheck`. -/
theorem pairCheck_of_valid (j : ℕ) (hj : j ≤ 3) (ps : List Shape)
    (hv : ∀ s ∈ ps, s.Valid j) (hsum : (ps.map Shape.length).sum = 12 - j) :
    pairCheck j ps = true := by
  have hcheck : checkOrderM j = true := by
    interval_cases j
    · exact checkOrderM_0
    · exact checkOrderM_1
    · exact checkOrderM_2
    · exact checkOrderM_3
  have hmem : ∀ s ∈ ps, s ∈ shapeTypesDesc j (12 - j) := by
    intro s hs
    have hle : s.length ≤ (ps.map Shape.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hs)
    exact mem_shapeTypesDesc (hv s hs) (hsum ▸ hle)
  have hpos : ∀ t ∈ shapeTypesDesc j (12 - j), 0 < t.length :=
    fun t ht => pos_of_mem_shapeTypesDesc ht
  obtain ⟨qs, hqs, hperm⟩ := shapeLists_covers (shapeTypesDesc j (12 - j)) ps hmem hpos
  rw [hsum] at hqs
  have hq := checkTreeM_spec j (shapeTypesDesc j (12 - j)) (12 - j) [] (initAccM j)
    hpos (accMatches_init j) hcheck qs hqs
  rw [List.append_nil] at hq
  rw [← pairCheck_perm j hperm]
  exact hq

#print axioms pairCheck_of_valid

end TotalDomination.SmallOrder
