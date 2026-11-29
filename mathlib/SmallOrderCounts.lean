import SmallOrderPieces

namespace TotalDomination.SmallOrder

/-- A path needs only the labels of its endpoints and its internal vertex
count. A cycle needs only its length. -/
inductive Shape where
  | path (a b length : ℕ)
  | cycle (length : ℕ)
  deriving DecidableEq, Repr

def Shape.length : Shape → ℕ
  | .path _ _ k | .cycle k => k

def Shape.Valid (j : ℕ) : Shape → Prop
  | .path a b k => a ≤ b ∧ b < j ∧ 1 ≤ k ∧ (a = b → 2 ≤ k)
  | .cycle k => 3 ≤ k

def shapeTypes (j : ℕ) : List Shape :=
  ((List.range j).flatMap fun a => (List.range j).flatMap fun b =>
    if a ≤ b then (List.range 12).filterMap (fun t =>
      if a = b ∧ t = 0 then none else some (.path a b (t + 1)))
    else []) ++ (List.range 10).map (fun t => .cycle (t + 3))

theorem mem_shapeTypes {j : ℕ} {s : Shape} (hs : s.Valid j) (hl : s.length ≤ 12) :
    s ∈ shapeTypes j := by
  cases s with
  | path a b k =>
    obtain ⟨hab, hbj, hk, hloop⟩ := hs
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    refine ⟨b, List.mem_range.mpr hbj, ?_⟩
    rw [if_pos hab]
    apply List.mem_filterMap.mpr
    have hl' : k ≤ 12 := hl
    refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [if_neg (fun h => by have := hloop h.1; omega), show k - 1 + 1 = k by omega]
  | cycle k =>
    have h3 : 3 ≤ k := hs
    have h12 : k ≤ 12 := hl
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨k - 3, List.mem_range.mpr (by omega), by
      rw [show k - 3 + 3 = k by omega]⟩

/-- Every way to use exactly the specified number of vertices in the given
piece types, with repetitions allowed. -/
def shapeLists : List Shape → ℕ → List (List Shape)
  | [], n => if n = 0 then [[]] else []
  | s :: ss, n =>
    (List.range (n / s.length + 1)).flatMap fun k =>
      (shapeLists ss (n - k * s.length)).map (fun rest => List.replicate k s ++ rest)

theorem shapeLists_covers (ts ps : List Shape)
    (h : ∀ p ∈ ps, p ∈ ts) (hpos : ∀ t ∈ ts, 0 < t.length) :
    ∃ qs ∈ shapeLists ts (ps.map Shape.length).sum, qs.Perm ps := by
  induction ts generalizing ps with
  | nil =>
    have he : ps = [] := by cases ps with
      | nil => rfl
      | cons p ps => exact (List.not_mem_nil (h p (by simp))).elim
    subst ps
    exact ⟨[], by simp [shapeLists], .nil⟩
  | cons t ts ih =>
    let yes := ps.filter (fun p => decide (p = t))
    let no := ps.filter (fun p => !decide (p = t))
    have hp : (yes ++ no).Perm ps := List.filter_append_perm _ _
    have ht : ∀ p ∈ yes, p = t := by simp [yes]
    have he : yes = List.replicate yes.length t :=
      List.eq_replicate_iff.mpr ⟨rfl, ht⟩
    have hno : ∀ p ∈ no, p ∈ ts := by
      intro p hp
      obtain ⟨hp, hn⟩ := List.mem_filter.mp hp
      rcases List.mem_cons.mp (h p hp) with rfl | hm
      · simp at hn
      · exact hm
    obtain ⟨rs, hrs, hperm⟩ := ih no hno (fun t ht => hpos t (by simp [ht]))
    have hs := (hp.map Shape.length).sum_eq
    rw [List.map_append, List.sum_append, he, List.map_replicate, List.sum_replicate] at hs
    simp only [smul_eq_mul] at hs
    have hle : yes.length * t.length ≤ (ps.map Shape.length).sum := by omega
    have hk : yes.length ≤ (ps.map Shape.length).sum / t.length :=
      (Nat.le_div_iff_mul_le (hpos t (by simp))).mpr hle
    refine ⟨List.replicate yes.length t ++ rs, ?_, ?_⟩
    · rw [shapeLists]
      apply List.mem_flatMap.mpr
      refine ⟨yes.length, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨rs, ?_, rfl⟩⟩
      rwa [show (ps.map Shape.length).sum - yes.length * t.length = (no.map Shape.length).sum by omega]
    · rw [← he]
      exact (hperm.append_left yes).trans hp

def base : ℕ := 8192

def pathAllowed : Bool → List Bool → Bool → Bool
  | _, [], _ => true
  | a, x :: xs, b => !(a && xs.headD b) && pathAllowed x xs b

def cycleAllowed : List Bool → Bool
  | [] => false
  | a :: xs => !(xs.headD a && xs.getLastD a) && pathAllowed a xs a

def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).flatMap (fun xs => [false :: xs, true :: xs])

def maskWeight (xs : List Bool) : ℕ :=
  base ^ xs.countP id

def pathValue (k : ℕ) (a b : Bool) : ℕ :=
  ((masks k).map fun xs => if pathAllowed a xs b then maskWeight xs else 0).sum

def cycleValue (k : ℕ) : ℕ :=
  ((masks k).map fun xs => if cycleAllowed xs then maskWeight xs else 0).sum

def path00Table : Array ℕ := #[
  1,
  8193,
  67125249,
  134242305,
  268468225,
  1099981430785,
  4506898900500481,
  13517946781491201,
  40545592262328321,
  110779565626238246913,
  302674383961096525529089,
  1210180585571240244240385,
  4838655424113427580289025]

def path01Table : Array ℕ := #[
  1,
  8193,
  8193,
  16385,
  134242305,
  550024282113,
  1099981430785,
  3299273129985,
  13517946781491201,
  36934033739681431553,
  110779565626238246913,
  442929057439231852545,
  1210180585571240244240385]

def path11Table : Array ℕ := #[
  1,
  0,
  1,
  16385,
  67125249,
  67133441,
  268468225,
  1649737244673,
  4506898900500481,
  9014347154120705,
  40545592262328321,
  147673053773657350145,
  302674383961096525529089]

def cycleTable : Array ℕ := #[
  0,
  1,
  1,
  24577,
  268468225,
  335585281,
  604028929,
  3849230278657,
  18023195944747009,
  40548891132764161,
  112617480823848961,
  406076109935266062337,
  1210254458127473411457025]

def fastPath (k : ℕ) (a b : Bool) : ℕ :=
  if a && b then path11Table[k]?.getD 0
  else if a || b then path01Table[k]?.getD 0
  else path00Table[k]?.getD 0

def fastCycle (k : ℕ) : ℕ := cycleTable[k]?.getD 0

def shapeValue (bits : List Bool) : Shape → ℕ
  | .path a b k => fastPath k (bits[a]?.getD false) (bits[b]?.getD false)
  | .cycle k => fastCycle k

def packedCount (j : ℕ) (ps : List Shape) : ℕ :=
  ((masks j).map fun bits => maskWeight bits * (ps.map (shapeValue bits)).prod).sum

def packedRank (value r : ℕ) : ℕ := value / base ^ r % base

def pairCheck (j : ℕ) (ps : List Shape) : Bool :=
  let value := packedCount j ps
  let r3 := packedRank value 3
  decide (r3 ≤ 127) || decide (r3 + 8 * j ≤ packedRank value 4)

theorem pairCheck_perm (j : ℕ) {ps qs : List Shape} (h : ps.Perm qs) :
    pairCheck j ps = pairCheck j qs := by
  have hp : packedCount j ps = packedCount j qs := by
    unfold packedCount
    congr 1
    apply List.map_congr_left
    intro bits _
    rw [(h.map (shapeValue bits)).prod_eq]
  simp only [pairCheck, hp]

def checkOrder (j : ℕ) : Bool :=
  (shapeLists (shapeTypes j) (12 - j)).all (pairCheck j)

end TotalDomination.SmallOrder
