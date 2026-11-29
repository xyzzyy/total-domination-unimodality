import SmallOrderCounts
import Mathlib.Data.List.NodupEquivFin

open Finset

namespace TotalDomination.SmallOrder

variable {V : Type*} [DecidableEq V]

def label12 (n : ℕ) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def Shape.realize (start : ℕ) : Shape → Piece (Fin 12)
  | .path a b k => .path (label12 a) ((List.range' start k).map label12) (label12 b)
  | .cycle k => .cycle (label12 start) ((List.range' (start + 1) (k - 1)).map label12)

/-- Generate the forbidden pairs of the pieces at successive positions. -/
def realizedPairs : ℕ → List Shape → List (Finset (Fin 12))
  | _, [] => []
  | start, s :: ss =>
    ((s.realize start).rows.map Prod.snd) ++ realizedPairs (start + s.length) ss

omit [DecidableEq V] in
private theorem map_headD {W : Type*} (f : V → W) (xs : List V) (a : V) :
    (xs.map f).headD (f a) = f (xs.headD a) := by cases xs <;> rfl

private theorem pathRows_map {W : Type*} [DecidableEq W] (e : V ↪ W)
    (a : V) (xs : List V) (b : V) :
    pathRows (e a) (xs.map e) (e b) =
      (pathRows a xs b).map (fun row => (e row.1, row.2.map e)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [pathRows, map_headD, ih]

def Piece.map {W : Type*} (e : V → W) : Piece V → Piece W
  | .path a xs b => .path (e a) (xs.map e) (e b)
  | .cycle a xs => .cycle (e a) (xs.map e)

theorem Piece.map_rows {W : Type*} [DecidableEq W] (e : V ↪ W) (p : Piece V) :
    (p.map e).rows = p.rows.map (fun row => (e row.1, row.2.map e)) := by
  cases p <;> simp [Piece.map, Piece.rows, pathRows_map, map_headD, List.getLastD_map]

omit [DecidableEq V] in
private theorem headD_append (xs ys : List V) (b : V) :
    (xs ++ ys).headD b = xs.headD (ys.headD b) := by cases xs <;> rfl

private theorem pathRows_append (a b : V) (xs ys : List V) :
    pathRows a (xs ++ ys) b =
      pathRows a xs (ys.headD b) ++ pathRows (xs.getLastD a) ys b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change (x, {a, (xs ++ ys).headD b}) :: pathRows x (xs ++ ys) b = _
    rw [headD_append, ih]
    simp only [pathRows, List.cons_append, List.getLastD_cons]

omit [DecidableEq V] in
private theorem getLastD_reverse (a : V) (xs : List V) :
    xs.reverse.getLastD a = xs.headD a := by
  simp [List.getLast?_eq_head?_reverse, List.headD_eq_head?_getD]

private theorem pathRows_reverse (a b : V) (xs : List V) :
    pathRows a xs.reverse b = (pathRows b xs a).reverse := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, pathRows_append, pathRows, ih, getLastD_reverse, Finset.pair_comm]

private def Piece.orient (label : V → ℕ) : Piece V → Piece V
  | .path a xs b => if label a ≤ label b then .path a xs b else .path b xs.reverse a
  | .cycle a xs => .cycle a xs

private theorem Piece.orient_rows (label : V → ℕ) (p : Piece V) :
    (p.orient label).rows.Perm p.rows := by
  cases p with
  | cycle => exact List.Perm.refl _
  | path a xs b =>
    simp only [Piece.orient]
    split
    · exact List.Perm.refl _
    · simp [Piece.rows, pathRows_reverse]

private theorem Piece.orient_vertices (label : V → ℕ) (p : Piece V) :
    (p.orient label).vertices.Perm p.vertices := by
  simpa only [Piece.rows_vertices] using (p.orient_rows label).map Prod.fst

omit [DecidableEq V] in
private theorem Piece.orient_valid (label : V → ℕ) (J : Finset V) (p : Piece V)
    (hp : p.Valid J) : (p.orient label).Valid J := by
  cases p with
  | cycle => exact hp
  | path a xs b =>
    simp only [Piece.orient]
    split
    · exact hp
    · obtain ⟨ha, hb, hxs, hlen⟩ := hp
      exact ⟨hb, ha, by simpa using hxs, fun he => by simpa using hlen he.symm⟩

def Piece.shape (label : V → ℕ) : Piece V → Shape
  | .path a xs b => .path (label a) (label b) xs.length
  | .cycle _ xs => .cycle (xs.length + 1)

omit [DecidableEq V] in
@[simp] theorem Piece.shape_length (label : V → ℕ) (p : Piece V) :
    (p.shape label).length = p.vertices.length := by cases p <;> rfl

end TotalDomination.SmallOrder

namespace TotalDomination.SmallOrder

variable {V : Type*} [DecidableEq V]

private theorem Piece.shape_valid (jl : List V) (p : Piece V)
    (hp : p.Valid jl.toFinset) :
    ((p.orient (fun a => jl.idxOf a)).shape (fun a => jl.idxOf a)).Valid
      jl.length := by
  cases p with
  | cycle a xs =>
    change 2 ≤ xs.length at hp
    change 3 ≤ xs.length + 1
    omega
  | path a xs b =>
    obtain ⟨ha, hb, hxs, hlen⟩ := hp
    have ha' := List.idxOf_lt_length (List.mem_toFinset.mp ha)
    have hb' := List.idxOf_lt_length (List.mem_toFinset.mp hb)
    have hpos := List.length_pos_of_ne_nil hxs
    simp only [Piece.orient]
    split
    · rename_i h
      exact ⟨h, hb', hpos, fun he => hlen ((List.idxOf_inj
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)).mp he)⟩
    · rename_i h
      have hba : jl.idxOf b ≤ jl.idxOf a := by omega
      exact ⟨hba, ha', by simpa only [Piece.shape, List.length_reverse] using hpos,
        fun he => by
          have hab := (List.idxOf_inj (List.mem_toFinset.mp hb) (List.mem_toFinset.mp ha)).mp he
          simpa only [Piece.shape, List.length_reverse] using hlen hab.symm⟩

private theorem map_eq_interval (e : V ≃ Fin 12) (pre xs post : List V)
    (hnd : (pre ++ xs ++ post).Nodup)
    (he : ∀ a, (e a).val = (pre ++ xs ++ post).idxOf a) :
    xs.map e = (List.range' pre.length xs.length).map label12 := by
  apply List.ext_getElem
  · simp
  · intro i hl hr
    simp only [List.length_map] at hl
    have hpos : pre.length + i < (pre ++ xs ++ post).length := by
      simp only [List.length_append]
      omega
    have hget : (pre ++ xs ++ post)[pre.length + i] = xs[i] := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simp
    have hidx := List.idxOf_getElem hnd (pre.length + i) hpos
    rw [hget] at hidx
    have hlt : pre.length + i < 12 := by
      have := (e xs[i]).isLt
      rw [he, hidx] at this
      exact this
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    apply Fin.ext
    change (e xs[i]).val = (pre.length + i) % 12
    rw [Nat.mod_eq_of_lt hlt, he, hidx]

private theorem realizedPairs_of_pieces (e : V ≃ Fin 12) (jl : List V) (ps : List (Piece V))
    (pre : List V) (hpre : (pre ++ ps.flatMap Piece.vertices).Nodup)
    (he : ∀ a, (e a).val = (pre ++ ps.flatMap Piece.vertices).idxOf a)
    (hj : ∀ a ∈ jl, e a = label12 (jl.idxOf a))
    (hp : ∀ p ∈ ps, p.Valid jl.toFinset) :
    realizedPairs pre.length (ps.map (Piece.shape (fun a => jl.idxOf a))) =
      (ps.flatMap (fun p => p.rows.map Prod.snd)).map (fun S => S.map e.toEmbedding) := by
  induction ps generalizing pre with
  | nil => rfl
  | cons p ps ih =>
    have hn : (pre ++ p.vertices ++ ps.flatMap Piece.vertices).Nodup := by
      simpa [List.append_assoc] using hpre
    have he' : ∀ a, (e a).val = (pre ++ p.vertices ++ ps.flatMap Piece.vertices).idxOf a := by
      simpa [List.append_assoc] using he
    have hinterval := map_eq_interval e pre p.vertices (ps.flatMap Piece.vertices) hn he'
    have hrest := ih (pre ++ p.vertices) hn he' (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hone : (p.shape (fun a => jl.idxOf a)).realize pre.length =
        p.map e.toEmbedding := by
      have hvalid := hp p List.mem_cons_self
      cases p with
      | path a xs b =>
        have ha := List.mem_toFinset.mp hvalid.1
        have hb := List.mem_toFinset.mp hvalid.2.1
        change (xs.map e) = (List.range' pre.length xs.length).map label12 at hinterval
        simp only [Piece.shape, Shape.realize, Piece.map]
        change Piece.path (label12 (jl.idxOf a)) ((List.range' pre.length xs.length).map label12)
          (label12 (jl.idxOf b)) = Piece.path (e a) (xs.map e) (e b)
        rw [hinterval, hj a ha, hj b hb]
      | cycle a xs =>
        change ((a :: xs).map e) =
          (List.range' pre.length (xs.length + 1)).map label12 at hinterval
        simp only [List.range'_succ, List.map_cons, List.cons.injEq] at hinterval
        simp only [Piece.shape, Shape.realize, Piece.map, Nat.add_sub_cancel]
        change Piece.cycle (label12 pre.length)
          ((List.range' (pre.length + 1) xs.length).map label12) =
          Piece.cycle (e a) (xs.map e)
        rw [hinterval.1, hinterval.2]
    simp only [List.map_cons, realizedPairs, Piece.shape_length, ← List.length_append,
      hrest, hone, List.flatMap_cons, List.map_append, List.map_map]
    rw [Piece.map_rows e.toEmbedding, List.map_map]
    rfl

theorem exists_realizedPairs {J W : Finset V} [Fintype V]
    (h12 : Fintype.card V = 12) (hJ : J = Wᶜ)
    (ps : List (Piece V)) (hnd : (ps.flatMap Piece.vertices).Nodup)
    (hW : (ps.flatMap Piece.vertices).toFinset = W) (hp : ∀ p ∈ ps, p.Valid J) :
    ∃ (e : V ≃ Fin 12) (ss : List Shape),
      (∀ s ∈ ss, s.Valid J.card) ∧
      (ss.map Shape.length).sum = 12 - J.card ∧
      (realizedPairs J.card ss).toFinset =
        ((ps.flatMap (fun p => p.rows.map Prod.snd)).toFinset.image
          (fun S => S.map e.toEmbedding)) := by
  classical
  let jl := J.toList
  let label := fun a => jl.idxOf a
  let qs := ps.map (Piece.orient label)
  have hverts : (qs.flatMap Piece.vertices).Perm (ps.flatMap Piece.vertices) := by
    simp only [qs, List.flatMap_map]
    exact List.Perm.flatMap_left ps (fun p _ => p.orient_vertices label)
  have hrows : (qs.flatMap (fun p => p.rows.map Prod.snd)).Perm
      (ps.flatMap (fun p => p.rows.map Prod.snd)) := by
    simp only [qs, List.flatMap_map]
    exact List.Perm.flatMap_left ps (fun p _ => (p.orient_rows label).map Prod.snd)
  have hqv : ∀ p ∈ qs, p.Valid jl.toFinset := by
    intro p hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact r.orient_valid label _ (by simpa [jl] using hp r hr)
  have hqs : ∀ p ∈ qs, (p.shape label).Valid jl.length := by
    intro p hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact r.shape_valid jl (by simpa [jl] using hp r hr)
  let l := jl ++ qs.flatMap Piece.vertices
  have hqW : (qs.flatMap Piece.vertices).toFinset = W := by
    ext a
    rw [List.mem_toFinset, hverts.mem_iff, ← List.mem_toFinset, hW]
  have hl : l.Nodup := by
    refine List.nodup_append.mpr ⟨J.nodup_toList, hverts.nodup_iff.mpr hnd, ?_⟩
    intro a haj haw
    have hJ' : a ∉ W := mem_compl.mp (hJ ▸ Finset.mem_toList.mp haj)
    exact hJ' (hqW ▸ List.mem_toFinset.mpr haw)
  have hall : ∀ a : V, a ∈ l := by
    intro a
    by_cases hw : a ∈ W
    · exact List.mem_append_right _ (List.mem_toFinset.mp (hqW.symm ▸ hw))
    · exact List.mem_append_left _ (Finset.mem_toList.mpr (hJ.symm ▸ mem_compl.mpr hw))
  have hL : l.length = 12 := by
    rw [← List.toFinset_card_of_nodup hl, show l.toFinset = univ by ext a; simp [hall], card_univ, h12]
  let e : V ≃ Fin 12 := (List.Nodup.getEquivOfForallMemList l hl hall).symm.trans (finCongr hL)
  have he : ∀ a, (e a).val = l.idxOf a := fun _ => rfl
  have hej : ∀ a ∈ jl, e a = label12 (jl.idxOf a) := by
    intro a haj
    apply Fin.ext
    rw [he, List.idxOf_append_of_mem haj]
    exact (Nat.mod_eq_of_lt (by
      have := (e a).isLt
      rw [he, List.idxOf_append_of_mem haj] at this
      exact this)).symm
  have hjl : jl.length = J.card := Finset.length_toList _
  refine ⟨e, qs.map (Piece.shape label), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    simpa only [hjl] using hqs p hp
  · rw [List.map_map]
    have hm : qs.map (Shape.length ∘ Piece.shape label) =
        qs.map (fun p => p.vertices.length) := List.map_congr_left (fun p _ => p.shape_length label)
    rw [hm]
    have hlen := List.length_flatMap (l := qs) (f := Piece.vertices)
    change (qs.flatMap Piece.vertices).length = (qs.map (fun p => p.vertices.length)).sum at hlen
    rw [← hlen]
    have hL' : jl.length + (qs.flatMap Piece.vertices).length = 12 := by
      simpa only [l, List.length_append] using hL
    omega
  · rw [← hjl, realizedPairs_of_pieces e jl qs jl hl he hej hqv]
    ext S
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    exact exists_congr (fun _ => and_congr_left (fun _ => hrows.mem_iff))

end TotalDomination.SmallOrder

namespace TotalDomination.SmallOrder

open TotalDomination.NeighborhoodCover

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem avoidingLayer_card_map {Z : Type*} [Fintype Z] [DecidableEq Z]
    (e : V ≃ Z) (B : Finset (Finset V)) (r : ℕ) :
    (avoidingLayer (univ : Finset Z) (B.image (fun A => A.map e.toEmbedding)) r).card =
      (avoidingLayer univ B r).card := by
  classical
  symm
  apply card_equiv e.finsetCongr
  intro T
  simp only [mem_avoidingLayer, subset_univ, true_and, Equiv.finsetCongr_apply, card_map,
    mem_image]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h D hD
    obtain ⟨A, hA, rfl⟩ := hD
    exact fun hs => h A hA (map_subset_map.mp hs)
  · intro h A hA hs
    exact h _ ⟨A, hA, rfl⟩ (map_subset_map.mpr hs)

/-- The forbidden pairs of a graph of order twelve are the pairs generated by
a list of path and cycle shapes. Relabeling preserves each rank count. -/
theorem exists_order_twelve_pair_shapes (G : SimpleGraph V) [DecidableRel G.Adj]
    (h12 : Fintype.card V = 12) :
    let W := (univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)
    let D := W.image (openNeighborhood G)
    let j := Fintype.card V - W.card
    ∃ ss : List Shape, (∀ s ∈ ss, s.Valid j) ∧
      (ss.map Shape.length).sum = 12 - j ∧
      ∀ r, (avoidingLayer univ (realizedPairs j ss).toFinset r).card =
        (avoidingLayer univ D r).card := by
  classical
  let W := (univ : Finset V).filter (fun v => (openNeighborhood G v).card = 2)
  let J := Wᶜ
  let D := W.image (openNeighborhood G)
  dsimp only
  rw [← card_compl W]
  change ∃ ss : List Shape, (∀ s ∈ ss, s.Valid J.card) ∧
    (ss.map Shape.length).sum = 12 - J.card ∧
    ∀ r, (avoidingLayer univ (realizedPairs J.card ss).toFinset r).card =
      (avoidingLayer univ D r).card
  obtain ⟨ps, hnd, hW, hp, hrows⟩ :=
    exists_degree_two_pieces G J W disjoint_compl_right (fun v hv => (mem_filter.mp hv).2)
      (fun _ _ w _ => by by_cases hw : w ∈ W <;> simp [J, hw])
  have hD : (ps.flatMap (fun p => p.rows.map Prod.snd)).toFinset = D := by
    ext A
    simp only [D, List.mem_toFinset, List.mem_flatMap, List.mem_map, mem_image]
    constructor
    · rintro ⟨p, hp, ⟨v, S⟩, hr, rfl⟩
      refine ⟨v, ?_, hrows p hp (v, S) hr⟩
      rw [← hW, List.mem_toFinset, List.mem_flatMap]
      refine ⟨p, hp, ?_⟩
      rw [← p.rows_vertices, List.mem_map]
      exact ⟨(v, S), hr, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rw [← hW, List.mem_toFinset, List.mem_flatMap] at hv
      obtain ⟨p, hp, hv⟩ := hv
      rw [← p.rows_vertices, List.mem_map] at hv
      obtain ⟨⟨x, S⟩, hr, hv⟩ := hv
      change x = v at hv
      subst x
      exact ⟨p, hp, (v, S), hr, (hrows p hp (v, S) hr).symm⟩
  obtain ⟨e, ss, hv, hs, hr⟩ := exists_realizedPairs h12 (rfl : J = Wᶜ) ps hnd hW hp
  rw [hD] at hr
  exact ⟨ss, hv, hs, fun r => by rw [hr, avoidingLayer_card_map]⟩

#print axioms exists_order_twelve_pair_shapes

end TotalDomination.SmallOrder
