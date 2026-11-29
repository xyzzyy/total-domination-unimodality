import SmallOrderReduction

open Finset
open TotalDomination.NeighborhoodCover

namespace TotalDomination.SmallOrder

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Rows of the adjacency matrix for the internal vertices of a path. -/
def pathRows : V → List V → V → List (V × Finset V)
  | _, [], _ => []
  | p, x :: xs, b => (x, {p, xs.headD b}) :: pathRows x xs b

/-- The neighbors of each vertex in `W` belong to `W` or to the boundary `J`.
One vertex may also have a specified predecessor outside these sets. -/
private def PathBoundary (W J : Finset V) (p x : V) : Prop :=
  ∀ v ∈ W, ∀ w, G.Adj v w → w ∈ W ∨ w ∈ J ∨ (v = x ∧ w = p)

private def ClosedWithBoundary (W J : Finset V) : Prop :=
  ∀ v ∈ W, ∀ w, G.Adj v w → w ∈ W ∨ w ∈ J

private theorem other_neighbor {p x : V} (hp : G.Adj x p)
    (hx : (openNeighborhood G x).card = 2) :
    ∃ y, y ≠ p ∧ openNeighborhood G x = {p, y} := by
  have hp' : p ∈ openNeighborhood G x := (G.mem_neighborFinset x p).mpr hp
  have hcard : ((openNeighborhood G x).erase p).card = 1 := by
    rw [card_erase_of_mem hp', hx]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have hmem : y ∈ (openNeighborhood G x).erase p := by simp [hy]
  exact ⟨y, (mem_erase.mp hmem).1, by rw [← insert_erase hp', hy]⟩

private theorem adjacency_of_rows {v a b : V}
    (h : openNeighborhood G v = {a, b}) {w : V} :
    G.Adj v w ↔ w = a ∨ w = b := by
  rw [← G.mem_neighborFinset]
  change w ∈ openNeighborhood G v ↔ _
  simp [h]

private theorem path_extract (J W : Finset V)
    (hJ : Disjoint W J)
    (hdeg : ∀ v ∈ W, (openNeighborhood G v).card = 2)
    {p x : V} (hp : p ∉ W) (hx : x ∈ W) (hpx : G.Adj p x)
    (hboundary : PathBoundary G W J p x) :
    ∃ (xs : List V) (b : V), xs.head? = some x ∧ xs.Nodup ∧ xs.toFinset ⊆ W ∧ b ∈ J ∧
      (∀ row ∈ pathRows p xs b, openNeighborhood G row.1 = row.2) ∧
      (∀ z, xs.getLast? = some z → G.Adj z b) ∧
      (b = p → 2 ≤ xs.length) ∧ ClosedWithBoundary G (W \ xs.toFinset) J := by
  classical
  generalize hn : W.card = n
  induction n using Nat.strong_induction_on generalizing W p x with
  | h n ih =>
    obtain ⟨y, hyp, hneigh⟩ := other_neighbor G hpx.symm (hdeg x hx)
    have hyv : G.Adj x y := (adjacency_of_rows G hneigh).mpr (Or.inr rfl)
    rcases hboundary x hx y hyv with hy | hy | hbad
    · have hxy : x ≠ y := hyv.ne
      let W' := W.erase x
      have hW' : W'.card < n := by rw [← hn, card_erase_of_mem hx]; have := card_pos.mpr ⟨x, hx⟩; omega
      have hy' : y ∈ W' := mem_erase.mpr ⟨hxy.symm, hy⟩
      have hJ' : Disjoint W' J := hJ.mono_left (erase_subset _ _)
      have hb' : PathBoundary G W' J x y := by
        intro v hv w hvw
        have hvW := (mem_erase.mp hv).2
        rcases hboundary v hvW w hvw with hw | hw | he
        · by_cases hwx : w = x
          · subst w
            rcases (adjacency_of_rows G hneigh).mp hvw.symm with hvp | hvy
            · exact (hp (hvp ▸ hvW)).elim
            · exact Or.inr (Or.inr ⟨hvy, rfl⟩)
          · exact Or.inl (mem_erase.mpr ⟨hwx, hw⟩)
        · exact Or.inr (Or.inl hw)
        · exact ((mem_erase.mp hv).1 he.1).elim
      obtain ⟨xs, b, hhead, hnodup, hsub, hb, hrows, hlast, -, hclosed⟩ :=
        ih W'.card hW' W' hJ' (fun v hv => hdeg v ((mem_erase.mp hv).2))
          (not_mem_erase _ _) hy' hyv hb' rfl
      have hxs : xs ≠ [] := by
        rintro rfl
        simp at hhead
      refine ⟨x :: xs, b, rfl, List.nodup_cons.mpr ⟨fun h => not_mem_erase _ _
          (hsub (List.mem_toFinset.mpr h)), hnodup⟩, ?_, hb, ?_, ?_, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact insert_subset hx (hsub.trans (erase_subset _ _))
      · intro row hr
        rw [pathRows, List.mem_cons] at hr
        rcases hr with rfl | hr
        · change openNeighborhood G x = {p, xs.headD b}
          rw [List.headD_eq_head?_getD, hhead]
          exact hneigh
        · exact hrows row hr
      · intro z hz
        cases xs with
        | nil => contradiction
        | cons => exact hlast z (by simpa only [List.getLast?_cons_cons] using hz)
      · intro _
        cases xs with
        | nil => contradiction
        | cons => simp
      · have heq : W \ (x :: xs).toFinset = W' \ xs.toFinset := by
          ext v
          simp only [List.toFinset_cons, mem_sdiff, mem_insert, not_or, W', mem_erase]
          tauto
        rw [heq]
        exact hclosed
    · refine ⟨[x], y, rfl, by simp, by simpa, hy, ?_, ?_, ?_, ?_⟩
      · intro row hr
        have he : row = (x, {p, y}) := by simpa [pathRows] using hr
        subst row
        exact hneigh
      · intro z hz
        have hz' : x = z := by simpa using hz
        exact hz' ▸ hyv
      · intro he
        exact (hyp he).elim
      · intro v hv w hvw
        have hvW := (mem_sdiff.mp hv).1
        have hvx : v ≠ x := by
          simpa using (mem_sdiff.mp hv).2
        rcases hboundary v hvW w hvw with hw | hw | hbad
        · by_cases hxe : w = x
          · subst w
            rcases (adjacency_of_rows G hneigh).mp hvw.symm with hvp | hvy
            · exact (hp (hvp ▸ hvW)).elim
            · exact ((disjoint_left.mp hJ) hvW (hvy.symm ▸ hy)).elim
          · exact Or.inl (mem_sdiff.mpr ⟨hw, by simpa using hxe⟩)
        · exact Or.inr hw
        · exact (hvx hbad.1).elim
    · exact (hyp hbad.2).elim

/-- Degree-two vertices in a path between junctions or in a cycle component. -/
inductive Piece (V : Type*) where
  | path (first : V) (inside : List V) (last : V)
  | cycle (first : V) (rest : List V)

def Piece.vertices : Piece V → List V
  | .path _ xs _ => xs
  | .cycle x xs => x :: xs

def Piece.rows : Piece V → List (V × Finset V)
  | .path a xs b => pathRows a xs b
  | .cycle a xs => (a, {xs.headD a, xs.getLastD a}) :: pathRows a xs a

def Piece.Valid (J : Finset V) : Piece V → Prop
  | .path a xs b => a ∈ J ∧ b ∈ J ∧ xs ≠ [] ∧ (a = b → 2 ≤ xs.length)
  | .cycle _ xs => 2 ≤ xs.length

omit [Fintype V] in
private theorem pathRows_vertices (a b : V) (xs : List V) :
    (pathRows a xs b).map Prod.fst = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [pathRows, ih]

omit [Fintype V] in
theorem Piece.rows_vertices (P : Piece V) : P.rows.map Prod.fst = P.vertices := by
  cases P <;> simp [rows, vertices, pathRows_vertices]

omit [Fintype V] [DecidableEq V] in
private theorem Piece.vertices_nonempty {J : Finset V} {P : Piece V}
    (h : P.Valid J) : P.vertices ≠ [] := by
  cases P with
  | path a xs b => exact h.2.2.1
  | cycle => simp [vertices]

private theorem piece_extract (J W : Finset V) (hWJ : Disjoint W J) (hne : W.Nonempty)
    (hdegree : ∀ v ∈ W, (openNeighborhood G v).card = 2)
    (hclosed : ClosedWithBoundary G W J) :
    ∃ P : Piece V, P.Valid J ∧ P.vertices.Nodup ∧ P.vertices.toFinset ⊆ W ∧
      (∀ row ∈ P.rows, openNeighborhood G row.1 = row.2) ∧
      ClosedWithBoundary G (W \ P.vertices.toFinset) J := by
  classical
  by_cases hedge : ∃ a ∈ J, ∃ x ∈ W, G.Adj a x
  · obtain ⟨a, ha, x, hx, hax⟩ := hedge
    obtain ⟨xs, b, hhead, hnodup, hsub, hb, hrows, -, hlen, hclosed'⟩ :=
      path_extract G J W hWJ hdegree (fun h => disjoint_left.mp hWJ h ha)
        hx hax (fun v hv w hvw => (hclosed v hv w hvw).imp_right Or.inl)
    refine ⟨.path a xs b, ⟨ha, hb, ?_, fun he => hlen he.symm⟩, hnodup, hsub, hrows, hclosed'⟩
    rintro rfl
    simp at hhead
  · have hzero : ∀ v ∈ W, ∀ w, G.Adj v w → w ∈ W := by
      intro v hv w hvw
      rcases hclosed v hv w hvw with hw | hw
      · exact hw
      · exact (hedge ⟨w, hw, v, hv, hvw.symm⟩).elim
    obtain ⟨a, ha⟩ := hne
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (openNeighborhood G a).card by rw [hdegree a ha]; decide)
    have hap := (G.mem_neighborFinset a p).mp hp
    let W' := W.erase a
    have hW'a : Disjoint W' {a} := disjoint_left.mpr (fun _ hv hs =>
      (mem_erase.mp hv).1 (mem_singleton.mp hs))
    have hp' : p ∈ W' := mem_erase.mpr ⟨hap.ne.symm, hzero a ha p hap⟩
    have hb' : PathBoundary G W' {a} a p := by
      intro v hv w hvw
      by_cases hwa : w = a
      · exact Or.inr (Or.inl (mem_singleton.mpr hwa))
      · exact Or.inl (mem_erase.mpr ⟨hwa, hzero v (mem_erase.mp hv).2 w hvw⟩)
    obtain ⟨xs, b, hhead, hnd, hsub, hb, hrows, hlast, hlen, hclosed'⟩ :=
      path_extract G {a} W' hW'a (fun v hv => hdegree v (mem_erase.mp hv).2)
        (not_mem_erase _ _) hp' hap hb'
    have hb' : b = a := mem_singleton.mp hb
    subst b
    have hlen' := hlen rfl
    have hxs : xs ≠ [] := by
      rintro rfl
      simp at hhead
    let q := xs.getLast hxs
    have hq : xs.getLast? = some q := List.getLast?_eq_getLast hxs
    have hqmem : q ∈ xs := List.getLast_mem _
    have hqa := hlast q hq
    have hpq : p ≠ q := by
      intro he
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hq
      cases ys with
      | nil => simp [hys] at hlen'
      | cons y ys =>
        rw [hys] at hhead hnd
        have hye : y = p := by simpa using hhead
        subst y
        exact (List.nodup_cons.mp hnd).1 (by simp [he])
    have haRow : openNeighborhood G a = {p, q} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hp
        · obtain rfl := mem_singleton.mp hz
          exact (G.mem_neighborFinset a q).mpr hqa.symm
      · rw [hdegree a ha, card_pair hpq]
    refine ⟨.cycle a xs, hlen', List.nodup_cons.mpr ⟨fun h =>
      (not_mem_erase _ _) (hsub (List.mem_toFinset.mpr h)), hnd⟩, ?_, ?_, ?_⟩
    · rw [Piece.vertices, List.toFinset_cons]
      exact insert_subset ha (hsub.trans (erase_subset _ _))
    · intro row hr
      change row ∈ (a, {xs.headD a, xs.getLastD a}) :: pathRows a xs a at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · change openNeighborhood G a = {xs.headD a, xs.getLastD a}
        rw [List.headD_eq_head?_getD, List.getLastD_eq_getLast?, hhead, hq]
        exact haRow
      · exact hrows row hr
    · have he : W \ (Piece.cycle a xs).vertices.toFinset = W' \ xs.toFinset := by
        ext x
        simp only [Piece.vertices, List.toFinset_cons, mem_sdiff, mem_insert, not_or, W', mem_erase]
        tauto
      rw [he]
      intro v hv w hvw
      rcases hclosed' v hv w hvw with hw | hw
      · exact Or.inl hw
      · obtain rfl := mem_singleton.mp hw
        apply False.elim
        have hv' := (mem_sdiff.mp hv).2
        rcases (adjacency_of_rows G haRow).mp hvw.symm with hvp | hvq
        · apply hv'
          apply List.mem_toFinset.mpr
          cases xs with
          | nil => contradiction
          | cons x xs => have he : x = p := by simpa using hhead
                         simp [hvp, he]
        · exact hv' (List.mem_toFinset.mpr (hvq.symm ▸ hqmem))

/-- Partition a set of degree-two vertices into paths and cycles, and record
each open neighborhood in the partition. -/
theorem exists_degree_two_pieces (J W : Finset V) (hWJ : Disjoint W J)
    (hdegree : ∀ v ∈ W, (openNeighborhood G v).card = 2)
    (hclosed : ∀ v ∈ W, ∀ w, G.Adj v w → w ∈ W ∨ w ∈ J) :
    ∃ ps : List (Piece V), (ps.flatMap Piece.vertices).Nodup ∧
      (ps.flatMap Piece.vertices).toFinset = W ∧ (∀ P ∈ ps, P.Valid J) ∧
      ∀ P ∈ ps, ∀ row ∈ P.rows, openNeighborhood G row.1 = row.2 := by
  classical
  generalize hn : W.card = n
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    rcases W.eq_empty_or_nonempty with hW | hW
    · exact ⟨[], by simp, by simp [hW], by simp, by simp⟩
    obtain ⟨P, hP, hnd, hsub, hrows, hrest⟩ := piece_extract G J W hWJ hW hdegree hclosed
    let W' := W \ P.vertices.toFinset
    have hpos : 0 < P.vertices.toFinset.card := by
      apply card_pos.mpr
      cases hvs : P.vertices with
      | nil => exact (Piece.vertices_nonempty hP hvs).elim
      | cons x xs => exact ⟨x, by simp [hvs]⟩
    have hW' : W'.card < n := by
      have := card_le_card hsub
      rw [← hn, card_sdiff hsub]
      omega
    obtain ⟨ps, hpsnd, hpsW, hps, hpsrows⟩ :=
      ih W'.card hW' W' (hWJ.mono_left sdiff_subset)
        (fun v hv => hdegree v (sdiff_subset hv)) hrest rfl
    refine ⟨P :: ps, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, List.nodup_append]
      exact ⟨hnd, hpsnd, fun v hv hvr => (mem_sdiff.mp
        (hpsW ▸ List.mem_toFinset.mpr hvr)).2 (List.mem_toFinset.mpr hv)⟩
    · rw [List.flatMap_cons, List.toFinset_append, hpsW, union_sdiff_of_subset hsub]
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hP
      · exact hps Q hQ
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hrows
      · exact hpsrows Q hQ

#print axioms exists_degree_two_pieces

end TotalDomination.SmallOrder
