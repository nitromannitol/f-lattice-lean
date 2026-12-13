import FLatticePaper.Section9.IdentLeaves

/-! # The sites of the leaves cover the tile (the proof of Proposition 9.2)

At a physical word `w` that is not a base word, every site of a tile is a site of some leaf of
its decomposition (`CoverStatement`). The tile is the union of the placed domains of the leaves
(`leafStatement`). A site of a leaf can fail to be one of its sites in two ways.

* It is an exceptional point of the first head of an L-correction at a base ancestor: such a
  point lies in the last stem of that L-correction (the definition of `oddLPieces`,
  `evenLPieces`), and the last stem copies a standard tile, which has no exceptional point and no
  omitted site (`excSupplied_leaves`).
* Its source is a base `H` or the empty `J`, and the site is an omitted site of that source. The
  paper supplies these sites from the preceding copy, or at the ends from `F_*` and `P_0`
  (the proof of Proposition 9.2). This is the hypothesis `LeafOmitCover`.

`coverStatement_of_leafOmitCover` derives `CoverStatement` from `LeafOmitCover`. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)

/-! ### The omitted sites supplied by other leaves -/

/-- Every omitted site of a leaf that lies in the tile is a site of some leaf (the omitted sites
of a base `H` or of the empty `J` are supplied by the preceding copy, or at the ends by `F_*` or
`P_0`, the proof of Proposition 9.2). -/
def LeafOmitCover : Prop :=
  ∀ f : Word → JSlice, IsJointFamily JointFamilyPaper.paperJointData f →
    ∀ w : Word, Physical w → ¬ Standard.IsBase w → ∀ t : TileType,
      ∀ l ∈ leaves f w t, ∀ x ∈ t.tile w, x ∈ l.piece.placed → x - l.piece.off ∈ l.omit →
        ∃ l' ∈ leaves f w t, x ∈ l'.sites

/-! ### Exceptional points -/

/-- Every exceptional point of a leaf of `ls` is a placed site of a leaf of `ls` without
exceptional points and without omitted sites. -/
private def ExcSupplied (ls : List Leaf) : Prop :=
  ∀ l ∈ ls, ∀ x ∈ l.piece.exc, ∃ l' ∈ ls, x ∈ l'.piece.placed ∧ l'.piece.exc = ∅ ∧ l'.omit = ∅

private theorem mem_placed_d2b (p : JointFamily.Piece) (x : Site) :
    x ∈ p.placed ↔ x - p.off ∈ p.odo.dom := by
  simp only [Piece.placed, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - p.off, h, by simp⟩

private theorem omit_Q (u : Option Word) : (Leaf.mk p (regSrc u .Q)).omit = ∅ := by
  cases u <;> simp [Leaf.omit, regSrc, baseOmit, baseOmitListed]

private theorem omit_P (u : Option Word) : (Leaf.mk p (regSrc u .P)).omit = ∅ := by
  cases u <;> simp [Leaf.omit, regSrc, baseOmit, baseOmitListed]

private theorem mem_zipWith_mk_d2b :
    ∀ (A : List JointFamily.Piece) (B : List (Option (Word × TileType))) (l : Leaf),
      l ∈ List.zipWith Leaf.mk A B → l.piece ∈ A
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: A, b :: B, l, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zipWith_mk_d2b A B l h)

private theorem zipWith_mk_range (n : ℕ) (g : ℕ → JointFamily.Piece)
    (s : Option (Word × TileType)) :
    List.zipWith Leaf.mk ((List.range n).map g) (List.replicate n s) =
      (List.range n).map (fun j => Leaf.mk (g j) s) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- A leaf list whose exceptional points all lie in the placed domain of one leaf without
exceptional points and omitted sites. -/
private theorem excSupplied_of {ls : List Leaf} {l₀ : Leaf} (h₀ : l₀ ∈ ls)
    (he : l₀.piece.exc = ∅) (ho : l₀.omit = ∅)
    (h : ∀ l ∈ ls, ∀ x ∈ l.piece.exc, x ∈ l₀.piece.placed) : ExcSupplied ls :=
  fun l hl x hx => ⟨l₀, h₀, h l hl x hx, he, ho⟩

/-- The leaves of an odd L-correction: the exceptional points of the first head lie in the
last stem. -/
private theorem excSupplied_oddL (f : Word → JSlice) (u : Word) (plus elong : Bool) :
    ExcSupplied (oddLLeaves f u plus elong) := by
  set S := JointFamilyPaper.paperJointData.S
  set g := below f u
  set pre := stripTrailing Digit.two u
  set k := trailingCount Digit.two u
  set stem := regOdo S (fun v => (g v).tOdd) (fun v => (g v).tEven) (regsAt pre).2 false
  set K := oddKCoeff (W1Odd u) plus
  set offK := oddLInitOff u plus + altOff pre ((k : ℤ) • K.1)
  set affK := oddLInitAff u plus + altAff pre ((k : ℤ) • K.1)
  refine excSupplied_of (l₀ := Leaf.mk (stdPiece stem offK affK) (regSrc (regsAt pre).2 .Q))
    ?_ rfl (omit_Q _) ?_
  · unfold oddLLeaves oddLPieces oddLSrcs
    simp only
    rw [List.append_assoc, List.append_assoc,
      List.zipWith_append (by simp), zipWith_mk_range]
    apply List.mem_append_left
    exact List.mem_map.2 ⟨k, List.mem_range.2 (Nat.lt_succ_self _), rfl⟩
  · intro l hl x hx
    have hp := mem_zipWith_mk_d2b _ _ l hl
    simp only [oddLPieces, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hp
    rcases hp with (⟨j, -, hj⟩ | hj) | ⟨i, -, hi⟩
    · rw [← hj] at hx
      simp [stdPiece] at hx
    · rw [hj] at hx
      simp [stdPiece] at hx
    · rw [← hi] at hx
      simp only at hx
      split_ifs at hx with hc
      · exact hx.2
      · simp at hx

/-- The leaves of an even L-correction: the exceptional points of the first head lie in the
last stem. -/
private theorem excSupplied_evenL (f : Word → JSlice) (u : Word) (plus elong : Bool) :
    ExcSupplied (evenLLeaves f u plus elong) := by
  set S := JointFamilyPaper.paperJointData.S
  set g := below f u
  set pre := stripTrailing Digit.three u
  set k := trailingCount Digit.three u
  set stem := regOdo S (fun v => (g v).tOdd) (fun v => (g v).tEven) (regsAt pre).1 true
  set K := evenKCoeff (W1Odd u) plus (decide (pre.getLast? = some Digit.two))
  set offK := evenLInitOff u plus + altOff pre ((k : ℤ) • K.1)
  set affK := evenLInitAff u plus + altAff pre ((k : ℤ) • K.1)
  refine excSupplied_of (l₀ := Leaf.mk (stdPiece stem offK affK) (regSrc (regsAt pre).1 .P))
    ?_ rfl (omit_P _) ?_
  · unfold evenLLeaves evenLPieces evenLSrcs
    simp only
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.zipWith_append (by simp), zipWith_mk_range]
    apply List.mem_append_left
    exact List.mem_map.2 ⟨k, List.mem_range.2 (Nat.lt_succ_self _), rfl⟩
  · intro l hl x hx
    have hp := mem_zipWith_mk_d2b _ _ l hl
    simp only [evenLPieces, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((⟨j, -, hj⟩ | hj) | hj) | ⟨i, -, hi⟩
    · rw [← hj] at hx
      simp [stdPiece] at hx
    · split_ifs at hj
      · simp at hj
      · simp only [List.mem_singleton] at hj
        rw [hj] at hx
        simp [stdPiece] at hx
    · split_ifs at hj
      · simp only [List.mem_singleton] at hj
        rw [hj] at hx
        simp [stdPiece] at hx
      · simp at hj
    · rw [← hi] at hx
      simp only at hx
      split_ifs at hx with hc
      · exact hx.2
      · simp at hx

/-! ### Through the decomposition of the tile -/

/-- A slot whose L-corrected leaves supply their exceptional points. -/
private def SlotExc : Slot → Prop
  | .plain _ => True
  | .corr ls => ExcSupplied ls

private theorem expand_cons_d2b (p : JointFamily.Piece) (ps : List JointFamily.Piece) (s : Slot)
    (ss : List Slot) :
    expand (p :: ps) (s :: ss) =
      (match s with
        | .plain src => [Leaf.mk p src]
        | .corr ls => ls.map fun l => Leaf.mk (composePiece p.off p.aff l.piece) l.src) ++
        expand ps ss := by
  cases s <;> rfl

private theorem composePiece_placed (off aff : Site) (q : JointFamily.Piece) (x : Site) :
    x ∈ (composePiece off aff q).placed ↔ x - off ∈ q.placed := by
  rw [mem_placed_d2b, mem_placed_d2b]
  simp only [composePiece, sub_sub]

/-- The leaves of a decomposition with full pieces supply their exceptional points when the
L-corrected copies do. -/
private theorem excSupplied_expand :
    ∀ (ps : List JointFamily.Piece) (ss : List Slot), (∀ p ∈ ps, p.exc = ∅) →
      (∀ s ∈ ss, SlotExc s) → ExcSupplied (expand ps ss)
  | [], _, _, _ => by simp [expand, ExcSupplied]
  | _ :: _, [], _, _ => by simp [expand, ExcSupplied]
  | p :: ps, s :: ss, hp, hs => by
    have ih := excSupplied_expand ps ss (fun q hq => hp q (by simp [hq]))
      (fun s' hs' => hs s' (by simp [hs']))
    have hpe := hp p (by simp)
    have hse := hs s (by simp)
    rw [expand_cons_d2b]
    intro l hl x hx
    rcases List.mem_append.1 hl with hl | hl
    · cases s with
      | plain src =>
        simp only [List.mem_singleton] at hl
        subst hl
        simp [hpe] at hx
      | corr ls =>
        simp only [List.mem_map] at hl
        obtain ⟨l₀, hl₀, rfl⟩ := hl
        simp only [composePiece, Set.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨l₁, hl₁, hyp, he, ho⟩ := hse l₀ hl₀ y hy
        refine ⟨Leaf.mk (composePiece p.off p.aff l₁.piece) l₁.src,
          List.mem_append_left _ (List.mem_map.2 ⟨l₁, hl₁, rfl⟩), ?_, ?_, ?_⟩
        · rw [composePiece_placed]
          simpa using hyp
        · simp [composePiece, he]
        · simpa [Leaf.omit] using ho
    · obtain ⟨l', hl', h⟩ := ih l hl x hx
      exact ⟨l', List.mem_append_right _ hl', h⟩

private theorem slotExc_ite {c : Bool} {ls : List Leaf} {src : Option (Word × TileType)}
    (h : ExcSupplied ls) : SlotExc (if c then .corr ls else .plain src) := by
  cases c
  · trivial
  · exact h

/-- The leaves of every tile decomposition supply their exceptional points. -/
private theorem excSupplied_leaves (f : Word → JSlice) (w : Word) (t : TileType) :
    ExcSupplied (leaves f w t) := by
  cases t
  · simp only [leaves]
    refine excSupplied_expand _ _ ?_ ?_
    · intro p hp
      simp only [tileOddPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      all_goals exact slotExc_ite (excSupplied_evenL _ _ _ _)
  · simp only [leaves]
    refine excSupplied_expand _ _ ?_ ?_
    · intro p hp
      simp only [tileEvenPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | trivial | exact slotExc_ite (excSupplied_oddL _ _ _ _)
  · simp only [leaves]
    refine excSupplied_expand _ _ ?_ ?_
    · intro p hp
      simp only [tileAltOddPieces, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | hp
      any_goals rfl
      split at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp
        rw [hp]
        rfl
    · intro s hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl) | hs
      any_goals first | trivial | exact slotExc_ite (excSupplied_oddL _ _ _ _)
      split at hs
      · simp at hs
      · simp only [List.mem_singleton] at hs
        rw [hs]
        trivial
  · simp only [leaves]
    refine excSupplied_expand _ _ ?_ ?_
    · intro p hp
      simp only [tileAltEvenPieces, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | hp
      any_goals rfl
      split at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp
        rw [hp]
        rfl
    · intro s hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl) | hs
      any_goals first | trivial | exact slotExc_ite (excSupplied_evenL _ _ _ _)
      split at hs
      · simp at hs
      · simp only [List.mem_singleton] at hs
        rw [hs]
        trivial

/-! ### The cover -/

private theorem mem_pieceUnion_d2b (ps : List JointFamily.Piece) (x : Site) :
    x ∈ pieceUnion ps ↔ ∃ p ∈ ps, x ∈ p.placed := by
  induction ps with
  | nil => simp [pieceUnion]
  | cons p ps ih =>
    have : pieceUnion (p :: ps) = p.placed ∪ pieceUnion ps := rfl
    rw [this, Finset.mem_union, ih]
    simp

/-- **The cover, from the supplied omissions.** If the omitted sites of the leaves are supplied
by other leaves, the sites of the leaves cover the tile: the tile is the union of the placed
domains of the leaves, and an exceptional point of a first head lies in the last stem of its
L-correction. -/
theorem coverStatement_of_leafOmitCover (h : LeafOmitCover) : CoverStatement := by
  intro f hf w hw hb t x hx
  obtain ⟨hdom, ⟨hU, -⟩, -⟩ := leafStatement f hf w hw hb t
  have hx' : x ∈ pieceUnion ((leaves f w t).map Leaf.piece) := by
    rw [← hU]
    have : x ∈ ((t.odometer f w).dom : Set Site) := by rw [hdom]; exact hx
    exact_mod_cast this
  obtain ⟨p, hp, hxp⟩ := (mem_pieceUnion_d2b _ x).1 hx'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
  by_cases ho : x - l.piece.off ∈ l.omit
  · exact h f hf w hw hb t l hl x hx hxp ho
  by_cases he : x ∈ l.piece.exc
  · obtain ⟨l', hl', hxl', he', ho'⟩ := excSupplied_leaves f w t l hl x he
    refine ⟨l', hl', hxl', ?_, ?_⟩
    · rw [he']
      exact fun h => h
    · rw [ho']
      exact fun h => h
  · exact ⟨l, hl, hxp, he, ho⟩

end FLatticePaper.Section9.Ident
