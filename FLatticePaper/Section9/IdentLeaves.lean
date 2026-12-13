import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Tiles.JointInduction
import FLatticePaper.Tiles.JointRot
import FLatticePaper.Tiles.SwapRegsShape
import FLatticePaper.Tiles.JointFamilyPaper

/-! # The leaves of the tile decompositions (definition of tile odometers)

At a physical word `w` that is not a base word, each tile odometer of a paper joint family is
defined on its printed tile and respects its decomposition (`TilePart`). The L-corrected copies
of that decomposition respect their own decompositions (`LPart` at `w.dropLast`), so the tile
odometer respects the flattened list of leaves (`leaves f w t`). Every leaf with a source copies
the tile odometer of a register word, a shorter prefix of `w`, hence a shorter physical word. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)

/-! ### Generic facts on decompositions -/

/-- A leaf copies the tile odometer of its source, a physical word shorter than `n`. -/
private def SrcOK (f : Word → JSlice) (n : ℕ) (l : Leaf) : Prop :=
  ∀ (u : Word) (t' : TileType), l.src = some (u, t') →
    l.piece.odo = t'.odometer f u ∧ Physical u ∧ u.length < n

/-- The value clause of `RespectsPieces` for one piece. -/
private def PieceOK (o : PartialOdometer) (p : JointFamily.Piece) : Prop :=
  ∃ b : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → o.val x = p.odo.val (x - p.off) + dotS p.aff x + b

private theorem mem_pieceUnion_d1a (ps : List JointFamily.Piece) (x : Site) :
    x ∈ pieceUnion ps ↔ ∃ p ∈ ps, x ∈ p.placed := by
  induction ps with
  | nil => simp [pieceUnion]
  | cons p ps ih =>
    have : pieceUnion (p :: ps) = p.placed ∪ pieceUnion ps := rfl
    rw [this, Finset.mem_union, ih]
    simp

private theorem mem_placed_d1a (p : JointFamily.Piece) (x : Site) :
    x ∈ p.placed ↔ x - p.off ∈ p.odo.dom := by
  simp only [Piece.placed, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - p.off, h, by simp⟩

private theorem mem_placed_compose_d1a (off aff : Site) (q : JointFamily.Piece) (x : Site) :
    x ∈ (composePiece off aff q).placed ↔ x - off ∈ q.placed := by
  rw [mem_placed_d1a, mem_placed_d1a]
  simp only [composePiece, sub_sub]

private theorem pieceOK_compose {o : PartialOdometer} {p q : JointFamily.Piece}
    (hp : PieceOK o p) (hpe : p.exc = ∅) (hsub : ∀ y ∈ q.placed, y ∈ p.odo.dom)
    (hq : PieceOK p.odo q) : PieceOK o (composePiece p.off p.aff q) := by
  obtain ⟨b, hb⟩ := hp
  obtain ⟨b', hb'⟩ := hq
  refine ⟨b + b' - dotS q.aff p.off, fun x hx hxe => ?_⟩
  rw [mem_placed_compose_d1a] at hx
  have hxe' : x - p.off ∉ q.exc := by
    intro h
    apply hxe
    exact ⟨x - p.off, h, by simp⟩
  have hpx : x ∈ p.placed := by
    rw [mem_placed_d1a]
    exact hsub _ hx
  rw [hb x hpx (by simp [hpe]), hb' _ hx hxe']
  simp only [composePiece, dotS, ← sub_sub, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  ring

/-- The leaves of one slot. -/
private def slotLeaves (p : JointFamily.Piece) : Slot → List Leaf
  | .plain src => [Leaf.mk p src]
  | .corr ls => ls.map fun l => Leaf.mk (composePiece p.off p.aff l.piece) l.src

private theorem expand_cons_d1a (p : JointFamily.Piece) (ps : List JointFamily.Piece) (s : Slot)
    (ss : List Slot) : expand (p :: ps) (s :: ss) = slotLeaves p s ++ expand ps ss := by
  cases s <;> rfl

/-- A slot is admissible: a plain slot copies its source, an L-corrected slot carries no
exceptional point and its odometer respects the leaves, each copying its source. -/
private def SlotOK (f : Word → JSlice) (n : ℕ) (p : JointFamily.Piece) : Slot → Prop
  | .plain src => SrcOK f n ⟨p, src⟩
  | .corr ls => p.exc = ∅ ∧ RespectsPieces p.odo (ls.map Leaf.piece) ∧ ∀ l ∈ ls, SrcOK f n l

private theorem slotLeaves_props {f : Word → JSlice} {n : ℕ} {o : PartialOdometer}
    {p : JointFamily.Piece} {s : Slot} (hs : SlotOK f n p s) (hp : PieceOK o p) :
    (∀ x, (∃ l ∈ slotLeaves p s, x ∈ l.piece.placed) ↔ x ∈ p.placed) ∧
      ∀ l ∈ slotLeaves p s, PieceOK o l.piece ∧ SrcOK f n l := by
  cases s with
  | plain src =>
    refine ⟨fun x => by simp [slotLeaves], fun l hl => ?_⟩
    simp only [slotLeaves, List.mem_singleton] at hl
    subst hl
    exact ⟨hp, hs⟩
  | corr ls =>
    obtain ⟨hpe, ⟨hdom, hval⟩, hsrc⟩ := hs
    refine ⟨fun x => ?_, fun l hl => ?_⟩
    · simp only [slotLeaves, List.mem_map, exists_exists_and_eq_and, mem_placed_compose_d1a]
      rw [mem_placed_d1a, hdom, mem_pieceUnion_d1a]
      simp
    · simp only [slotLeaves, List.mem_map] at hl
      obtain ⟨l', hl', rfl⟩ := hl
      refine ⟨pieceOK_compose hp hpe ?_ (hval _ (List.mem_map_of_mem hl')), ?_⟩
      · intro y hy
        rw [hdom, mem_pieceUnion_d1a]
        exact ⟨l'.piece, List.mem_map_of_mem hl', hy⟩
      · intro u t' h
        exact hsrc l' hl' u t' h

private theorem expand_props {f : Word → JSlice} {n : ℕ} {o : PartialOdometer} :
    ∀ (ps : List JointFamily.Piece) (ss : List Slot), ps.length = ss.length →
      (∀ x ∈ ps.zip ss, SlotOK f n x.1 x.2) → (∀ p ∈ ps, PieceOK o p) →
      (∀ x, (∃ l ∈ expand ps ss, x ∈ l.piece.placed) ↔ ∃ p ∈ ps, x ∈ p.placed) ∧
        ∀ l ∈ expand ps ss, PieceOK o l.piece ∧ SrcOK f n l
  | [], [], _, _, _ => by simp [expand]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | p :: ps, s :: ss, hlen, hok, hpo => by
    have ih := expand_props ps ss (by simpa using hlen)
      (fun x hx => hok x (by simp [hx])) (fun q hq => hpo q (by simp [hq]))
    have h1 := slotLeaves_props (o := o) (hok (p, s) (by simp)) (hpo p (by simp))
    rw [expand_cons_d1a]
    refine ⟨fun x => ?_, fun l hl => ?_⟩
    · have e1 := h1.1 x
      have e2 := ih.1 x
      simp only [List.mem_append, List.mem_cons] at e1 e2 ⊢
      constructor
      · rintro ⟨l, hl | hl, hx⟩
        · exact ⟨p, Or.inl rfl, e1.1 ⟨l, hl, hx⟩⟩
        · obtain ⟨q, hq, hxq⟩ := e2.1 ⟨l, hl, hx⟩
          exact ⟨q, Or.inr hq, hxq⟩
      · rintro ⟨q, rfl | hq, hx⟩
        · obtain ⟨l, hl, hxl⟩ := e1.2 hx
          exact ⟨l, Or.inl hl, hxl⟩
        · obtain ⟨l, hl, hxl⟩ := e2.2 ⟨q, hq, hx⟩
          exact ⟨l, Or.inr hl, hxl⟩
    · rcases List.mem_append.1 hl with hl | hl
      · exact h1.2 l hl
      · exact ih.2 l hl

/-- A decomposition with admissible slots: the odometer respects the leaves, and each leaf
copies its source. -/
private theorem expand_respects {f : Word → JSlice} {n : ℕ} {o : PartialOdometer}
    {ps : List JointFamily.Piece} {ss : List Slot} (hlen : ps.length = ss.length)
    (hok : ∀ x ∈ ps.zip ss, SlotOK f n x.1 x.2) (hR : RespectsPieces o ps) :
    RespectsPieces o ((expand ps ss).map Leaf.piece) ∧ ∀ l ∈ expand ps ss, SrcOK f n l := by
  obtain ⟨hdom, hval⟩ := hR
  have h := expand_props ps ss hlen hok (fun p hp => hval p hp)
  refine ⟨⟨?_, ?_⟩, fun l hl => (h.2 l hl).2⟩
  · rw [hdom]
    ext x
    rw [mem_pieceUnion_d1a, mem_pieceUnion_d1a, ← h.1 x]
    simp
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    exact (h.2 l hl).1

/-! ### Zips -/

private theorem zipWith_mk_map_piece :
    ∀ (A : List JointFamily.Piece) (B : List (Option (Word × TileType))), A.length = B.length →
      (List.zipWith Leaf.mk A B).map Leaf.piece = A
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    simp only [List.zipWith_cons_cons, List.map_cons]
    rw [zipWith_mk_map_piece A B (by simpa using h)]

private theorem mem_zipWith_mk :
    ∀ (A : List JointFamily.Piece) (B : List (Option (Word × TileType))) (l : Leaf),
      l ∈ List.zipWith Leaf.mk A B → (l.piece, l.src) ∈ A.zip B
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: A, b :: B, l, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    simp only [List.zip_cons_cons, List.mem_cons]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_zipWith_mk A B l h)

private theorem zip_split_d1a {α β : Type} {A1 A2 : List α} {B1 B2 : List β}
    (h : A1.length = B1.length) {x : α × β} (hx : x ∈ (A1 ++ A2).zip (B1 ++ B2)) :
    x ∈ A1.zip B1 ∨ x ∈ A2.zip B2 := by
  rw [List.zip_append h] at hx
  exact List.mem_append.1 hx

private theorem zip_rep_d1a {α β : Type} {A : List α} {k : ℕ} {b : β} {x : α × β}
    (hx : x ∈ A.zip (List.replicate k b)) : x.1 ∈ A ∧ x.2 = b := by
  obtain ⟨a, c⟩ := x
  have := List.of_mem_zip hx
  exact ⟨this.1, List.eq_of_mem_replicate this.2⟩

/-! ### Registers -/

private theorem reg_info (v u : Word) (hv : Physical v)
    (h : (regsAt v).1 = some u ∨ (regsAt v).2 = some u) : Physical u ∧ u.length < v.length := by
  refine ⟨hv.of_prefix ?_, JointInduction.regsAt_lt v u h⟩
  rcases h with h | h
  · obtain ⟨d, m, -, hv'⟩ := SwapRegsShape.regsAt_fst_shape v u h
    exact ⟨[d] ++ List.replicate m Digit.three, by rw [hv']; simp⟩
  · obtain ⟨d, m, -, hv'⟩ := SwapRegsShape.regsAt_snd_shape v u h
    exact ⟨[d] ++ List.replicate m Digit.two, by rw [hv']; simp⟩

/-- The leaf of a register piece copies its source. -/
private theorem srcOK_reg (f : Word → JSlice) {v m : Word} {n : ℕ} (hv : Physical v)
    (hvm : v.length ≤ m.length) (hmn : m.length ≤ n) (S : SurgicalWeak.WeakData)
    (p : JointFamily.Piece)
    (sel : Bool) (std : Bool)
    (hp : p.odo = regOdo S
      (fun u => if std then (below f m u).tOdd else (below f m u).aOdd)
      (fun u => if std then (below f m u).tEven else (below f m u).aEven)
      (if sel then (regsAt v).1 else (regsAt v).2) sel) :
    SrcOK f n ⟨p, regSrc (if sel then (regsAt v).1 else (regsAt v).2)
      (if sel then (if std then .P else .J) else (if std then .Q else .H))⟩ := by
  intro u t' h
  simp only [regSrc, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨u', hu', rfl, rfl⟩ := h
  have hi := reg_info v u' hv (by cases sel <;> simp_all)
  have hlt : u'.length < m.length := lt_of_lt_of_le hi.2 hvm
  refine ⟨?_, hi.1, by omega⟩
  simp only at hp ⊢
  rw [hp, hu']
  cases sel <;> cases std <;>
    simp [regOdo, TileType.odometer, JointRot.below_of_lt f m u' hlt]

private theorem srcOK_P (f : Word → JSlice) {v m : Word} {n : ℕ} (hv : Physical v)
    (hvm : v.length ≤ m.length) (hmn : m.length ≤ n) (S : SurgicalWeak.WeakData)
    (p : JointFamily.Piece)
    (hp : p.odo = regOdo S (fun u => (below f m u).tOdd) (fun u => (below f m u).tEven)
      (regsAt v).1 true) :
    SrcOK f n ⟨p, regSrc (regsAt v).1 .P⟩ :=
  srcOK_reg f hv hvm hmn S p true true hp

private theorem srcOK_Q (f : Word → JSlice) {v m : Word} {n : ℕ} (hv : Physical v)
    (hvm : v.length ≤ m.length) (hmn : m.length ≤ n) (S : SurgicalWeak.WeakData)
    (p : JointFamily.Piece)
    (hp : p.odo = regOdo S (fun u => (below f m u).tOdd) (fun u => (below f m u).tEven)
      (regsAt v).2 false) :
    SrcOK f n ⟨p, regSrc (regsAt v).2 .Q⟩ :=
  srcOK_reg f hv hvm hmn S p false true hp

private theorem srcOK_J (f : Word → JSlice) {v m : Word} {n : ℕ} (hv : Physical v)
    (hvm : v.length ≤ m.length) (hmn : m.length ≤ n) (S : SurgicalWeak.WeakData)
    (p : JointFamily.Piece)
    (hp : p.odo = regOdo S (fun u => (below f m u).aOdd) (fun u => (below f m u).aEven)
      (regsAt v).1 true) :
    SrcOK f n ⟨p, regSrc (regsAt v).1 .J⟩ :=
  srcOK_reg f hv hvm hmn S p true false hp

private theorem srcOK_H (f : Word → JSlice) {v m : Word} {n : ℕ} (hv : Physical v)
    (hvm : v.length ≤ m.length) (hmn : m.length ≤ n) (S : SurgicalWeak.WeakData)
    (p : JointFamily.Piece)
    (hp : p.odo = regOdo S (fun u => (below f m u).aOdd) (fun u => (below f m u).aEven)
      (regsAt v).2 false) :
    SrcOK f n ⟨p, regSrc (regsAt v).2 .H⟩ :=
  srcOK_reg f hv hvm hmn S p false false hp

private theorem srcOK_none (f : Word → JSlice) (n : ℕ) (p : JointFamily.Piece) :
    SrcOK f n ⟨p, none⟩ := by
  intro u t' h
  simp at h

/-! ### The L-corrected copies -/

private theorem stripTrailing_physical {w : Word} (hw : Physical w) (d : Digit) :
    Physical (stripTrailing d w.dropLast) ∧
      (stripTrailing d w.dropLast).length ≤ w.dropLast.length ∧
      w.dropLast.length ≤ w.length := by
  refine ⟨hw.of_prefix ((List.take_prefix _ _).trans (List.dropLast_prefix w)),
    JointRot.stripTrailing_length_le d _, by simp⟩

private theorem dropLast_lt_d1a {w : Word} (hw : w ≠ []) : w.dropLast.length < w.length := by
  have := List.length_pos_of_ne_nil hw
  simp only [List.length_dropLast]
  omega

/-- The leaves of an even L-corrected odometer of a prefix `w.dropLast` of a physical word:
the odometer respects them, and each copies its source. -/
private theorem evenL_ok {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hw : Physical w) (hd : EvenLDefined w.dropLast) (plus elong : Bool) :
    RespectsPieces ((f w.dropLast).lEven plus elong)
        ((evenLLeaves f w.dropLast plus elong).map Leaf.piece) ∧
      ∀ l ∈ evenLLeaves f w.dropLast plus elong, SrcOK f w.length l := by
  obtain ⟨hpre, hlen1, hlen2⟩ := stripTrailing_physical hw Digit.three
  have hlen : (evenLPieces JointFamilyPaper.paperJointData.S
      (fun v => (below f w.dropLast v).tOdd) (fun v => (below f w.dropLast v).tEven)
      (fun v => (below f w.dropLast v).aOdd) (fun v => (below f w.dropLast v).aEven)
      w.dropLast plus elong).length = (evenLSrcs w.dropLast plus elong).length := by
    simp only [evenLPieces, evenLSrcs]
    split_ifs <;> simp
  refine ⟨?_, fun l hl => ?_⟩
  · unfold evenLLeaves
    simp only
    rw [zipWith_mk_map_piece _ _ hlen]
    exact ((hf w.dropLast).1.2.2.2.2 plus elong hd).1
  · unfold evenLLeaves at hl
    have hx := mem_zipWith_mk _ _ l hl
    suffices H : ∀ x ∈ (evenLPieces JointFamilyPaper.paperJointData.S
        (fun v => (below f w.dropLast v).tOdd) (fun v => (below f w.dropLast v).tEven)
        (fun v => (below f w.dropLast v).aOdd) (fun v => (below f w.dropLast v).aEven)
        w.dropLast plus elong).zip (evenLSrcs w.dropLast plus elong), SrcOK f w.length ⟨x.1, x.2⟩
      from H _ hx
    intro x hx
    simp only [evenLPieces, evenLSrcs] at hx
    rcases zip_split_d1a (by simp only [List.length_append]; split_ifs <;> simp) hx with hx | hx
    · rcases zip_split_d1a (by simp only [List.length_append]; split_ifs <;> simp) hx with hx | hx
      · rcases zip_split_d1a (by simp) hx with hx | hx
        · obtain ⟨h1, h2⟩ := zip_rep_d1a hx
          rw [h2]
          simp only [List.mem_map] at h1
          obtain ⟨j, -, hj⟩ := h1
          exact srcOK_P f hpre hlen1 hlen2 _ _ (by rw [← hj]; rfl)
        · split_ifs at hx
          · simp at hx
          · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hx
            subst hx
            exact srcOK_Q f hpre hlen1 hlen2 _ _ rfl
      · split_ifs at hx
        · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hx
          subst hx
          exact srcOK_none f _ _
        · simp at hx
    · obtain ⟨h1, h2⟩ := zip_rep_d1a hx
      rw [h2]
      simp only [List.mem_map] at h1
      obtain ⟨j, -, hj⟩ := h1
      exact srcOK_J f hpre hlen1 hlen2 _ _ (by rw [← hj])

/-- The leaves of an odd L-corrected odometer of a prefix `w.dropLast` of a physical word. -/
private theorem oddL_ok {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hw : Physical w) (hd : OddLDefined w.dropLast) (plus elong : Bool) :
    RespectsPieces ((f w.dropLast).lOdd plus elong)
        ((oddLLeaves f w.dropLast plus elong).map Leaf.piece) ∧
      ∀ l ∈ oddLLeaves f w.dropLast plus elong, SrcOK f w.length l := by
  obtain ⟨hpre, hlen1, hlen2⟩ := stripTrailing_physical hw Digit.two
  have hlen : (oddLPieces JointFamilyPaper.paperJointData.S
      (fun v => (below f w.dropLast v).tOdd) (fun v => (below f w.dropLast v).tEven)
      (fun v => (below f w.dropLast v).aOdd) (fun v => (below f w.dropLast v).aEven)
      w.dropLast plus elong).length = (oddLSrcs w.dropLast elong).length := by
    simp [oddLPieces, oddLSrcs]
  refine ⟨?_, fun l hl => ?_⟩
  · unfold oddLLeaves
    simp only
    rw [zipWith_mk_map_piece _ _ hlen]
    exact ((hf w.dropLast).1.2.2.2.1 plus elong hd).1
  · unfold oddLLeaves at hl
    have hx := mem_zipWith_mk _ _ l hl
    suffices H : ∀ x ∈ (oddLPieces JointFamilyPaper.paperJointData.S
        (fun v => (below f w.dropLast v).tOdd) (fun v => (below f w.dropLast v).tEven)
        (fun v => (below f w.dropLast v).aOdd) (fun v => (below f w.dropLast v).aEven)
        w.dropLast plus elong).zip (oddLSrcs w.dropLast elong), SrcOK f w.length ⟨x.1, x.2⟩
      from H _ hx
    intro x hx
    simp only [oddLPieces, oddLSrcs] at hx
    rcases zip_split_d1a (by simp) hx with hx | hx
    · rcases zip_split_d1a (by simp) hx with hx | hx
      · obtain ⟨h1, h2⟩ := zip_rep_d1a hx
        rw [h2]
        simp only [List.mem_map] at h1
        obtain ⟨j, -, hj⟩ := h1
        exact srcOK_Q f hpre hlen1 hlen2 _ _ (by rw [← hj]; rfl)
      · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hx
        subst hx
        exact srcOK_P f hpre hlen1 hlen2 _ _ rfl
    · obtain ⟨h1, h2⟩ := zip_rep_d1a hx
      rw [h2]
      simp only [List.mem_map] at h1
      obtain ⟨j, -, hj⟩ := h1
      exact srcOK_H f hpre hlen1 hlen2 _ _ (by rw [← hj])

/-! ### The tile decompositions -/

private theorem other_letter_d1a {w : Word} {d : Digit} (hb : ¬ Standard.IsBase w)
    (hd : d = Digit.two ∨ d = Digit.three) (hl : w.getLast? = some d) :
    ∃ e ∈ w.dropLast, e ≠ d := by
  have hw : w = w.dropLast ++ [d] := (List.dropLast_append_getLast? _ hl).symm
  by_contra hc
  push Not at hc
  apply hb
  have hall : ∀ e ∈ w, e = d := by
    intro e he
    rw [hw] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hc e he
    · rfl
  rcases hd with rfl | rfl
  · exact Or.inr (Or.inr hall)
  · exact Or.inr (Or.inl hall)

private theorem ne_nil_d1a {w : Word} (hb : ¬ Standard.IsBase w) : w ≠ [] :=
  fun h => hb (Or.inl h)

private theorem evenL_corr {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hw : Physical w)
    (hb : ¬ Standard.IsBase w) (hl : w.getLast? = some Digit.three) (plus elong : Bool) :
    RespectsPieces ((below f w w.dropLast).lEven plus elong)
        ((evenLLeaves f w.dropLast plus elong).map Leaf.piece) ∧
      ∀ l ∈ evenLLeaves f w.dropLast plus elong, SrcOK f w.length l := by
  rw [JointRot.below_of_lt f w _ (dropLast_lt_d1a (ne_nil_d1a hb))]
  exact evenL_ok hf hw
    (JointRot.evenLDefined_of_mem _ (other_letter_d1a hb (Or.inr rfl) hl)) plus elong

private theorem oddL_corr {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hw : Physical w)
    (hb : ¬ Standard.IsBase w) (hl : w.getLast? = some Digit.two) (plus elong : Bool) :
    RespectsPieces ((below f w w.dropLast).lOdd plus elong)
        ((oddLLeaves f w.dropLast plus elong).map Leaf.piece) ∧
      ∀ l ∈ oddLLeaves f w.dropLast plus elong, SrcOK f w.length l := by
  rw [JointRot.below_of_lt f w _ (dropLast_lt_d1a (ne_nil_d1a hb))]
  exact oddL_ok hf hw
    (JointRot.oddLDefined_of_mem _ (other_letter_d1a hb (Or.inl rfl) hl)) plus elong

private theorem slotOK_ite {f : Word → JSlice} {n : ℕ} {c : Bool} {L Q : PartialOdometer}
    {Ls : List Leaf} {src : Option (Word × TileType)} {off aff : Site}
    (hc : c = true → RespectsPieces L (Ls.map Leaf.piece) ∧ ∀ l ∈ Ls, SrcOK f n l)
    (hq : SrcOK f n ⟨stdPiece Q off aff, src⟩) :
    SlotOK f n (stdPiece (if c then L else Q) off aff) (if c then .corr Ls else .plain src) := by
  cases c
  · exact hq
  · exact ⟨rfl, hc rfl⟩

private theorem leaves_P {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hw : Physical w) (hb : ¬ Standard.IsBase w) :
    RespectsPieces (f w).tOdd ((leaves f w .P).map Leaf.piece) ∧
      ∀ l ∈ leaves f w .P, SrcOK f w.length l := by
  have hR := ((hf w).1.2.2.1.2.1 hb).1
  simp only [leaves]
  refine expand_respects (by simp [tileOddPieces]) ?_ hR
  intro x hx
  simp only [tileOddPieces, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  have hQ := fun off aff => srcOK_Q f hw le_rfl le_rfl JointFamilyPaper.paperJointData.S
    (stdPiece (regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt w).2 false) off aff) rfl
  have hc := fun plus (h : w.getLast? = some Digit.three) => evenL_corr hf hw hb h plus false
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact srcOK_P f hw le_rfl le_rfl _ _ rfl
  · exact srcOK_P f hw le_rfl le_rfl _ _ rfl
  all_goals refine slotOK_ite (fun h => ?_) (hQ _ _)
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  all_goals first | exact hc true h.1 | exact hc false h.1

private theorem leaves_Q {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hw : Physical w) (hb : ¬ Standard.IsBase w) :
    RespectsPieces (f w).tEven ((leaves f w .Q).map Leaf.piece) ∧
      ∀ l ∈ leaves f w .Q, SrcOK f w.length l := by
  have hR := ((hf w).1.2.2.1.2.1 hb).2.1
  simp only [leaves]
  refine expand_respects (by simp [tileEvenPieces]) ?_ hR
  intro x hx
  simp only [tileEvenPieces, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  have hP := fun off aff => srcOK_P f hw le_rfl le_rfl JointFamilyPaper.paperJointData.S
    (stdPiece (regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt w).1 true) off aff) rfl
  have hc := fun plus (h : w.getLast? = some Digit.two) => oddL_corr hf hw hb h plus false
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hP _ _
  · exact slotOK_ite (fun h => hc false (by simpa using h)) (hP _ _)
  · exact slotOK_ite (fun h => hc true (by simpa using h)) (hP _ _)
  · exact hP _ _
  · exact srcOK_Q f hw le_rfl le_rfl _ _ rfl
  · exact srcOK_Q f hw le_rfl le_rfl _ _ rfl

private theorem leaves_J {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hw : Physical w) (hb : ¬ Standard.IsBase w) :
    RespectsPieces (f w).aOdd ((leaves f w .J).map Leaf.piece) ∧
      ∀ l ∈ leaves f w .J, SrcOK f w.length l := by
  have hR := ((hf w).1.2.2.1.2.1 hb).2.2.1
  simp only [leaves]
  refine expand_respects ?_ ?_ hR
  · simp only [tileAltOddPieces, List.length_append]
    generalize ((SurgicalAlt.altTypeOf w).bind fun ty => SurgicalAlt.altQ1Coeff (W1Odd w) ty) = X
    cases X <;> simp
  intro x hx
  simp only [tileAltOddPieces] at hx
  have hP := fun off aff => srcOK_P f hw le_rfl le_rfl JointFamilyPaper.paperJointData.S
    (stdPiece (regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt w).1 true) off aff) rfl
  have hc := fun plus (h : w.getLast? = some Digit.two) => oddL_corr hf hw hb h plus true
  rcases zip_split_d1a (by simp) hx with hx | hx
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hP _ _
    · exact slotOK_ite (fun h => hc false (by simpa using h)) (hP _ _)
    · exact slotOK_ite (fun h => hc true (by simpa using h)) (hP _ _)
    · exact hP _ _
    · exact srcOK_Q f hw le_rfl le_rfl _ _ rfl
    · exact srcOK_Q f hw le_rfl le_rfl _ _ rfl
  · generalize ((SurgicalAlt.altTypeOf w).bind fun ty => SurgicalAlt.altQ1Coeff (W1Odd w) ty) = X
      at hx
    cases X
    · simp at hx
    · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hx
      subst hx
      exact srcOK_H f hw le_rfl le_rfl _ _ rfl

private theorem leaves_H {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hw : Physical w) (hb : ¬ Standard.IsBase w) :
    RespectsPieces (f w).aEven ((leaves f w .H).map Leaf.piece) ∧
      ∀ l ∈ leaves f w .H, SrcOK f w.length l := by
  have hR := ((hf w).1.2.2.1.2.1 hb).2.2.2
  simp only [leaves]
  refine expand_respects ?_ ?_ hR
  · simp only [tileAltEvenPieces, List.length_append]
    generalize ((SurgicalAlt.altTypeOf w).bind fun ty => SurgicalAlt.altP1Coeff (W1Odd w) ty) = X
    cases X <;> simp
  intro x hx
  simp only [tileAltEvenPieces] at hx
  have hQ := fun off aff => srcOK_Q f hw le_rfl le_rfl JointFamilyPaper.paperJointData.S
    (stdPiece (regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).tOdd)
      (fun u => (below f w u).tEven) (regsAt w).2 false) off aff) rfl
  have hc := fun plus (h : w.getLast? = some Digit.three) => evenL_corr hf hw hb h plus true
  rcases zip_split_d1a (by simp) hx with hx | hx
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact slotOK_ite (fun h => hc true (by simpa using h)) (hQ _ _)
    · exact hQ _ _
    · exact hQ _ _
    · exact slotOK_ite (fun h => hc false (by simpa using h)) (hQ _ _)
    · exact srcOK_P f hw le_rfl le_rfl _ _ rfl
    · exact srcOK_P f hw le_rfl le_rfl _ _ rfl
  · generalize ((SurgicalAlt.altTypeOf w).bind fun ty => SurgicalAlt.altP1Coeff (W1Odd w) ty) = X
      at hx
    cases X
    · simp at hx
    · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hx
      subst hx
      exact srcOK_J f hw le_rfl le_rfl _ _ rfl

/-! ### The statement -/

/-- **The leaves of the tile decompositions.** At a physical word `w` that is not a base word,
each tile odometer of a paper joint family lives on its tile and respects its leaves (the pieces
of its decomposition, the L-corrected copies replaced by the pieces of their own decompositions),
and each leaf with a source copies the tile odometer of that source, a shorter physical word. -/
theorem leafStatement : LeafStatement := by
  intro f hf w hw hb t
  obtain ⟨-, -, -, -, -, -, -, -, hd1, hd2, hd3, hd4⟩ := (hf w).1.2.2.1
  have hdom : ((t.odometer f w).dom : Set Site) = t.tile w := by
    cases t
    · simp only [TileType.odometer, TileType.tile]
      rw [hd1]
      rfl
    · simp only [TileType.odometer, TileType.tile]
      rw [hd2]
      rfl
    · simp only [TileType.odometer, TileType.tile]
      rw [hd3, (JointFamilyPaper.paper_altBdry w).1]
    · simp only [TileType.odometer, TileType.tile]
      rw [hd4, (JointFamilyPaper.paper_altBdry w).2]
  obtain ⟨hR, hS⟩ : RespectsPieces (t.odometer f w) ((leaves f w t).map Leaf.piece) ∧
      ∀ l ∈ leaves f w t, SrcOK f w.length l := by
    cases t
    · exact leaves_P hf hw hb
    · exact leaves_Q hf hw hb
    · exact leaves_J hf hw hb
    · exact leaves_H hf hw hb
  exact ⟨hdom, hR, fun l hl u t' h => hS l hl u t' h⟩

end FLatticePaper.Section9.Ident
