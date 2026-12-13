import FLatticePaper.Section9.IdentMeetAlt

/-! # The leaves of a corrected tile decomposition meet: the framework (the proof of Proposition 9.2)

After a letter `3` the odd standard and the even alternate tiles, and after a letter `2` the even
standard and the odd alternate tiles, have one or two L-corrected copies, which are replaced by the
pieces of the L-corrections: the stems, the bridge and the heads. Consecutive stems meet at a
standard corner, the last stem meets the bridge, the bridge (or the last stem) meets the first
head, and consecutive heads meet because their displacement is a horizontal period of the
alternate tile ("Successive `J_i`'s meet as their displacement `B` becomes a horizontal period
after turning. The turned even alternate contains both `0, X`", the proof of Proposition 9.2).

This file gives the explicit leaves of an L-correction, the parents along the trailing letters,
the points of the alternate tiles used as meeting points, and the chain lemma of a block of
stems, bridge and heads. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-! ### Sites of a composed leaf -/

/-- A site of an L-leaf read in the frame of its tile: a point of the domain of the piece, off the
exceptional points and the omissions. -/
theorem Meet.mem_sites_comp {s sa : Site} {p : JointFamily.Piece}
    {src : Option (Word × TileType)} {x c : Site} (hc : c ∈ p.odo.dom) (hx : x = s + p.off + c)
    (hexc : x - s ∉ p.exc) (hom : c ∉ (Leaf.mk p src).omit) :
    x ∈ (Leaf.mk (composePiece s sa p) src).sites := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [composePiece, Piece.placed, Finset.mem_image]
    exact ⟨c, hc, by rw [hx]; abel⟩
  · simp only [composePiece, Set.mem_image, not_exists, not_and]
    intro y hy hyx
    exact hexc (by rw [← hyx]; simpa using hy)
  · have : x - (composePiece s sa p).off = c := by
      simp only [composePiece, hx]; abel
    simpa [Leaf.omit, this] using hom

/-! ### Lists -/

theorem Meet.zipWith_range_rep {α β γ : Type} (g : ℕ → α) (b : β) (h : α → β → γ) (n : ℕ) :
    List.zipWith h ((List.range n).map g) (List.replicate n b) =
      (List.range n).map (fun j => h (g j) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.replicate_succ', List.zipWith_append (by simp),
      ih, List.map_append]
    simp

/-! ### The leaves of the L-corrections -/

/-- The paper data of the family. -/
abbrev Meet.pS : SurgicalWeak.WeakData := JointFamilyPaper.paperJointData.S

/-- The prefix of `v` before its trailing `2`s. -/
abbrev Meet.oPre (v : Word) : Word := stripTrailing Digit.two v

/-- The number of trailing `2`s of `v`. -/
abbrev Meet.oK (v : Word) : ℕ := trailingCount Digit.two v

/-- The stem odometer of the odd L-correction at `v`: the even register of the prefix. -/
private abbrev Meet.oStem (f : Word → JSlice) (v : Word) : PartialOdometer :=
  regOdo Meet.pS (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (regsAt (Meet.oPre v)).2
    false

/-- The bridge odometer: the odd register of the prefix. -/
abbrev Meet.oBridge (f : Word → JSlice) (v : Word) : PartialOdometer :=
  regOdo Meet.pS (fun u => (below f v u).tOdd) (fun u => (below f v u).tEven)
      (regsAt (Meet.oPre v)).1
    true

/-- The head odometer: the even alternate of the even register of the prefix. -/
abbrev Meet.oHead (f : Word → JSlice) (v : Word) : PartialOdometer :=
  regOdo Meet.pS (fun u => (below f v u).aOdd) (fun u => (below f v u).aEven)
      (regsAt (Meet.oPre v)).2
    false

/-- The prefix is a nonempty power of `3`. -/
abbrev Meet.oTriple (v : Word) : Bool :=
  !(Meet.oPre v).isEmpty && (Meet.oPre v).all (fun d => decide (d = Digit.three))

/-- The coefficient of the bridge. -/
abbrev Meet.oCB (v : Word) (plus : Bool) : SurgicalAlt.AltCoeff :=
  ((Meet.oK v : ℕ) : ℤ) • (oddKCoeff (W1Odd v) plus).1 + (oddKCoeff (W1Odd v) plus).2.1

/-- The coefficient of the head `i` (counted from `0`). -/
abbrev Meet.oHC (v : Word) (plus : Bool) (i : ℕ) : SurgicalAlt.AltCoeff :=
  Meet.oCB v plus + (oddKCoeff (W1Odd v) plus).2.2.1 +
    ((i : ℤ) + 1) • (oddKCoeff (W1Odd v) plus).2.2.2

/-- The stem `j` of the odd L-correction. -/
def Meet.oStemL (f : Word → JSlice) (v : Word) (plus : Bool) (j : ℕ) : Leaf :=
  Leaf.mk (stdPiece (Meet.oStem f v)
      (oddLInitOff v plus + altOff (Meet.oPre v) ((j : ℤ) • (oddKCoeff (W1Odd v) plus).1))
      (oddLInitAff v plus + altAff (Meet.oPre v) ((j : ℤ) • (oddKCoeff (W1Odd v) plus).1)))
    (regSrc (regsAt (Meet.oPre v)).2 .Q)

/-- The bridge of the odd L-correction. -/
def Meet.oBridgeL (f : Word → JSlice) (v : Word) (plus : Bool) : Leaf :=
  Leaf.mk (stdPiece (Meet.oBridge f v)
      (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oCB v plus) +
        LCorrections.oddBridgeShift (Meet.oTriple v) (W1Odd v) plus)
      (oddLInitAff v plus + altAff (Meet.oPre v) (Meet.oCB v plus)))
    (regSrc (regsAt (Meet.oPre v)).1 .P)

/-- The head `i` of the odd L-correction. -/
def Meet.oHeadL (f : Word → JSlice) (v : Word) (plus : Bool) (i : ℕ) : Leaf :=
  Leaf.mk
    { odo := Meet.oHead f v, off := oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oHC v plus i),
      aff := oddLInitAff v plus + altAff (Meet.oPre v) (Meet.oHC v plus i),
      exc := if Meet.oTriple v && i == 0 then
        {x | x - (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oHC v plus 0)) ∈
            paperStairAltA (2 * ((Meet.oPre v).length : ℤ) + 1) ∧
          x ∈ (Meet.oStem f v).dom.image (· + (oddLInitOff v plus +
            altOff (Meet.oPre v) (((Meet.oK v : ℕ) : ℤ) • (oddKCoeff (W1Odd v) plus).1)))} else ∅ }
    (regSrc (regsAt (Meet.oPre v)).2 .H)

/-- The number of heads. -/
abbrev Meet.nh (k : ℕ) (elong : Bool) : ℕ := 2 * (k + 1) - (if elong then 0 else 1)

/-- The leaves of the odd L-correction of the family at `v` in explicit form: the stems, the
bridge and the heads. -/
def Meet.oddLList (f : Word → JSlice) (v : Word) (plus elong : Bool) : List Leaf :=
  (List.range (Meet.oK v + 1)).map (Meet.oStemL f v plus) ++ [Meet.oBridgeL f v plus] ++
    (List.range (Meet.nh (Meet.oK v) elong)).map (Meet.oHeadL f v plus)

theorem Meet.oddLLeaves_eq (f : Word → JSlice) (v : Word) (plus elong : Bool) :
    oddLLeaves f v plus elong = Meet.oddLList f v plus elong := by
  simp only [oddLLeaves, oddLPieces, oddLSrcs, Meet.oddLList]
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp), Meet.zipWith_range_rep,
    Meet.zipWith_range_rep]
  rfl

/-! ### Points of the alternate tiles -/

/-- The first tile `{0, 1, i, 1 + i}` lies in the even alternate tile odometer. -/
private theorem first_aEven {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) {x : Site}
    (hx : x ∈ tileShape ZTile.one) : x ∈ (f u).aEven.dom := by
  obtain ⟨-, -, -, -, -, ⟨α, β, hF, -⟩⟩ := (hf u).2.2.1
  exact (hF x hx).1

/-- The first tile lies in the odd alternate tile odometer. -/
theorem Meet.first_aOdd {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) {x : Site}
    (hx : x ∈ tileShape ZTile.one) : x ∈ (f u).aOdd.dom := by
  obtain ⟨-, -, -, -, ⟨α, β, hF, -⟩, -⟩ := (hf u).2.2.1
  exact (hF x hx).1

/-- The even alternate tile of a word that is not a base word contains its period
`X = v_{q_0,1}`: a corner of one of its standard pieces. -/
theorem Meet.altEven_X {u : Word} (hu : ¬ Standard.IsBase u) :
    texV1Even (fracEven u) ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u := by
  obtain ⟨⟨r1, g1⟩, ⟨r2, g2⟩⟩ := JointRot.regs_some u hu
  obtain ⟨sa, sb⟩ := Meet.regP_periods g1
  obtain ⟨ta, tb⟩ := Meet.regQ_periods g2
  obtain ⟨-, -, SPX, -, -⟩ := Meet.odd_corners r1 sa sb
  obtain ⟨-, -, SQX, -, -⟩ := Meet.even_corners r2 ta tb
  cases hW : W1Odd u <;> have hW' := hW <;> simp only [W1Odd] at hW'
  · have h := Meet.altEven_P hu g1 (b := Meet.oQ0 u .p1Plus) (by simp [AltPieces.evenPOffs]) SPX
    convert h using 1
    ext <;> simp [hW', Meet.oQ0, AltRotStep.offQ0, texV1Even, fracEven, Parents.current,
      Parents.combine, vP1, texV1Odd, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV2] <;> ring
  · have h := Meet.altEven_Q hu g2 (b := Meet.oQ0 u .dsQ1Plus) (by simp [AltPieces.evenQOffs]) SQX
    convert h using 1
    ext <;> simp [hW', Meet.oQ0, AltRotStep.offQ0, texV1Even, fracEven, Parents.current,
      Parents.combine, vQ1, texV1Odd, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      texV2] <;> ring

/-- The odd alternate tile of a word that is not a base word contains `1 + B`,
`B = v_{p_0,2}`. -/
theorem Meet.altOdd_B1 {u : Word} (hu : ¬ Standard.IsBase u) :
    texV2 (fracOdd u) + (1, 0) ∈
      SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u := by
  obtain ⟨⟨r1, g1⟩, ⟨r2, g2⟩⟩ := JointRot.regs_some u hu
  obtain ⟨sa, sb⟩ := Meet.regP_periods g1
  obtain ⟨-, SP1, -, SPY, -⟩ := Meet.odd_corners r1 sa sb
  cases hW : W1Odd u <;> have hW' := hW <;> simp only [W1Odd] at hW'
  · have h := Meet.altOdd_P hu g1 (b := Meet.oP0 u .dsP1Minus) (by simp [AltPieces.oddPOffs]) SPY
    convert h using 1
    ext <;> simp [hW', Meet.oP0, AltRotStep.offP0, texV2, fracOdd, Parents.current,
      Parents.combine, vP2, SurgicalAlt.coeffOff, SurgicalAlt.altP0Coeff, texV1Odd,
      texV1Even] <;> ring
  · have h := Meet.altOdd_P hu g1 (b := Meet.sP0 u + Meet.oP0 u .dsP1Minus)
      (by simp [AltPieces.oddPOffs]) SP1
    convert h using 1
    ext <;> simp [hW', Meet.oP0, Meet.sP0, AltRotStep.offP0, AltRotStep.shP, texV2, fracOdd,
      Parents.current, Parents.combine, vP2, vQ2, vQ1, texV1Even, SurgicalAlt.coeffOff,
      SurgicalAlt.altP0Coeff, texV1Odd, altShifts] <;> ring

/-! ### The trailing letters -/

theorem Meet.trailingCount_rep (x : Word) (d : Digit) (hx : x.getLast? ≠ some d) (k : ℕ) :
    trailingCount d (x ++ List.replicate k d) = k := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.append_nil]
    induction x using List.reverseRecOn with
    | nil => simp [trailingCount]
    | append_singleton y e _ =>
      rw [JointRot.trailingCount_snoc]
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, ne_eq,
        Option.some.injEq] at hx
      simp [hx]
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, JointRot.trailingCount_snoc]
    simp [ih]

theorem Meet.stripTrailing_rep (x : Word) (d : Digit) (hx : x.getLast? ≠ some d) (k : ℕ) :
    stripTrailing d (x ++ List.replicate k d) = x := by
  unfold stripTrailing
  rw [Meet.trailingCount_rep x d hx k]
  simp

theorem Meet.W1Odd_rep2 (x : Word) (k : ℕ) :
    W1Odd (x ++ List.replicate k Digit.two) = W1Odd x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, ConnectedAltL.W1Odd_snoc_two, ih]

theorem Meet.W1Odd_rep3 (x : Word) (k : ℕ) :
    W1Odd (x ++ List.replicate k Digit.three) = W1Odd x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, ConnectedAltL.W1Odd_snoc_three, ih]

/-- After `k` letters `2` the odd parent has grown by `k` times the even parent. -/
theorem Meet.parentsAt_rep2 (x : Word) (k : ℕ) :
    parentsAt (x ++ List.replicate k Digit.two) =
      ⟨⟨(parentsAt x).odd.num + k * (parentsAt x).even.num,
        (parentsAt x).odd.den + k * (parentsAt x).even.den⟩, (parentsAt x).even⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, parentsAt_append_singleton, ih]
    simp only [Parents.step, Parents.current, Parents.combine, Nat.cast_add, Nat.cast_one]
    congr 2 <;> ring

/-- After `k` letters `3` the even parent has grown by `2k` times the odd parent. -/
theorem Meet.parentsAt_rep3 (x : Word) (k : ℕ) :
    parentsAt (x ++ List.replicate k Digit.three) =
      ⟨(parentsAt x).odd, ⟨(parentsAt x).even.num + 2 * k * (parentsAt x).odd.num,
        (parentsAt x).even.den + 2 * k * (parentsAt x).odd.den⟩⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, parentsAt_append_singleton, ih]
    simp only [Parents.step, Parents.current, Parents.combine, Nat.cast_add, Nat.cast_one]
    congr 2 <;> ring

/-- The registers after trailing `2`s: the even register is unchanged. -/
theorem Meet.regsAt_snoc_two_snd (x : Word) : (regsAt (x ++ [Digit.two])).2 = (regsAt x).2 := by
  rw [JointRot.regsAt_append_singleton]; rfl

/-- A word of `3`s has no odd register. -/
theorem Meet.regsAt_fst_threes (x : Word) (hx : ∀ d ∈ x, d = Digit.three) : (regsAt x).1 =
    none := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton y e ih =>
    have he : e = Digit.three := hx e (by simp)
    subst he
    rw [JointRot.regsAt_append_singleton]
    exact ih fun d hd => hx d (by simp [hd])

/-- The prefix has an odd register, so it is not a nonempty power of `3`. -/
theorem Meet.not_triple {x : Word} {u : Word} (h : (regsAt x).1 = some u) :
    (!x.isEmpty && x.all (fun d => decide (d = Digit.three))) = false := by
  by_contra hc
  simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at hc
  rw [Meet.regsAt_fst_threes x hc.2] at h
  exact absurd h (by simp)

/-! ### Chains along a block of stems, bridge and heads -/

/-- The leaves of a block are joined to its first stem when consecutive stems, the last stem and
the bridge, and consecutive heads are joined, and the first head is joined to the block. -/
private theorem block_chain {f : Word → JSlice} {w : Word} {t : TileType}
    (stem : ℕ → Leaf) (bridge : Leaf) (head : ℕ → Leaf) (k nh : ℕ)
    (es : ∀ j < k, Relation.ReflTransGen (LeavesMeet f w t) (stem j) (stem (j + 1)))
    (eb : Relation.ReflTransGen (LeavesMeet f w t) (stem k) bridge)
    (e0 : Relation.ReflTransGen (LeavesMeet f w t) (stem 0) bridge →
      Relation.ReflTransGen (LeavesMeet f w t) (stem 0) (head 0))
    (eh : ∀ i, i + 1 < nh → Relation.ReflTransGen (LeavesMeet f w t) (head i) (head (i + 1))) :
    (∀ j ≤ k, Relation.ReflTransGen (LeavesMeet f w t) (stem 0) (stem j)) ∧
      Relation.ReflTransGen (LeavesMeet f w t) (stem 0) bridge ∧
      ∀ i < nh, Relation.ReflTransGen (LeavesMeet f w t) (stem 0) (head i) := by
  have hs : ∀ j ≤ k, Relation.ReflTransGen (LeavesMeet f w t) (stem 0) (stem j) := by
    intro j hj
    induction j with
    | zero => exact .refl
    | succ j ih => exact (ih (by omega)).trans (es j (by omega))
  have hb := (hs k le_rfl).trans eb
  refine ⟨hs, hb, fun i hi => ?_⟩
  induction i with
  | zero => exact e0 hb
  | succ i ih => exact (ih (by omega)).trans (eh i hi)

/-! ### The odd L-corrections in the frame of a tile -/

/-- A leaf of an L-corrected copy at `s` with affine factor `sa`, read in the frame of the tile. -/
abbrev Meet.cmp (s sa : Site) (l : Leaf) : Leaf := Leaf.mk (composePiece s sa l.piece) l.src

theorem Meet.pre_lt {v u : Word} (d : Digit)
    (h : (regsAt (stripTrailing d v)).1 = some u ∨ (regsAt (stripTrailing d v)).2 = some u) :
    u.length < v.length :=
  lt_of_lt_of_le (JointInduction.regsAt_lt _ u h) (JointRot.stripTrailing_length_le _ _)

theorem Meet.oStem_dom {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.oPre v)).2 = some u) :
    (Meet.oStem f v).dom = Standard.evenTile u := by
  simp only [Meet.oStem, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inr h))]
  exact Meet.dom_tEven hf u

theorem Meet.oBridge_dom {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.oPre v)).1 = some u) :
    (Meet.oBridge f v).dom = Standard.oddTile u := by
  simp only [Meet.oBridge, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inl h))]
  exact Meet.dom_tOdd hf u

theorem Meet.oHead_dom {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.oPre v)).2 = some u) :
    (Meet.oHead f v).dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u := by
  simp only [Meet.oHead, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inr h))]
  exact Meet.dom_aEven hf u

theorem Meet.oHead_zero {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.oPre v)).2 = some u) : (0 : Site) ∈ (Meet.oHead f v).dom := by
  simp only [Meet.oHead, h, regOdo]
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inr h))]
  exact first_aEven hf u (by simp [tileShape]; left; rfl)

theorem Meet.oStem_site {f : Word → JSlice} {v : Word} {plus : Bool} {j : ℕ} {s sa x c : Site}
    {T : Finset Site} (hd : (Meet.oStem f v).dom = T) (hc : c ∈ T)
    (hx : x = s +
        (oddLInitOff v plus + altOff (Meet.oPre v) ((j : ℤ) • (oddKCoeff (W1Odd v) plus).1))
      + c) :
    x ∈ (Meet.cmp s sa (Meet.oStemL f v plus j)).sites :=
  Meet.mem_sites_comp (hd ▸ hc) hx (by simp [Meet.oStemL, stdPiece])
    (Meet.omit_std _ _ _ (Or.inr rfl) c)

theorem Meet.oBridge_site {f : Word → JSlice} {v : Word} {plus : Bool} {s sa x c : Site}
    {T : Finset Site} (hd : (Meet.oBridge f v).dom = T) (hc : c ∈ T)
    (hx : x = s + (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oCB v plus) +
        LCorrections.oddBridgeShift (Meet.oTriple v) (W1Odd v) plus) + c) :
    x ∈ (Meet.cmp s sa (Meet.oBridgeL f v plus)).sites :=
  Meet.mem_sites_comp (hd ▸ hc) hx (by simp [Meet.oBridgeL, stdPiece])
    (Meet.omit_std _ _ _ (Or.inl rfl) c)

theorem Meet.oHead_site {f : Word → JSlice} {v u : Word} {plus : Bool} {i : ℕ} {s sa x c : Site}
    (h : (regsAt (Meet.oPre v)).2 = some u) (htr : Meet.oTriple v = false)
    (hc : c ∈ (Meet.oHead f v).dom) (hom : c ∉ baseOmit u .H)
    (hx : x = s + (oddLInitOff v plus + altOff (Meet.oPre v) (Meet.oHC v plus i)) + c) :
    x ∈ (Meet.cmp s sa (Meet.oHeadL f v plus i)).sites :=
  Meet.mem_sites_comp hc hx (by simp [Meet.oHeadL, htr])
    (by simpa [Leaf.omit, Meet.oHeadL, regSrc, h] using hom)

/-- The vector identities inside an L-correction: the coefficients are expanded, both
coordinates by `ring`. -/
local macro "blk_eq" : tactic =>
  `(tactic| (ext <;> simp only [altOff, SurgicalAlt.coeffOff, oddKCoeff, evenKCoeff, Meet.oCB,
    Meet.oHC, LCorrections.oddBridgeShift, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true, if_false,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, mul_one, zero_add, add_zero] <;>
    ring))

/-- Membership in the explicit leaves of an odd L-correction. -/
theorem Meet.mem_oddLList {f : Word → JSlice} {v : Word} {plus elong : Bool} {l : Leaf} :
    l ∈ Meet.oddLList f v plus elong ↔ (∃ j ≤ Meet.oK v, l = Meet.oStemL f v plus j) ∨
      l = Meet.oBridgeL f v plus ∨ ∃ i < Meet.nh (Meet.oK v) elong, l = Meet.oHeadL f v plus i := by
  simp only [Meet.oddLList, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  constructor
  · rintro ((⟨j, hj, rfl⟩ | rfl) | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · rintro (⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, by omega, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨i, hi, rfl⟩

/-- Inside an odd L-correction placed in a tile, the stems and the bridge are joined to the
first stem, the heads to the first head, and for the sign `-` the first head to the bridge. -/
theorem Meet.oddL_block {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} {t : TileType} {v : Word} (plus elong : Bool) (s sa : Site) {u1 u2 : Word}
    (h1 : (regsAt (Meet.oPre v)).1 = some u1) (h2 : (regsAt (Meet.oPre v)).2 = some u2)
    (hX : texV1Even (fracEven u2) ∈
      SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u2)
    (hO0 : (0 : Site) ∉ baseOmit u2 .H) (hOX : texV1Even (fracEven u2) ∉ baseOmit u2 .H)
    (hmem : ∀ l ∈ Meet.oddLList f v plus elong, Meet.cmp s sa l ∈ leaves f w t) :
    (∀ j ≤ Meet.oK v, Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oStemL f v plus j))) ∧
      Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oBridgeL f v plus)) ∧
      (∀ i < Meet.nh (Meet.oK v) elong, Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oHeadL f v plus 0)) (Meet.cmp s sa (Meet.oHeadL f v plus i))) ∧
      (plus = false → Relation.ReflTransGen (LeavesMeet f w t)
        (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oHeadL f v plus 0))) := by
  have htr : Meet.oTriple v = false := Meet.not_triple h1
  have dS := Meet.oStem_dom hf h2
  have dB := Meet.oBridge_dom hf h1
  have dH := Meet.oHead_dom hf h2
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  have H0 := Meet.oHead_zero hf h2
  have HX : vQ1 (Meet.oPre v) ∈ (Meet.oHead f v).dom := by rw [dH, ← qa]; exact hX
  rw [qa] at hOX
  have mS : ∀ j ≤ Meet.oK v, Meet.cmp s sa (Meet.oStemL f v plus j) ∈ leaves f w t :=
    fun j hj => hmem _ (Meet.mem_oddLList.2 (Or.inl ⟨j, hj, rfl⟩))
  have mB : Meet.cmp s sa (Meet.oBridgeL f v plus) ∈ leaves f w t :=
    hmem _ (Meet.mem_oddLList.2 (Or.inr (Or.inl rfl)))
  have mH : ∀ i < Meet.nh (Meet.oK v) elong, Meet.cmp s sa (Meet.oHeadL f v plus i) ∈
      leaves f w t :=
    fun i hi => hmem _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  have hk : 0 < Meet.nh (Meet.oK v) elong := by cases elong <;> simp [Meet.nh] <;> omega
  -- the stems
  have es : ∀ j < Meet.oK v, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oStemL f v plus j)) (Meet.cmp s sa (Meet.oStemL f v plus (j + 1))) := by
    intro j hj
    cases plus <;> cases hW : W1Odd v
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.oStem_site dS Q1 rfl) (Meet.oStem_site dS QY (by rw [hW]; blk_eq))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.oStem_site dS Q1 rfl) (Meet.oStem_site dS QY (by rw [hW]; blk_eq))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.oStem_site dS QY rfl) (Meet.oStem_site dS Q1 (by rw [hW]; blk_eq))
    · exact Meet.edge (mS j (by omega)) (mS (j + 1) (by omega)) _
        (Meet.oStem_site dS QY rfl) (Meet.oStem_site dS Q1 (by rw [hW]; blk_eq))
  have hs : ∀ j ≤ Meet.oK v, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oStemL f v plus 0)) (Meet.cmp s sa (Meet.oStemL f v plus j)) := by
    intro j hj
    induction j with
    | zero => exact .refl
    | succ j ih => exact (ih (by omega)).trans (es j (by omega))
  -- the last stem and the bridge
  have eb : Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oStemL f v plus (Meet.oK v)))
          (Meet.cmp s sa (Meet.oBridgeL f v plus)) := by
    cases plus <;> cases hW : W1Odd v
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.oStem_site dS (QH _ QY) rfl)
        (Meet.oBridge_site dB (PH _ P1) (by simp only [Meet.oCB, Meet.oHC, hW, htr]; blk_eq))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.oStem_site dS Q1 rfl)
        (Meet.oBridge_site dB PY (by simp only [Meet.oCB, Meet.oHC, hW, htr]; blk_eq))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.oStem_site dS QY rfl)
        (Meet.oBridge_site dB P1 (by simp only [Meet.oCB, Meet.oHC, hW, htr]; blk_eq))
    · exact Meet.edge (mS _ le_rfl) mB _ (Meet.oStem_site dS (QH _ Q1) rfl)
        (Meet.oBridge_site dB (PH _ PY) (by simp only [Meet.oCB, Meet.oHC, hW, htr]; blk_eq))
  -- the heads
  have eh : ∀ i, i + 1 < Meet.nh (Meet.oK v) elong → Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oHeadL f v plus i)) (Meet.cmp s sa (Meet.oHeadL f v plus (i + 1))) := by
    intro i hi
    cases plus <;> cases hW : W1Odd v
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.oHead_site h2 htr H0 hO0 rfl)
        (Meet.oHead_site h2 htr HX hOX (by simp only [Meet.oCB, Meet.oHC, hW]; blk_eq))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.oHead_site h2 htr HX hOX rfl)
        (Meet.oHead_site h2 htr H0 hO0 (by simp only [Meet.oCB, Meet.oHC, hW]; blk_eq))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.oHead_site h2 htr HX hOX rfl)
        (Meet.oHead_site h2 htr H0 hO0 (by simp only [Meet.oCB, Meet.oHC, hW]; blk_eq))
    · exact Meet.edge (mH i (by omega)) (mH (i + 1) hi) _ (Meet.oHead_site h2 htr H0 hO0 rfl)
        (Meet.oHead_site h2 htr HX hOX (by simp only [Meet.oCB, Meet.oHC, hW]; blk_eq))
  have hh : ∀ i < Meet.nh (Meet.oK v) elong, Relation.ReflTransGen (LeavesMeet f w t)
      (Meet.cmp s sa (Meet.oHeadL f v plus 0)) (Meet.cmp s sa (Meet.oHeadL f v plus i)) := by
    intro i hi
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).trans (eh i hi)
  refine ⟨hs, (hs _ le_rfl).trans eb, hh, fun hp => ?_⟩
  subst hp
  refine ((hs _ le_rfl).trans eb).trans ?_
  cases hW : W1Odd v
  · exact Meet.edge mB (mH 0 hk) _ (Meet.oBridge_site dB P0 rfl)
      (Meet.oHead_site h2 htr HX hOX (by simp only [Meet.oCB, Meet.oHC, hW, htr]; blk_eq))
  · exact Meet.edge mB (mH 0 hk) _ (Meet.oBridge_site dB PX rfl)
      (Meet.oHead_site h2 htr H0 hO0 (by simp only [Meet.oCB, Meet.oHC, hW, htr]; blk_eq))

/-! ### The centre of the alternate heads -/

/-- A word with an even register `u`, not ending in `2`, is `u` and one more letter. -/
private theorem snoc_of_reg2 {x u : Word} (h : (regsAt x).2 = some u)
    (hx : x.getLast? ≠ some Digit.two) : ∃ d, d ≠ Digit.two ∧ x = u ++ [d] := by
  induction x using List.reverseRecOn with
  | nil => simp [regsAt, SurgicalWeak.regRun] at h
  | append_singleton y e _ =>
    rw [JointRot.regsAt_append_singleton] at h
    cases e with
    | one => exact ⟨Digit.one, by decide, by simp [SurgicalWeak.regStep] at h; rw [h]⟩
    | two => simp at hx
    | three => exact ⟨Digit.three, by decide, by simp [SurgicalWeak.regStep] at h; rw [h]⟩

/-- A word with an odd register `u`, not ending in `3`, is `u` and one more letter. -/
theorem Meet.snoc_of_reg1 {x u : Word} (h : (regsAt x).1 = some u)
    (hx : x.getLast? ≠ some Digit.three) : ∃ d, d ≠ Digit.three ∧ x = u ++ [d] := by
  induction x using List.reverseRecOn with
  | nil => simp [regsAt, SurgicalWeak.regRun] at h
  | append_singleton y e _ =>
    rw [JointRot.regsAt_append_singleton] at h
    cases e with
    | one => exact ⟨Digit.one, by decide, by simp [SurgicalWeak.regStep] at h; rw [h]⟩
    | two => exact ⟨Digit.two, by decide, by simp [SurgicalWeak.regStep] at h; rw [h]⟩
    | three => simp at hx

/-- The centre `D̂` of the even alternate tile of the even register `u` of `x`, in the vectors of
`x`. -/
theorem Meet.altD_even {x u : Word} (h : (regsAt x).2 = some u) (hx : x.getLast? ≠ some Digit.two) :
    altD u false = (if W1Odd x then (2 : ℤ) • vQ1 x - vP1 x else vP1 x) + vQ2 x + (1, -1) := by
  obtain ⟨d, hd, rfl⟩ := snoc_of_reg2 h hx
  cases d with
  | two => exact absurd rfl hd
  | one =>
    cases hW : W1Odd u <;> ext <;>
      simp [altD, hW, ConnectedAltL.W1Odd_snoc_one, vP1, vP2, vQ1, vQ2, texV1Odd, texV1Even,
        texV2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine] <;> ring
  | three =>
    cases hW : W1Odd u <;> ext <;>
      simp [altD, hW, ConnectedAltL.W1Odd_snoc_three, vP1, vP2, vQ1, vQ2, texV1Odd, texV1Even,
        texV2, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine] <;> ring

/-- The half-turn of a point of a head. -/
theorem Meet.oHead_turn {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {v u : Word} (h : (regsAt (Meet.oPre v)).2 = some u) {z : Site}
        (hz : z ∈ (Meet.oHead f v).dom) :
    altD u false - z ∈ (Meet.oHead f v).dom := by
  simp only [Meet.oHead, h, regOdo] at hz ⊢
  rw [JointRot.below_of_lt f v u (Meet.pre_lt _ (Or.inr h))] at hz ⊢
  obtain ⟨-, -, -, -, -, ⟨α, β, -, hH⟩⟩ := (hf u).2.2.1
  exact (hH z hz).1

end FLatticePaper.Section9.Ident
