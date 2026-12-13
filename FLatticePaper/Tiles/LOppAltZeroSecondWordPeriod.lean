import FLatticePaper.Tiles.LOppAltZeroSecondWordTie

/-! # The period identity at the second word

The two inherited standard registers supply the boundary increments needed
for the second-head row-one comparison. -/

namespace FLatticePaper.Tiles.LOppAltZeroSecondWordPeriod

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedCellsBands MixedCompatEdges
open LOppAltZeroSecondBoundary LOppAltZeroSecondWordTie

/-- Every side of an inherited odd standard tile has one trace intercept. -/
theorem odd_side_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (w : Word) (n : ℕ) (hg : GoodBelow D f n) (hw : w.length < n) (s : Side) :
    ∃ K : ℤ, ∀ x ∈ (f w).tOdd.dom,
      edge (hWordOf w false) (hWordOf (swapW w) true)
        (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) s x →
      (f w).tOdd.val x -
        edgeHeight (texV1Odd (fracOdd w)) ((fracOdd w).num, -(fracOdd w).den) s x = K := by
  have hr : (swapW w).length < n := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < n) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have res (k : Word) (hk : k.length < n) := WeakStepAssembly.slice_respects D f k (hg k hk).1
  exact four_edges _ _ _ _ _ _ _ _ _
    (hWordOf_head_last w false).1 (hWordOf_head_last w false).2
    (hWordOf_head_last (swapW w) true).1 (hWordOf_head_last (swapW w) true).2
    (res w hw).1 (res (swapW w) hr).2 (sl w hw).1 (sl (swapW w) hr).2.1
    (hg w hw).2.2.1.2.2.1 (hg w hw).2.2.2.1.1 s

/-- Every side of an inherited even standard tile has one trace intercept. -/
theorem even_side_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (w : Word) (n : ℕ) (hg : GoodBelow D f n) (hw : w.length < n) (s : Side) :
    ∃ K : ℤ, ∀ x ∈ (f w).tEven.dom,
      edge (hWordOf w true) (hWordOf (swapW w) false)
        (texV1Even (fracEven w)) (texV2 (fracEven w)) s x →
      (f w).tEven.val x -
        edgeHeight (texV1Even (fracEven w)) ((fracEven w).num, -(fracEven w).den) s x = K := by
  have hr : (swapW w).length < n := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < n) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have res (k : Word) (hk : k.length < n) := WeakStepAssembly.slice_respects D f k (hg k hk).1
  exact four_edges _ _ _ _ _ _ _ _ _
    (hWordOf_head_last w true).1 (hWordOf_head_last w true).2
    (hWordOf_head_last (swapW w) false).1 (hWordOf_head_last (swapW w) false).2
    (res w hw).2 (res (swapW w) hr).1 (sl w hw).2.1 (sl (swapW w) hr).1
    (hg w hw).2.2.1.2.2.2.1 (hg w hw).2.2.2.1.2.1 s

/-- The register sites used by the two contacts and the four increments. -/
theorem register_sites :
    ((10 : ℤ), (4 : ℤ)) ∈ oddTile [Digit.one] ∧
    (0 : Site) ∈ oddTile [Digit.one] ∧
    ((8 : ℤ), (8 : ℤ)) ∈ oddTile [Digit.one] ∧
    ((-2 : ℤ), (7 : ℤ)) ∈ oddTile [Digit.one] ∧
    ((1 : ℤ), (0 : ℤ)) ∈ oddTile [Digit.one] ∧
    ((7 : ℤ), (3 : ℤ)) ∈ evenTile [Digit.one] ∧
    ((1 : ℤ), (0 : ℤ)) ∈ evenTile [Digit.one] ∧
    ((6 : ℤ), (6 : ℤ)) ∈ evenTile [Digit.one] ∧
    (0 : Site) ∈ evenTile [Digit.one] ∧
    ((-3 : ℤ), (10 : ℤ)) ∈ evenTile [Digit.one] := by
  have hUo : texV1Odd (SiteInduction.curO [Digit.one]) = ((10, 4) : Site) := by decide
  have hVo : texV2 (SiteInduction.curO [Digit.one]) = ((-3, 7) : Site) := by decide
  have hUe : texV1Even (SiteInduction.curE [Digit.one]) = ((7, 3) : Site) := by decide
  have hVe : texV2 (SiteInduction.curE [Digit.one]) = ((-4, 10) : Site) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first | rw [CorrectedCellsBands.odd_band, hUo, hVo] | rw [CorrectedCellsBands.even_band, hUe, hVe]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]

/-- The four inherited standard-tile increments satisfy the required signed
boundary identity. -/
theorem register_increment_identity (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (n : ℕ) (hg : GoodBelow D f n) (hn : 1 < n) :
    let p := (f [Digit.one]).tOdd
    let q := (f [Digit.one]).tEven
    (p.val (10, 4) - p.val 0) + (q.val (7, 3) - q.val (1, 0)) -
      (q.val (6, 6) - q.val 0) - (p.val (8, 8) - p.val (-2, 7)) = -8 := by
  let w : Word := [Digit.one]
  let p := (f w).tOdd
  let q := (f w).tEven
  have hw : w.length < n := by simpa [w] using hn
  have hp : p.dom = oddTile w := by
    rw [(WeakStepAssembly.slice_domains D f w (hg w hw).1).1, hS]
    rfl
  have hq : q.dom = evenTile w := CorrectedLQFam.tEven_dom D hS f w (hg w hw).1
  obtain ⟨A, hA'⟩ := odd_side_trace D hS hA f w n hg hw .vPlus
  obtain ⟨B, hB'⟩ := odd_side_trace D hS hA f w n hg hw .vMinus
  obtain ⟨C, hC'⟩ := even_side_trace D hS hA f w n hg hw .vPlus
  obtain ⟨E, hE'⟩ := even_side_trace D hS hA f w n hg hw .hPlus
  have eO1 : edge (hWordOf w false) (hWordOf (swapW w) true)
      (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .vPlus (10, 4) := by unfold edge; decide
  have eO2 : edge (hWordOf w false) (hWordOf (swapW w) true)
      (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .vPlus (8, 8) := by unfold edge; decide
  have eO3 : edge (hWordOf w false) (hWordOf (swapW w) true)
      (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .vMinus 0 := by unfold edge; decide
  have eO4 : edge (hWordOf w false) (hWordOf (swapW w) true)
      (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) .vMinus (-2, 7) := by unfold edge; decide
  have eE1 : edge (hWordOf w true) (hWordOf (swapW w) false)
      (texV1Even (fracEven w)) (texV2 (fracEven w)) .vPlus (7, 3) := by unfold edge; decide
  have eE2 : edge (hWordOf w true) (hWordOf (swapW w) false)
      (texV1Even (fracEven w)) (texV2 (fracEven w)) .vPlus (6, 6) := by unfold edge; decide
  have eE3 : edge (hWordOf w true) (hWordOf (swapW w) false)
      (texV1Even (fracEven w)) (texV2 (fracEven w)) .hPlus (1, 0) := by unfold edge; decide
  have eE4 : edge (hWordOf w true) (hWordOf (swapW w) false)
      (texV1Even (fracEven w)) (texV2 (fracEven w)) .hPlus 0 := by unfold edge; decide
  have a := hA' (10, 4) (by rw [hp]; exact register_sites.1) eO1
  have b := hA' (8, 8) (by rw [hp]; exact register_sites.2.2.1) eO2
  have c := hB' 0 (by rw [hp]; exact register_sites.2.1) eO3
  have d := hB' (-2, 7) (by rw [hp]; exact register_sites.2.2.2.1) eO4
  have e := hC' (7, 3) (by rw [hq]; exact register_sites.2.2.2.2.2.1) eE1
  have g := hC' (6, 6) (by rw [hq]; exact register_sites.2.2.2.2.2.2.2.1) eE2
  have j := hE' (1, 0) (by rw [hq]; exact register_sites.2.2.2.2.2.2.1) eE3
  have k := hE' 0 (by rw [hq]; exact register_sites.2.2.2.2.2.2.2.2.1) eE4
  have xo : texV1Odd (fracOdd w) = ((10 : ℤ), (4 : ℤ)) := by decide
  have xe : texV1Even (fracEven w) = ((7 : ℤ), (3 : ℤ)) := by decide
  rw [xo] at a b
  rw [xe] at e g
  norm_num [edgeHeight, h0, centeredQuarterTurnCorrection, chooseTwo] at a b c d e g j k
  linarith only [a, b, c, d, e, g, j, k]

/-- The four standard entries and the two alternate entries used at the
second word have these actual registered placements. -/
theorem second_word_entries (D : JointData) (f : Word → JSlice) :
    let v : Word := [Digit.one, Digit.one]
    let p := (f [Digit.one]).tOdd
    let q := (f [Digit.one]).tEven
    (tEP D f v)[0]? = some (stdPiece p (7, 3) 0) ∧
    (tEP D f v)[2]? = some (stdPiece p (-4, 10) (3, -7)) ∧
    (tEP D f v)[4]? = some (stdPiece q 0 0) ∧
    (tEP D f v)[5]? = some (stdPiece q (4, 18) (4, -10)) ∧
    (aOP D f v)[2]? = some (stdPiece p (-4, 10) (3, -7)) ∧
    (aOP D f v)[4]? = some (stdPiece q 0 0) := by
  let v : Word := [Digit.one, Digit.one]
  let r : Word := [Digit.one]
  have hr : regsAt v = (some r, some r) := ConnectedAltL.regs_snoc_one r
  have he : below f v r = f r := JointRot.below_of_lt f v r (by simp [v, r])
  have o0 : q0Off v .p1DPlus = ((7 : ℤ), (3 : ℤ)) := by decide
  have o2 : q0Off v .p1DMinus = ((-4 : ℤ), (10 : ℤ)) := by decide
  have o4 : q0Off v .q1Plus = 0 := by decide
  have o5 : q0Off v .q1Minus = ((4 : ℤ), (18 : ℤ)) := by decide
  have a0 : q0Aff v .p1DPlus = 0 := by decide
  have a2 : q0Aff v .p1DMinus = ((3 : ℤ), (-7 : ℤ)) := by decide
  have a4 : q0Aff v .q1Plus = 0 := by decide
  have a5 : q0Aff v .q1Minus = ((4 : ℤ), (-10 : ℤ)) := by decide
  have ao2 : altOff v (altP0Coeff (W1Odd v) .dsP1Minus) = ((-4 : ℤ), (10 : ℤ)) := by decide
  have aa2 : altAff v (altP0Coeff (W1Odd v) .dsP1Minus) = ((3 : ℤ), (-7 : ℤ)) := by decide
  have ao4 : altOff v (altP0Coeff (W1Odd v) .q1Plus) = 0 := by decide
  have aa4 : altAff v (altP0Coeff (W1Odd v) .q1Plus) = 0 := by decide
  simp [tEP, aOP, tileEvenPieces, tileAltOddPieces, hr, regOdo, he,
    o0, o2, o4, o5, a0, a2, a4, a5, ao2, aa2, ao4, aa4, v, r]

/-- Read a piece with its single additive constant at a point of its domain. -/
theorem read_registered_piece (o p : PartialOdometer) (off aff : Site) (c : ℤ)
    (h : ∀ x ∈ (stdPiece p off aff).placed, x ∉ (stdPiece p off aff).exc →
      o.val x = p.val (x - off) + dotS aff x + c)
    (x : Site) (hx : x - off ∈ p.dom) :
    o.val x = p.val (x - off) + dotS aff x + c := by
  apply h x
  · exact JointRot.mem_placed.mpr hx
  · simp [stdPiece]

/-- The common registered copies tie the alternate and standard changes of
normalization at the two endpoints of the transverse period. -/
theorem alternate_standard_increment (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    (f v).aOdd.val (-6, 17) - (f v).aOdd.val (1, 0) =
      (f v).tEven.val (-6, 17) - (f v).tEven.val (1, 0) := by
  let v : Word := [Digit.one, Digit.one]
  let r : Word := [Digit.one]
  let p := (f r).tOdd
  let q := (f r).tEven
  let P := stdPiece p (-4, 10) (3, -7)
  let Q := stdPiece q 0 0
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v]
  have hr : r.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v, r]
  have hn : ¬ IsBase v := by simp [v, IsBase]
  have jv := (hg v hv).1
  have hp : p.dom = oddTile r := by
    rw [(WeakStepAssembly.slice_domains D f r (hg r hr).1).1, hS]
    rfl
  have hq : q.dom = evenTile r := CorrectedLQFam.tEven_dom D hS f r (hg r hr).1
  have he := second_word_entries D f
  have hs : RespectsPieces (f v).tEven (tEP D f v) := (jv.2.2.1.2.1 hn).2.1
  have ha : RespectsPieces (f v).aOdd (aOP D f v) := (jv.2.2.1.2.1 hn).2.2.1
  obtain ⟨sP, hsP⟩ := hs.2 P (List.mem_of_getElem? he.2.1)
  obtain ⟨sQ, hsQ⟩ := hs.2 Q (List.mem_of_getElem? he.2.2.1)
  obtain ⟨aP, haP⟩ := ha.2 P (List.mem_of_getElem? he.2.2.2.2.1)
  obtain ⟨aQ, haQ⟩ := ha.2 Q (List.mem_of_getElem? he.2.2.2.2.2)
  have hmP : ((-6 : ℤ), (17 : ℤ)) - ((-4 : ℤ), (10 : ℤ)) ∈ p.dom := by
    rw [hp]
    simpa using register_sites.2.2.2.1
  have hcP : ((-3 : ℤ), (10 : ℤ)) - ((-4 : ℤ), (10 : ℤ)) ∈ p.dom := by
    rw [hp]
    simpa using register_sites.2.2.2.2.1
  have hmQ : ((1 : ℤ), (0 : ℤ)) - (0 : Site) ∈ q.dom := by
    rw [hq]
    simpa using register_sites.2.2.2.2.2.2.1
  have hcQ : ((-3 : ℤ), (10 : ℤ)) - (0 : Site) ∈ q.dom := by
    rw [hq]
    simpa using register_sites.2.2.2.2.2.2.2.2.2
  have s1 := read_registered_piece (f v).tEven p (-4, 10) (3, -7) sP hsP (-6, 17) hmP
  have s2 := read_registered_piece (f v).tEven p (-4, 10) (3, -7) sP hsP (-3, 10) hcP
  have s3 := read_registered_piece (f v).tEven q 0 0 sQ hsQ (1, 0) hmQ
  have s4 := read_registered_piece (f v).tEven q 0 0 sQ hsQ (-3, 10) hcQ
  have a1 := read_registered_piece (f v).aOdd p (-4, 10) (3, -7) aP haP (-6, 17) hmP
  have a2 := read_registered_piece (f v).aOdd p (-4, 10) (3, -7) aP haP (-3, 10) hcP
  have a3 := read_registered_piece (f v).aOdd q 0 0 aQ haQ (1, 0) hmQ
  have a4 := read_registered_piece (f v).aOdd q 0 0 aQ haQ (-3, 10) hcQ
  norm_num [dotS] at s1 s2 s3 s4 a1 a2 a3 a4
  linarith only [s1, s2, s3, s4, a1, a2, a3, a4]

/-- The two standard-tile differences are read through the actual contacts
of entries 0 and 4, and of entries 2 and 5. -/
theorem standard_register_increments (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let p := (f [Digit.one]).tOdd
    let q := (f [Digit.one]).tEven
    (f v).tEven.val (17, 7) - (f v).tEven.val (1, 0) =
        p.val (10, 4) - p.val 0 + q.val (7, 3) - q.val (1, 0) ∧
    (f v).tEven.val (10, 24) - (f v).tEven.val (-6, 17) =
        q.val (6, 6) - q.val 0 + p.val (8, 8) - p.val (-2, 7) - 13 := by
  let v : Word := [Digit.one, Digit.one]
  let r : Word := [Digit.one]
  let p := (f r).tOdd
  let q := (f r).tEven
  let P0 := stdPiece p (7, 3) 0
  let P2 := stdPiece p (-4, 10) (3, -7)
  let Q4 := stdPiece q 0 0
  let Q5 := stdPiece q (4, 18) (4, -10)
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v]
  have hr : r.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v, r]
  have hn : ¬ IsBase v := by simp [v, IsBase]
  have jv := (hg v hv).1
  have hp : p.dom = oddTile r := by
    rw [(WeakStepAssembly.slice_domains D f r (hg r hr).1).1, hS]
    rfl
  have hq : q.dom = evenTile r := CorrectedLQFam.tEven_dom D hS f r (hg r hr).1
  have he := second_word_entries D f
  have hs : RespectsPieces (f v).tEven (tEP D f v) := (jv.2.2.1.2.1 hn).2.1
  obtain ⟨c0, hc0⟩ := hs.2 P0 (List.mem_of_getElem? he.1)
  obtain ⟨c2, hc2⟩ := hs.2 P2 (List.mem_of_getElem? he.2.1)
  obtain ⟨c4, hc4⟩ := hs.2 Q4 (List.mem_of_getElem? he.2.2.1)
  obtain ⟨c5, hc5⟩ := hs.2 Q5 (List.mem_of_getElem? he.2.2.2.1)
  have h0a : ((17 : ℤ), (7 : ℤ)) - ((7 : ℤ), (3 : ℤ)) ∈ p.dom := by
    rw [hp]
    simpa using register_sites.1
  have h0b : ((7 : ℤ), (3 : ℤ)) - ((7 : ℤ), (3 : ℤ)) ∈ p.dom := by
    rw [hp]
    simpa using register_sites.2.1
  have h2a : ((-6 : ℤ), (17 : ℤ)) - ((-4 : ℤ), (10 : ℤ)) ∈ p.dom := by
    rw [hp]
    simpa using register_sites.2.2.2.1
  have h2b : ((4 : ℤ), (18 : ℤ)) - ((-4 : ℤ), (10 : ℤ)) ∈ p.dom := by
    rw [hp]
    simpa using register_sites.2.2.1
  have h4a : ((7 : ℤ), (3 : ℤ)) - (0 : Site) ∈ q.dom := by
    rw [hq]
    simpa using register_sites.2.2.2.2.2.1
  have h4b : ((1 : ℤ), (0 : ℤ)) - (0 : Site) ∈ q.dom := by
    rw [hq]
    simpa using register_sites.2.2.2.2.2.2.1
  have h5a : ((10 : ℤ), (24 : ℤ)) - ((4 : ℤ), (18 : ℤ)) ∈ q.dom := by
    rw [hq]
    simpa using register_sites.2.2.2.2.2.2.2.1
  have h5b : ((4 : ℤ), (18 : ℤ)) - ((4 : ℤ), (18 : ℤ)) ∈ q.dom := by
    rw [hq]
    simpa using register_sites.2.2.2.2.2.2.2.2.1
  have x0 := read_registered_piece (f v).tEven p (7, 3) 0 c0 hc0 (17, 7) h0a
  have x1 := read_registered_piece (f v).tEven p (7, 3) 0 c0 hc0 (7, 3) h0b
  have x2 := read_registered_piece (f v).tEven p (-4, 10) (3, -7) c2 hc2 (-6, 17) h2a
  have x3 := read_registered_piece (f v).tEven p (-4, 10) (3, -7) c2 hc2 (4, 18) h2b
  have x4 := read_registered_piece (f v).tEven q 0 0 c4 hc4 (7, 3) h4a
  have x5 := read_registered_piece (f v).tEven q 0 0 c4 hc4 (1, 0) h4b
  have x6 := read_registered_piece (f v).tEven q (4, 18) (4, -10) c5 hc5 (10, 24) h5a
  have x7 := read_registered_piece (f v).tEven q (4, 18) (4, -10) c5 hc5 (4, 18) h5b
  norm_num [dotS] at x0 x1 x2 x3 x4 x5 x6 x7
  constructor <;> linarith only [x0, x1, x2, x3, x4, x5, x6, x7]

/-- At the second word the standard difference equals the inherited
alternate transverse-period constant. -/
theorem second_word_period_identity (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    ∀ K : ℤ,
      (∀ x ∈ (f v).aOdd.dom, x + vP2 u ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + vP2 u) - (f v).aOdd.val x - dotS (aP2 u) x = K) →
      (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) = K := by
  let v : Word := [Digit.one, Digit.one]
  let u := v ++ [Digit.one]
  have hv : v.length < (u ++ [Digit.three]).length := by simp [v, u]
  have hJ := (hg v hv).1
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hp : vP2 u = ((-7 : ℤ), (17 : ℤ)) := by decide
  have ha : aP2 u = ((5 : ℤ), (-12 : ℤ)) := by decide
  have hx : ((1 : ℤ), (0 : ℤ)) ∈ (f v).aOdd.dom := by
    rw [hAlt]
    exact witness_domains.2.2.1
  have hxp : ((1 : ℤ), (0 : ℤ)) + vP2 u ∈ (f v).aOdd.dom := by
    rw [hp, hAlt]
    simpa using witness_domains.2.1
  change ∀ K : ℤ,
    (∀ x ∈ (f v).aOdd.dom, x + vP2 u ∈ (f v).aOdd.dom →
      (f v).aOdd.val (x + vP2 u) - (f v).aOdd.val x - dotS (aP2 u) x = K) →
    (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) = K
  intro K hK
  have hk := hK ((1 : ℤ), (0 : ℤ)) hx hxp
  rw [hp, ha] at hk
  norm_num [dotS] at hk
  have hnormal := alternate_standard_increment D hS f hg
  have hstd := standard_register_increments D hS f hg
  have hinc := register_increment_identity D hS hA f _ hg (by decide)
  linarith only [hk, hnormal, hstd.1, hstd.2, hinc]

/-- The actual second-word row-one constants satisfy the additive tie. -/
theorem second_word_row_one_constant_tie (D : JointData)
    (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hL : D.lSides = paperLSides) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
      ∀ x ∈ (H 0).placed, x ∈ Q.placed →
        ∀ y ∈ (H 0).placed, y ∈ (H 1).placed →
        ∀ z ∈ (H 1).placed, z ∈ Q.placed →
        (pieceVal (H 0) x - pieceVal P x) -
          (pieceVal (H 0) y - pieceVal (H 1) y) =
            pieceVal (H 1) z - pieceVal P z := by
  obtain ⟨K, hK, he, htie⟩ := row_one_constant_tie_iff_period D hS hA hB hL f hg
  exact ⟨he, htie.mpr (second_word_period_identity D hS hA hB f hg K hK)⟩

end FLatticePaper.Tiles.LOppAltZeroSecondWordPeriod
