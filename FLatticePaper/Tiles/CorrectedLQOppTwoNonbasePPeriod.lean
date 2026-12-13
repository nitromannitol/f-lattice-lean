import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStemValues

/-! # The first period and the retained opposite odd copy

The retained P reading of the opposite even child is a first-period translate
of entry five in the alternate even decomposition.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbasePPeriod

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly SiteStrings CorrectedHeadHeights
open CorrectedLQOppTwoNonbaseStemValues
open AltParentSharedCopies AltParentSharedSites AltParentMinusSites

/-- The signed first period from the retained P placement to entry five. -/
def pPeriod (v : Word) : Site :=
  let u := v ++ [Digit.two]
  let X := vP1 u + vQ1 u
  if W1Odd v then X else -X

/-- The physical standard odd copy underlying the retained P reading. -/
def placedP (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.two]
  let C := CorrectedHeadColumn.evenOff u true false +
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  stdPiece (f v).tOdd (C + CorrectedLQOppStd2.pSubOff u true)
    (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true + CorrectedLQOppStd2.pSubAff u true)

set_option maxHeartbeats 400000 in
/-- Entry five is reached from the retained P placement by the signed first
period; the affine factors agree in both phases. -/
theorem period_frame (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    let X := vP1 u + vQ1 u
    let Eoff := altOff u (altQ0Coeff (W1Odd u) .p1Minus)
    let Eaff := altAff u (altQ0Coeff (W1Odd u) .p1Minus)
    X = texV1Even ((parentsAt u).current .even) ∧
    (placedP f v).off - O + pPeriod v = Eoff ∧
    (placedP f v).aff = Eaff ∧
    Eaff = aP2 u + aQ2 u := by
  dsimp only
  let u := v ++ [Digit.two]
  let X := vP1 u + vQ1 u
  have hphase : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  have hphase3 : W1Odd (u ++ [Digit.three]) = W1Odd v := by
    rw [ConnectedAltL.W1Odd_snoc_three, hphase]
  have hword : u ++ [Digit.three] = v ++ [Digit.two, Digit.three] := by simp [u]
  have hphaseFlat : W1Odd (v ++ [Digit.two, Digit.three]) = W1Odd v := hword ▸ hphase3
  have hparents : parentsAt (v ++ [Digit.two, Digit.three]) =
      ((parentsAt v).step Digit.two).step Digit.three := by
    rw [← hword, parentsAt_append_singleton]
    simp [u, parentsAt_append_singleton]
  cases ho : W1Odd v <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Prod.ext
  all_goals simp [placedP, stdPiece, pPeriod, u, CorrectedLQOppStd.oppStd,
    CorrectedLQOppStd2.pSubOff, CorrectedLQOppStd2.pSubAff, CorrectedLQOpp.oppAff,
    p0Off, q0Off, p0Aff, q0Aff, offsetP0, offsetQ0, pairAffine,
    altOff, altAff, altQ0Coeff, coeffOff, coeffAffine, offsetA,
    hphase, hphaseFlat, hparents, ho, aP2, aQ2, vP1, vP2, vQ1, vQ2,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2] <;> ring

/-- The ordinary odd predecessor occurs at entry five of the alternate even
child. -/
theorem inherited_p_entry (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    (aEP D f u)[5]? = some (stdPiece (f v).tOdd
      (altOff u (altQ0Coeff (W1Odd u) .p1Minus))
      (altAff u (altQ0Coeff (W1Odd u) .p1Minus))) := by
  dsimp only
  have hb : below f (v ++ [Digit.two]) v = f v := below_of_lt f _ _ (by simp)
  have hr : (regsAt (v ++ [Digit.two])).1 = some v := by
    rw [WeakStepPaper.regsAt_snoc]
    rfl
  simp [aEP, tileAltEvenPieces, hr, regOdo, hb]

/-- The alternate even odometer has one increment along the signed first
period, wherever both sites lie in its domain. -/
theorem signed_first_period (D : JointData) (f : Word → JSlice) (v : Word)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    ∃ c : ℤ, ∀ y ∈ (f u).aEven.dom,
      y + pPeriod v ∈ (f u).aEven.dom →
      (f u).aEven.val (y + pPeriod v) - (f u).aEven.val y = c := by
  dsimp only
  let u := v ++ [Digit.two]
  let X := vP1 u + vQ1 u
  have hX : X = texV1Even ((parentsAt u).current .even) := (period_frame f v).1
  have hlat : LatticeSelfCompatible (f u).aEven X 0 := by
    rw [hX]
    exact (hg u hlen).2.2.2.2.2.2.1
  obtain ⟨c, hc⟩ := CorrectedLQ.shift_lattice _ _ _ hlat (!W1Odd v)
  refine ⟨-c, ?_⟩
  intro y hy hy'
  have he : y - (if !W1Odd v then X else -X) = y + pPeriod v := by
    cases ho : W1Odd v <;> simp [pPeriod, X, ho] <;> abel
  have h := hc y hy (by rw [he]; exact hy')
  rw [he] at h
  cases ho : W1Odd v <;> simp [ho, dotS] at h <;> linarith

/-- The shifted entry-five read supplies the alternate even value at every
point of the physical P copy. -/
theorem shifted_p_extension (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    ∃ c : ℤ, ∀ z ∈ (placedP f v).placed,
      z - O + pPeriod v ∈ (f u).aEven.dom ∧
      (f u).aEven.val (z - O + pPeriod v) = pieceVal (placedP f v) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let P := placedP f v
  let E := stdPiece (f v).tOdd (altOff u (altQ0Coeff (W1Odd u) .p1Minus))
    (altAff u (altQ0Coeff (W1Odd u) .p1Minus))
  let t := O - pPeriod v
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.2.2 : RespectsPieces (f u).aEven (aEP D f u))
  have hm : E ∈ aEP D f u := List.mem_of_getElem? (inherited_p_entry D f v)
  have frame := period_frame f v
  change _ ∧ P.off - O + pPeriod v = E.off ∧ P.aff = E.aff ∧ _ at frame
  have hoff : P.off = E.off + t := by
    dsimp [t]
    calc
      P.off = (P.off - O + pPeriod v) + (O - pPeriod v) := by abel
      _ = E.off + (O - pPeriod v) := by rw [frame.2.1]
  obtain ⟨c, hc⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hR E P hm t 0
    (by simp [P, E, placedP, stdPiece]) hoff
    (by simpa using frame.2.2.1)
    (by intro z _ _; simp [E, stdPiece])
  refine ⟨c, ?_⟩
  intro z hz
  have h := hc z hz (by simp [P, placedP, stdPiece])
  have he : z - t = z - O + pPeriod v := by dsimp [t]; abel
  rw [he] at h
  simpa [dotS] using h

/-- The selected Q copy lies in the common alternate extension and reads the
opposite child with a fixed difference. -/
theorem selected_q_extension (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q) (n : ℕ)
    (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    ∃ c : ℤ, ∀ z ∈ (placedQ f v q).placed,
      z - O ∈ (f u).aEven.dom ∧
      (f u).aEven.val (z - O) -
        ((f u).tEven.val (z - C) + dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z) = c := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let Q := placedQ f v q
  let E := stdPiece (f q).tEven (negCorner v false) (rise v)
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.2.2 : RespectsPieces (f u).aEven (aEP D f u))
  have hm : E ∈ aEP D f u :=
    List.mem_of_getElem? (CorrectedLQOppTwoNonbaseHead.inherited_entries D f v q hq).2
  have frame := (common_frame D f v q).2.1
  change Q = stdPiece (f q).tEven (negCorner v false + O) (rise v) at frame
  obtain ⟨k, hk⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hR E Q hm O 0
    (by rw [frame]; simp [E, stdPiece])
    (by rw [frame]; simp [E, stdPiece])
    (by rw [frame]; simp [E, stdPiece])
    (by intro z _ _; simp [E, stdPiece])
  obtain ⟨b, hb⟩ := selected_q_reading D f v q hv hq n hg hlen
  refine ⟨k - b, ?_⟩
  intro z hz
  have hj := hk z hz (by rw [frame]; simp [stdPiece])
  have hg' := hb z hz
  have hjv : (f u).aEven.val (z - O) = pieceVal Q z + k := by
    simpa [dotS] using hj.2
  exact ⟨hj.1, by linarith [hjv, hg']⟩

/-- On the retained odd side the physical P copy reads the opposite child
with a single affine-normalized constant. -/
theorem retained_p_reading (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedHeadColumn.evenOff u true false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    let side := if W1Odd v then Side.vPlus else Side.vMinus
    ∃ q : Word, ∃ c : ℤ, (regsAt v).2 = some q ∧
      ∀ z, z - (placedP f v).off ∈
          placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) →
        (f u).tEven.val (z - C) + dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z =
          pieceVal (placedP f v) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedHeadColumn.evenOff u true false +
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let po := CorrectedLQOppStd2.pSubOff u true
  let pa := CorrectedLQOppStd2.pSubAff u true
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  obtain ⟨q, cP, _, hq, hp, _, _⟩ :=
    CorrectedLQOppTwoNonbaseP.selected_child_values D hS hlS f v hv n hg hlen
  have hqv' : (regsAt v).2 = some q := by
    simpa [u, WeakStepPaper.regsAt_snoc, regStep] using hq
  refine ⟨q, cP - dotS pa C, hqv', ?_⟩
  intro z hz
  change z - (C + po) ∈
    placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) at hz
  have h := hp (z - (C + po)) hz
  have he : po + (z - (C + po)) = z - C := by abel
  rw [he] at h
  change (f u).tEven.val (z - C) +
      dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z =
    (f v).tOdd.val (z - (C + po)) +
      dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true + pa) z +
        (cP - dotS pa C)
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, mul_sub] at h ⊢
  linarith

set_option maxHeartbeats 400000 in
/-- The selected Q copy and the retained P side have the same value difference
between the common alternate extension and the opposite child.  The displayed
contact lies in both supports and fixes the common constant. -/
theorem tied_q_p_reading (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    let side := if W1Odd v then Side.vPlus else Side.vMinus
    let a : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let z₀ := C + CorrectedLQOppStd2.pSubOff u true + a
    ∃ q : Word, ∃ c : ℤ, (regsAt v).2 = some q ∧
      z₀ ∈ (placedQ f v q).placed ∧
      z₀ - (placedP f v).off ∈
        placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) ∧
      z₀ - O ∈ (f u).aEven.dom ∧
      (∀ z ∈ (placedQ f v q).placed,
        z - O ∈ (f u).aEven.dom ∧
        (f u).aEven.val (z - O) -
          ((f u).tEven.val (z - C) + dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z) = c) ∧
      (∀ z, z - (placedP f v).off ∈
          placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) →
        z - O ∈ (f u).aEven.dom →
        (f u).aEven.val (z - O) -
          ((f u).tEven.val (z - C) + dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z) = c) := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  let a : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
  let po := CorrectedLQOppStd2.pSubOff u true
  let z₀ := C + po + a
  obtain ⟨q, cP, hq, hp⟩ := retained_p_reading D hS hlS f v hv n hg hlen
  obtain ⟨q', _, hq', ha, hside, hcontact, _⟩ :=
    CorrectedLQOppTwoNonbase.positive_kept_contact D hS hlS f v hv n hg hlen
  have hqu : (regsAt u).2 = some q := by
    simpa [u, WeakStepPaper.regsAt_snoc, regStep] using hq
  have hqq : q' = q := Option.some.inj (hq'.symm.trans hqu)
  subst q'
  obtain ⟨cQ, hQ⟩ := selected_q_extension D f v q hv hq n hg hlen
  obtain ⟨k, hk⟩ := signed_first_period D f v n hg hlen
  obtain ⟨e, he⟩ := shifted_p_extension D f v hv n hg hlen
  have hzP : z₀ - (placedP f v).off ∈
      placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) := by
    change z₀ - (C + po) ∈ _
    have hz : z₀ - (C + po) = a := by dsimp [z₀]; abel
    rw [hz]
    exact ha
  have hzQ : z₀ ∈ (placedQ f v q).placed := by
    apply (LTransport.mem_placed_std _ _ _ _).2
    change z₀ - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom
    have hz : z₀ - (C + q0Off u .q1Plus) = po + a - q0Off u .q1Plus := by
      dsimp [z₀]; abel
    rw [hz]
    simpa [po, a, u, CorrectedLQOpp.oppSub] using hcontact
  have hpLaw : ∀ z, z - (placedP f v).off ∈
      placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) →
      z - O ∈ (f u).aEven.dom →
      (f u).aEven.val (z - O) -
        ((f u).tEven.val (z - C) + dotS (CorrectedLQOpp.oppAff (u ++ [Digit.three]) true) z) =
          e - k - cP := by
    intro z hz hj
    have hzPdom : z ∈ (placedP f v).placed := by
      apply (LTransport.mem_placed_std _ _ _ _).2
      exact (hside _ hz).2.1
    have hE := he z hzPdom
    have hK := hk (z - O) hj hE.1
    have hP := hp z hz
    linarith [hE.2, hK, hP]
  have hzJ := (hQ z₀ hzQ).1
  have htie : cQ = e - k - cP := by
    have h₁ := (hQ z₀ hzQ).2
    have h₂ := hpLaw z₀ hzP hzJ
    linarith
  refine ⟨q, cQ, hq, hzQ, hzP, hzJ, hQ, ?_⟩
  intro z hz hj
  rw [htie]
  exact hpLaw z hz hj

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbasePPeriod
