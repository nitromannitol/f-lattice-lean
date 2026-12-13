import FLatticePaper.Tiles.CorrectedLQ

/-! # The L entries of the even alternate decomposition at `2^j 3^k` against their adjacent Q copies

At `w = u 3` with `stripTrailing 3 u = 2^j`, the overlap of the elongated even L-correction `L` of `u` with its adjacent Q copy
of `T(q_1) = evenTile u` leaves `T(q_1)`: inside `T(q_1)` it lies on the kept vertical side, outside in the last head of `L`, and
the last head meets it inside `T(q_1)` (`AdjSideAltFam`, statements about sets). So the pair reduces to the last head against the
Q copy (`HeadQ`, `adj_alt_fam`). When `u` ends with a `3`, the last head and the sub-copy `Q^∓` of `T(q_1)` that it meets
(`LastHeadSub`) are the translates, with one affine change, of the last head of the elongated L-correction of `u.dropLast` and
of the adjacent Q copy in the even alternate decomposition of `u` (`head_off`, `head_aff`), so `HeadQ` follows from the even
alternate odometer of `u` (`headQ_step`). At `u = 2^j` it is a statement about the base tiles (`HeadQBaseInput`). -/

namespace FLatticePaper.Tiles.CorrectedLQFam

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)
open FLatticePaper.Tiles.TileStepAssembly (aEP tEP)
open FLatticePaper.Tiles.LCorrecProps (evenLCells cellData domOdo altOddT altEvenT)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.CorrectedLQ (vSide adjAlt offL affL offQ affQ offQ_eq affQ_eq aEP_entries)

/-! ### The last head -/

/-- The index of the last head of the elongated even L-correction of `u`. -/
def lastIdx (u : Word) : ℕ := 2 * trailingCount Digit.three u + 1

/-- The cells of the last head of the elongated even L-correction of `u`. -/
def lastHeadCells (u : Word) (plus : Bool) : Finset Site :=
  (JointRot.eHead cellData (fun v => domOdo (oddTile v)) (fun v => domOdo (evenTile v)) (fun v => domOdo (altOddT v))
    (fun v => domOdo (altEvenT v)) u plus (lastIdx u)).placed

/-- The last head of the elongated even L-correction of `u` over the family. -/
abbrev famHead (D : JointData) (f : Word → JSlice) (u : Word) (plus : Bool) : Piece :=
  JointRot.eHead D.S (fun v => (below f u v).tOdd) (fun v => (below f u v).tEven) (fun v => (below f u v).aOdd)
    (fun v => (below f u v).aEven) u plus (lastIdx u)

theorem famHead_mem (D : JointData) (f : Word → JSlice) (u : Word) (plus : Bool) :
    famHead D f u plus ∈ evenLPieces D.S (fun v => (below f u v).tOdd) (fun v => (below f u v).tEven)
      (fun v => (below f u v).aOdd) (fun v => (below f u v).aEven) u plus true := by
  rw [JointRot.evenLPieces_split]
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨lastIdx u, by simp only [lastIdx, if_true, Nat.sub_zero]; omega, rfl⟩

theorem famHead_exc (D : JointData) (f : Word → JSlice) (u : Word) (plus : Bool) : (famHead D f u plus).exc = ∅ := by
  simp [JointRot.eHead, lastIdx]

theorem famHead_placed (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D) (f : Word → JSlice)
    (u : Word) (gu : GoodBelow D f u.length) (plus : Bool) : (famHead D f u plus).placed = lastHeadCells u plus := by
  have h := CorrectedDomainsFamily.alt_reg_dom D hS hB f u gu (regsAt (stripTrailing Digit.three u)).1 true
    (fun v hv => lt_of_lt_of_le (JointInduction.regsAt_lt _ v (Or.inl hv)) (JointRot.stripTrailing_length_le _ u))
  simp only [famHead, lastHeadCells, JointRot.eHead, Piece.placed, h]

/-- The last head placed in `aEP` of `u ++ [3]`. -/
abbrev headPl (D : JointData) (f : Word → JSlice) (u : Word) (plus : Bool) : Piece :=
  { famHead D f u plus with
    off := (famHead D f u plus).off + offL (u ++ [Digit.three]) plus
    aff := (famHead D f u plus).aff + affL (u ++ [Digit.three]) plus }

/-- **The last head against the adjacent Q copy** in `aEP` of `u ++ [3]`. -/
def HeadQ (D : JointData) (f : Word → JSlice) (u : Word) (plus : Bool) : Prop :=
  ∃ c : ℤ, ∀ x ∈ (headPl D f u plus).placed,
    x ∈ (stdPiece (f u).tEven (offQ (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus)).placed →
      pieceVal (headPl D f u plus) x -
        pieceVal (stdPiece (f u).tEven (offQ (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus)) x = c

/-- **The last head against the adjacent Q copy at `2^j 3`**, a statement about the base tiles of `2^j` and of its alternate
register. -/
def HeadQBaseInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D →
    ∀ (f : Word → JSlice) (j : ℕ), 1 ≤ j → GoodBelow D f (j + 1) → ∀ plus : Bool,
      HeadQ D f (List.replicate j Digit.two) plus

/-! ### The sets -/

/-- **The overlap of the elongated L-correction with its adjacent Q copy at `2^j 3^k`** (statements about sets): inside
`T(q_1)` it lies on the kept vertical side, outside `T(q_1)` in the last head, and the last head meets it inside `T(q_1)`. -/
def AdjSideAltFam : Prop :=
  ∀ (u : Word), EvenLDefined u → ¬ IsBase (u ++ [Digit.three]) → (∀ d ∈ stripTrailing Digit.three u, d = Digit.two) →
    ∀ plus : Bool,
      (∀ y ∈ evenLCells u plus true, y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u →
        (y ∈ evenTile u → y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 (vSide (W1Odd u) plus))) ∧
        (y ∉ evenTile u → y ∈ lastHeadCells u plus)) ∧
      ∃ y ∈ lastHeadCells u plus, y ∈ evenTile u ∧ y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u

/-- The sub-copy `Q^∓` of `T(q_1)` in the even standard decomposition of `u` met by the last head of sign `±`. -/
def qSub (_u : Word) (plus : Bool) : SurgicalDict.Q0Piece := if plus then .q1Minus else .q1Plus

/-- **The last head meets the adjacent Q copy inside its sub-copy `Q^∓`** (a statement about sets), at `2^j 3^k` with
`k ≥ 1`. -/
def LastHeadSub : Prop :=
  ∀ (u : Word), EvenLDefined u → ¬ IsBase u → u.getLast? = some Digit.three →
    (∀ d ∈ stripTrailing Digit.three u, d = Digit.two) → ∀ plus : Bool,
      ∀ y ∈ lastHeadCells u plus, y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u →
        y - adjAlt (u ++ [Digit.three]) plus - q0Off u (qSub u plus) ∈ evenTile u.dropLast

/-! ### The translate -/

/-- The coefficient vector of the last head. -/
def lastCoeff (u : Word) (plus : Bool) : SurgicalAlt.AltCoeff :=
  (trailingCount Digit.three u : ℤ) • (JointRot.eK u plus).1 + (JointRot.eK u plus).2.1 + (JointRot.eK u plus).2.2.1 +
    ((lastIdx u : ℤ) + 1) • (JointRot.eK u plus).2.2.2

theorem famHead_off (D : JointData) (f : Word → JSlice) (u : Word) (plus : Bool) :
    (famHead D f u plus).off = evenLInitOff u plus + altOff (stripTrailing Digit.three u) (lastCoeff u plus) := rfl

theorem famHead_aff (D : JointData) (f : Word → JSlice) (u : Word) (plus : Bool) :
    (famHead D f u plus).aff = evenLInitAff u plus + altAff (stripTrailing Digit.three u) (lastCoeff u plus) := rfl

private theorem snoc_eq (v : Word) :
    stripTrailing Digit.three v ++ List.replicate (trailingCount Digit.three v + 1) Digit.three = v ++ [Digit.three] := by
  rw [List.replicate_succ', ← List.append_assoc, JointRot.strip_append_replicate]

private theorem snoc2_eq (v : Word) :
    stripTrailing Digit.three v ++ List.replicate (trailingCount Digit.three v + 2) Digit.three =
      v ++ [Digit.three] ++ [Digit.three] := by
  rw [List.replicate_succ', ← List.append_assoc, snoc_eq]

set_option maxHeartbeats 400000 in
/-- **The offsets of the translate**: the sub-copy `Q^∓` of the adjacent Q copy at `v 3 3` and the adjacent Q copy at `v 3`
differ by the translation that maps the last head of `v` (in `aEP` of `v 3`) to the last head of `v 3` (in `aEP` of
`v 3 3`). -/
theorem head_off (v : Word) (hW : W1Odd v = false)
    (hs2 : (stripTrailing Digit.three v).getLast? = some Digit.two) (plus : Bool) :
    q0Off (v ++ [Digit.three]) (qSub (v ++ [Digit.three]) plus) + offQ (v ++ [Digit.three] ++ [Digit.three]) plus =
      offQ (v ++ [Digit.three]) plus +
        ((evenLInitOff (v ++ [Digit.three]) plus +
            altOff (stripTrailing Digit.three (v ++ [Digit.three])) (lastCoeff (v ++ [Digit.three]) plus) +
            offL (v ++ [Digit.three] ++ [Digit.three]) plus) -
          (evenLInitOff v plus + altOff (stripTrailing Digit.three v) (lastCoeff v plus)) -
          offL (v ++ [Digit.three]) plus) := by
  have p0 := (JointRot.strip_append_replicate Digit.three v) ▸
    JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v)
  have p1 := snoc_eq v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have p2 := snoc2_eq v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 2)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  have o2 : W1Odd (v ++ [Digit.three] ++ [Digit.three]) = W1Odd v := by rw [ConnectedAltL.W1Odd_snoc_three, o1]
  have s1 : stripTrailing Digit.three (v ++ [Digit.three]) = stripTrailing Digit.three v := by
    rw [JointRot.stripTrailing_snoc]; rfl
  have t1 : trailingCount Digit.three (v ++ [Digit.three]) = trailingCount Digit.three v + 1 := by
    rw [JointRot.trailingCount_snoc]; rfl
  simp only [qSub, offQ, offL, lastCoeff, lastIdx, s1, t1, o1, o2, JointRot.eK, hW, decide_eq_true hs2, evenLInitOff,
    q0Off, altOff, vP1, vP2, vQ1, vQ2, p0, p1, p2]
  cases plus
  all_goals apply Prod.ext
  all_goals simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalDict.offsetQ0, SurgicalAlt.coeffOff, texV1Odd,
    texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- **The affine factors of the translate.** -/
theorem head_aff (v : Word) (hW : W1Odd v = false)
    (hs2 : (stripTrailing Digit.three v).getLast? = some Digit.two) (plus : Bool) :
    q0Aff (v ++ [Digit.three]) (qSub (v ++ [Digit.three]) plus) + affQ (v ++ [Digit.three] ++ [Digit.three]) plus =
      affQ (v ++ [Digit.three]) plus +
        ((evenLInitAff (v ++ [Digit.three]) plus +
            altAff (stripTrailing Digit.three (v ++ [Digit.three])) (lastCoeff (v ++ [Digit.three]) plus) +
            affL (v ++ [Digit.three] ++ [Digit.three]) plus) -
          (evenLInitAff v plus + altAff (stripTrailing Digit.three v) (lastCoeff v plus)) -
          affL (v ++ [Digit.three]) plus) := by
  have p0 := (JointRot.strip_append_replicate Digit.three v) ▸
    JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v)
  have p1 := snoc_eq v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have p2 := snoc2_eq v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 2)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  have o2 : W1Odd (v ++ [Digit.three] ++ [Digit.three]) = W1Odd v := by rw [ConnectedAltL.W1Odd_snoc_three, o1]
  have s1 : stripTrailing Digit.three (v ++ [Digit.three]) = stripTrailing Digit.three v := by
    rw [JointRot.stripTrailing_snoc]; rfl
  have t1 : trailingCount Digit.three (v ++ [Digit.three]) = trailingCount Digit.three v + 1 := by
    rw [JointRot.trailingCount_snoc]; rfl
  simp only [qSub, affQ, affL, lastCoeff, lastIdx, s1, t1, o1, o2, JointRot.eK, hW, decide_eq_true hs2, evenLInitAff,
    q0Aff, altAff, aP2, p0, p1, p2]
  cases plus
  all_goals apply Prod.ext
  all_goals simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalAlt.coeffAffine, pairAffine, offsetA]
  all_goals ring

/-! ### The last head against the adjacent Q copy -/

theorem mem_placed_mv (p : Piece) (t da y : Site) :
    y ∈ { p with off := p.off + t, aff := p.aff + da }.placed ↔ y - t ∈ p.placed :=
  LTransport.mem_placed_sub p t y

theorem tEven_dom (D : JointData) (hS : D.S = WeakStepPaper.paperS) (f : Word → JSlice) (u : Word)
    (hJ : IsJointSlice D f u) : (f u).tEven.dom = evenTile u := by
  rw [(WeakStepAssembly.slice_domains D f _ hJ).2, hS]; rfl

set_option maxHeartbeats 400000 in
/-- **The last head against the adjacent Q copy, from the even alternate odometer of `v 3`**: in `aEP` of `v 3 3` the last
head and the sub-copy `Q^∓` of the adjacent Q copy are translates (one translation, one affine change) of the last head of the
elongated L entry of `aEP` of `v 3` and of its adjacent Q entry. -/
theorem headQ_step (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D) (hsub : LastHeadSub)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length)
    (hdef : EvenLDefined (v ++ [Digit.three])) (hnb : ¬ IsBase (v ++ [Digit.three]))
    (hfam : ∀ d ∈ stripTrailing Digit.three (v ++ [Digit.three]), d = Digit.two) (plus : Bool) :
    HeadQ D f (v ++ [Digit.three]) plus := by
  set u := v ++ [Digit.three] with hu
  have h3 : u.getLast? = some Digit.three := by simp [hu]
  have hdl : u.dropLast = v := by simp [hu]
  have hlv : v.length < u.length := by simp [hu]
  have gu : GoodBelow D f u.length := fun y hy => hg y (by simp only [List.length_append, List.length_singleton]; omega)
  have s1 : stripTrailing Digit.three u = stripTrailing Digit.three v := by
    rw [hu, JointRot.stripTrailing_snoc]; rfl
  have hfv : ∀ d ∈ stripTrailing Digit.three v, d = Digit.two := s1 ▸ hfam
  have hpre : stripTrailing Digit.three v ≠ [] := by
    intro h0
    apply hnb
    refine Or.inr (Or.inl fun d hd => ?_)
    have e := JointRot.strip_append_replicate Digit.three u
    rw [s1, h0, List.nil_append] at e
    rw [← e] at hd
    exact List.eq_of_mem_replicate hd
  have hs2 : (stripTrailing Digit.three v).getLast? = some Digit.two := by
    rw [List.getLast?_eq_some_getLast hpre]
    exact congrArg some (hfv _ (List.getLast_mem hpre))
  have hW : W1Odd v = false := by
    have hv := JointRot.strip_append_replicate Digit.three v
    have hc : v.count Digit.one = 0 := by
      rw [List.count_eq_zero]
      intro h1
      rw [← hv] at h1
      rcases List.mem_append.1 h1 with h | h
      · exact absurd (hfv _ h) (by decide)
      · exact absurd (List.eq_of_mem_replicate h) (by decide)
    simp [W1Odd, phase, hc]
  have hdefv : EvenLDefined v := hdl ▸ CorrectedLQ.evenLDefined_dropLast u ⟨hnb, h3⟩
  have hr2 : (regsAt u).2 = some v := by rw [hu, WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hr1⟩, -⟩ := JointRot.regs_some u hnb
  have hr : regsAt u = (some u1, some v) := Prod.ext hr1 hr2
  have hl1 : u1.length < u.length := JointInduction.regsAt_lt u u1 (Or.inl hr1)
  obtain ⟨hJu, -⟩ := hg u (by simp only [List.length_append, List.length_singleton]; omega)
  obtain ⟨hJv, -⟩ := hg v (by simp only [hu, List.length_append, List.length_singleton]; omega)
  have hRT := ((hJu.2.2.1.2.1 hnb).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have hRG := ((hJu.2.2.1.2.1 hnb).2.2.2 : RespectsPieces (f u).aEven (aEP D f u))
  have hRL := (hJv.2.2.2.2 plus true hdefv).1
  obtain ⟨hEL, hEQ⟩ := aEP_entries D f v u1 hr hl1 plus
  rw [← hu] at hEL hEQ
  have e2 : below f u v = f v := JointRot.below_of_lt f u v hlv
  -- the sub-copy of the Q copy
  have hY : stdPiece (f v).tEven (q0Off u (qSub u plus)) (q0Aff u (qSub u plus)) ∈ tEP D f u := by
    cases plus <;> simp [tEP, tileEvenPieces, hr, regOdo, e2, qSub]
  obtain ⟨cY, hcY⟩ := LTransport.transport_val _ _ hRT _ hY rfl (offQ (u ++ [Digit.three]) plus)
    (affQ (u ++ [Digit.three]) plus)
  -- the translation and the affine change
  have ho : (headPl D f u plus).odo = (famHead D f v plus).odo := by
    show (famHead D f u plus).odo = (famHead D f v plus).odo
    unfold famHead JointRot.eHead
    simp only [s1]
    cases hrr : (regsAt (stripTrailing Digit.three v)).1 with
    | none => rfl
    | some r =>
      have hrl : r.length < v.length := lt_of_lt_of_le (JointInduction.regsAt_lt _ r (Or.inl hrr))
        (JointRot.stripTrailing_length_le _ v)
      simp only [regOdo, JointRot.below_of_lt f u r (by omega), JointRot.below_of_lt f v r hrl]
  obtain ⟨κ1, hκ1⟩ := CorrectedLQ.transl_sub (f u).aEven ((f v).lEven plus true) (aEP D f u) _ hRG hRL
    (offL u plus) (affL u plus) (List.mem_of_getElem? hEL) (famHead D f v plus) (headPl D f u plus)
    (famHead_mem D f v plus)
    ((famHead D f u plus).off + offL (u ++ [Digit.three]) plus - (famHead D f v plus).off - offL u plus)
    ((famHead D f u plus).aff + affL (u ++ [Digit.three]) plus - (famHead D f v plus).aff - affL u plus)
    ho (by show (famHead D f u plus).off + offL (u ++ [Digit.three]) plus = _; abel)
    (by show (famHead D f u plus).aff + affL (u ++ [Digit.three]) plus = _; abel)
    (fun _ _ _ => by rw [famHead_exc]; exact Set.notMem_empty _)
  obtain ⟨κ2, hκ2⟩ := CorrectedLQ.transl_entry (f u).aEven (aEP D f u) hRG
    (stdPiece (f v).tEven (offQ u plus) (affQ u plus))
    { stdPiece (f v).tEven (q0Off u (qSub u plus)) (q0Aff u (qSub u plus)) with
      off := (stdPiece (f v).tEven (q0Off u (qSub u plus)) (q0Aff u (qSub u plus))).off + offQ (u ++ [Digit.three]) plus,
      aff := (stdPiece (f v).tEven (q0Off u (qSub u plus)) (q0Aff u (qSub u plus))).aff + affQ (u ++ [Digit.three]) plus }
    (List.mem_of_getElem? hEQ)
    ((famHead D f u plus).off + offL (u ++ [Digit.three]) plus - (famHead D f v plus).off - offL u plus)
    ((famHead D f u plus).aff + affL (u ++ [Digit.three]) plus - (famHead D f v plus).aff - affL u plus) rfl
    (by rw [famHead_off, famHead_off, hu]; exact head_off v hW hs2 plus)
    (by rw [famHead_aff, famHead_aff, hu]; exact head_aff v hW hs2 plus)
    (fun _ _ _ => Set.notMem_empty _)
  -- the overlap lies in the sub-copy
  have hdT : (f u).tEven.dom = evenTile u := tEven_dom D hS f u hJu
  have hdTv : (f v).tEven.dom = evenTile v := tEven_dom D hS f v hJv
  refine ⟨κ2 - κ1 - cY, fun x hx hxq => ?_⟩
  have hx' : x - offL (u ++ [Digit.three]) plus ∈ lastHeadCells u plus := by
    rw [← famHead_placed D hS hB f u gu plus]
    exact (mem_placed_mv (famHead D f u plus) (offL (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus) x).1 hx
  have hxq' : x - offQ (u ++ [Digit.three]) plus ∈ evenTile u := by
    rw [← hdT]; exact (LTransport.mem_placed_std _ _ _ x).1 hxq
  have e1 : x - offL (u ++ [Digit.three]) plus - adjAlt (u ++ [Digit.three]) plus = x - offQ (u ++ [Digit.three]) plus := by
    rw [offQ_eq]; abel
  have hs := hsub u hdef hnb h3 hfam plus _ hx' (by rw [e1]; exact hxq')
  rw [e1, hdl] at hs
  have hyY : x - offQ (u ++ [Digit.three]) plus ∈
      (stdPiece (f v).tEven (q0Off u (qSub u plus)) (q0Aff u (qSub u plus))).placed := by
    rw [LTransport.mem_placed_std, hdTv]; exact hs
  have a := hcY x hyY
  have b := (hκ2 x ((mem_placed_mv (stdPiece (f v).tEven (q0Off u (qSub u plus)) (q0Aff u (qSub u plus)))
    (offQ (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus) x).2 hyY) (Set.notMem_empty _)).2
  have c := (hκ1 x hx (by show x ∉ (famHead D f u plus).exc; rw [famHead_exc]; exact Set.notMem_empty _)).2
  have hq : pieceVal (stdPiece (f u).tEven (offQ (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus)) x =
      (f u).tEven.val (x - offQ (u ++ [Digit.three]) plus) + dotS (affQ (u ++ [Digit.three]) plus) x := rfl
  rw [hq]
  linarith

set_option maxHeartbeats 400000 in
/-- **The L entries of `aEP` against their adjacent Q copies at `2^j 3^k`**, from the set facts `AdjSideAltFam` and the last
head against the Q copy. -/
theorem adj_alt_fam (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides) (hgeo : AdjSideAltFam) (f : Word → JSlice) (u : Word)
    (hg : GoodBelow D f (u ++ [Digit.three]).length) (hb : ¬ IsBase (u ++ [Digit.three])) (hdef : EvenLDefined u)
    (hfam : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two) (plus : Bool) (hh : HeadQ D f u plus) :
    PairCompat (aEP D f (u ++ [Digit.three])) (if plus then 0 else 3) (if plus then 1 else 2) := by
  have hl : u.length < (u ++ [Digit.three]).length := by simp
  have hr2 : (regsAt (u ++ [Digit.three])).2 = some u := by rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hr1⟩, -⟩ := JointRot.regs_some _ hb
  have hr : regsAt (u ++ [Digit.three]) = (some u1, some u) := Prod.ext hr1 hr2
  have hl1 : u1.length < (u ++ [Digit.three]).length := JointInduction.regsAt_lt _ u1 (Or.inl hr1)
  obtain ⟨hpE, hqE⟩ := aEP_entries D f u u1 hr hl1 plus
  obtain ⟨hJ, -⟩ := hg u hl
  have gu : GoodBelow D f u.length := fun x hx => hg x (by omega)
  have hRL := (hJ.2.2.2.2 plus true hdef).1
  have hdL : ((f u).lEven plus true).dom = evenLCells u plus true := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f (u ++ [Digit.three]) hg u hl hdef plus true
    rwa [JointRot.below_of_lt f _ u hl] at this
  have hdT : (f u).tEven.dom = evenTile u := tEven_dom D hS f u hJ
  obtain ⟨hgeo1, z0, hz0H, hz0T, hz0Q⟩ := hgeo u hdef hb hfam plus
  -- inside `T(q_1)`: the kept vertical side and the shift compatibility
  have hs : ∃ c : ℤ, ∀ y ∈ {y : Site | y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0
      (vSide (W1Odd u) plus))}, y ∈ ((f u).lEven plus true).dom ∧ y ∈ (f u).tEven.dom ∧
        ((f u).lEven plus true).val y = (f u).tEven.val y + c := by
    obtain ⟨-, c, hc'⟩ := (hJ.2.2.2.2 plus true hdef).2
    rw [hlS] at hc'
    refine ⟨c, fun y hy => hc' _ ?_ y hy⟩
    simpa [paperLSides] using CorrectedLQ.vSide_mem (W1Odd u) plus
  have hT : ∃ c : ℤ, ∀ y, y ∈ (f u).tEven.dom → y - adjAlt (u ++ [Digit.three]) plus ∈ (f u).tEven.dom →
      (f u).tEven.val y - (f u).tEven.val (y - adjAlt (u ++ [Digit.three]) plus) -
        dotS (if plus then aP2 (u ++ [Digit.three]) else -aP2 (u ++ [Digit.three])) y = c :=
    CorrectedLQ.shift_lattice _ _ _ (AltShiftFamily.shift_compat_family D hS hA f _ u1 u hg hb hr).2 plus
  let Lo : PartialOdometer := ⟨((f u).lEven plus true).dom.filter (· ∈ (f u).tEven.dom), ((f u).lEven plus true).val⟩
  obtain ⟨c1, hc1⟩ := CorrectedLQ.adj_core Lo ((f u).lEven plus true) (f u).tEven _ (adjAlt (u ++ [Digit.three]) plus)
    (offL (u ++ [Digit.three]) plus) (offQ (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus)
    (affQ (u ++ [Digit.three]) plus) _ (offQ_eq _ _) (affQ_eq _ _)
    ⟨0, fun y hy => ⟨(Finset.mem_filter.1 hy).1, (add_zero _).symm⟩⟩ hs hT (fun y hy hyd => by
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      rw [hdL] at hy1
      rw [hdT] at hy2 hyd
      exact (hgeo1 y hy1 hyd).1 hy2)
  -- the last head
  obtain ⟨cX, hcX⟩ := LTransport.transport_val _ _ hRL _ (famHead_mem D f u plus) (famHead_exc D f u plus)
    (offL (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus)
  obtain ⟨c2, hc2⟩ := hh
  have key1 : ∀ x, x - offL (u ++ [Digit.three]) plus ∈ ((f u).lEven plus true).dom →
      x - offL (u ++ [Digit.three]) plus ∈ (f u).tEven.dom → x - offQ (u ++ [Digit.three]) plus ∈ (f u).tEven.dom →
      pieceVal (stdPiece ((f u).lEven plus true) (offL (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus)) x -
        pieceVal (stdPiece (f u).tEven (offQ (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus)) x = c1 := by
    intro x h1 h2 h3
    exact hc1 x ((LTransport.mem_placed_std _ _ _ x).2 (Finset.mem_filter.2 ⟨h1, h2⟩))
      ((LTransport.mem_placed_std _ _ _ x).2 h3)
  have key2 : ∀ x, x - offL (u ++ [Digit.three]) plus ∈ lastHeadCells u plus →
      x - offQ (u ++ [Digit.three]) plus ∈ (f u).tEven.dom →
      pieceVal (stdPiece ((f u).lEven plus true) (offL (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus)) x -
        pieceVal (stdPiece (f u).tEven (offQ (u ++ [Digit.three]) plus) (affQ (u ++ [Digit.three]) plus)) x = c2 + cX := by
    intro x h1 h2
    rw [← famHead_placed D hS hB f u gu plus] at h1
    have a := hcX x h1
    have b := hc2 x ((mem_placed_mv (famHead D f u plus) (offL (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus)
      x).2 h1) ((LTransport.mem_placed_std _ _ _ x).2 h2)
    have hp : pieceVal (stdPiece ((f u).lEven plus true) (offL (u ++ [Digit.three]) plus) (affL (u ++ [Digit.three]) plus)) x =
        ((f u).lEven plus true).val (x - offL (u ++ [Digit.three]) plus) + dotS (affL (u ++ [Digit.three]) plus) x := rfl
    rw [hp]
    linarith
  have hzL : z0 ∈ ((f u).lEven plus true).dom := by
    have h := hz0H
    rw [← famHead_placed D hS hB f u gu plus] at h
    rw [hRL.1]; exact JointGlue.mem_pieceUnion.2 ⟨_, famHead_mem D f u plus, h⟩
  have ez : z0 + offL (u ++ [Digit.three]) plus - offL (u ++ [Digit.three]) plus = z0 := by abel
  have ezq : z0 + offL (u ++ [Digit.three]) plus - offQ (u ++ [Digit.three]) plus = z0 - adjAlt (u ++ [Digit.three]) plus := by
    rw [offQ_eq]; abel
  have hzc : c1 = c2 + cX := by
    have k1 := key1 (z0 + offL (u ++ [Digit.three]) plus) (by rw [ez]; exact hzL) (by rw [ez, hdT]; exact hz0T)
      (by rw [ezq, hdT]; exact hz0Q)
    have k2 := key2 (z0 + offL (u ++ [Digit.three]) plus) (by rw [ez]; exact hz0H) (by rw [ezq, hdT]; exact hz0Q)
    exact k1.symm.trans k2
  intro p q hp hq
  rw [hpE, Option.some.injEq] at hp
  rw [hqE, Option.some.injEq] at hq
  subst hp hq
  refine ⟨c1, fun x hx1 hx2 _ _ => ?_⟩
  have h1 := (LTransport.mem_placed_std _ _ _ x).1 hx1
  have h2 := (LTransport.mem_placed_std _ _ _ x).1 hx2
  have e1 : x - offL (u ++ [Digit.three]) plus - adjAlt (u ++ [Digit.three]) plus = x - offQ (u ++ [Digit.three]) plus := by
    rw [offQ_eq]; abel
  by_cases hxT : x - offL (u ++ [Digit.three]) plus ∈ evenTile u
  · exact key1 x h1 (by rw [hdT]; exact hxT) h2
  · rw [hzc]
    rw [hdL] at h1
    have hlast := (hgeo1 _ h1 (by rw [e1, ← hdT]; exact h2)).2 hxT
    exact key2 x hlast h2

/-- A word ending with a `3` whose stripped prefix is a nonempty power of `2` is not a base word. -/
theorem not_base_of_fam (u : Word) (hb : ¬ IsBase (u ++ [Digit.three])) (h3 : u.getLast? = some Digit.three) :
    ¬ IsBase u := by
  have hw := CorrectedLQ.w_eq u h3
  rintro (h | h | h)
  · simp [h] at h3
  · exact hb (Or.inr (Or.inl fun d hd => by
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl; exacts [h d hd, rfl]))
  · have h3m : Digit.three ∈ u := by rw [hw]; simp
    exact absurd (h _ h3m) (by decide)

/-- **The L entries of `aEP` against their adjacent Q copies at `2^j 3^k`**, from the set facts and the statement
`HeadQBaseInput` at `2^j 3`. -/
theorem adj_alt_fam_all (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides) (hgeo : AdjSideAltFam) (hsub : LastHeadSub)
    (hbase : HeadQBaseInput D) (f : Word → JSlice) (u : Word) (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hb : ¬ IsBase (u ++ [Digit.three])) (hdef : EvenLDefined u)
    (hfam : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two) (plus : Bool) :
    PairCompat (aEP D f (u ++ [Digit.three])) (if plus then 0 else 3) (if plus then 1 else 2) := by
  refine adj_alt_fam D hS hA hB hlS hgeo f u hg hb hdef hfam plus ?_
  have hu0 : u ≠ [] := by rintro rfl; exact hb (Or.inr (Or.inl (by simp)))
  by_cases h3 : u.getLast? = some Digit.three
  · have hw := CorrectedLQ.w_eq u h3
    have hnb := not_base_of_fam u hb h3
    rw [hw] at hg hdef hfam hnb ⊢
    exact headQ_step D hS hB hsub f u.dropLast hg hdef hnb hfam plus
  · obtain ⟨L, e, hL⟩ : ∃ L e, u = L ++ [e] := ⟨u.dropLast, u.getLast hu0, (List.dropLast_append_getLast hu0).symm⟩
    have hpre : stripTrailing Digit.three u = u := by
      rw [hL, JointRot.stripTrailing_snoc, if_neg]
      rintro rfl; rw [hL] at h3; simp at h3
    rw [hpre] at hfam
    have hrep : u = List.replicate u.length Digit.two := List.eq_replicate_iff.2 ⟨rfl, hfam⟩
    have hj : 1 ≤ u.length := List.length_pos_iff.2 hu0
    have := hbase hS hA hB f u.length hj (fun y hy => hg y (by simp; omega)) plus
    rwa [← hrep] at this

end FLatticePaper.Tiles.CorrectedLQFam
