import FLatticePaper.Tiles.CorrectedLQOppStd
import FLatticePaper.Tiles.CorrectedAdjacentPCompat

/-! # The short L entry of the odd standard decomposition against its opposite Q copy (after `2 3^k 3`, `k ≥ 1`)

As `CorrectedLQOppStd` when the word before the run of threes ends with a `2` (and is not a power of `2`). The overlap with the
opposite copy now also meets a P sub-copy of `T(q_1)` (`P^-` for `+`, `P^+ + v_{p_1,2}` for `-`): moved by the translation of the
L-correction it is the P entry of the other sign of `aEP` of `u` translated by `± v_{q_0,1}` (`psub_off`, `psub_aff`), along
which the alternate odometer of `u` is compatible with affine factor `0` (`AltLatticeEven`). The overlap lies in the two
sub-copies, which meet (`OppSubStd2`, statements about sets), so the two readings of the copy share one constant (`opp_std2`). -/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)
open FLatticePaper.Tiles.TileStepAssembly (aEP tOP tEP)
open FLatticePaper.Tiles.LCorrecProps (evenLCells cellData domOdo)
open FLatticePaper.Tiles.CorrectedHeadColumn (evenOff)
open FLatticePaper.Tiles.CorrectedEvenRows (start)
open FLatticePaper.Tiles.CorrectedHeadHeights (outerAff)
open FLatticePaper.Tiles.CorrectedLAdjacentP (startAff)
open FLatticePaper.Tiles.CorrectedLQ (offQ affQ aEP_entries)
open FLatticePaper.Tiles.CorrectedLQOpp (oppOff oppAff oppSub opp_off opp_aff)
open FLatticePaper.Tiles.CorrectedLQOppStd (oppStd oppOff_eq lIdx oIdx tOP_opp lShort_ext_nd)

/-- The offset of the P sub-copy of `T(q_1)` in `tEP` of `u` met by `L^±` in the opposite copy. -/
def pSubOff (u : Word) (plus : Bool) : Site := if plus then q0Off u .p1DMinus else q0Off u .p1DPlus + vP2 u

/-- Its affine factor. -/
def pSubAff (u : Word) (plus : Bool) : Site := if plus then q0Aff u .p1DMinus else q0Aff u .p1DPlus + aP2 u

/-- The sign of the lattice step. -/
def lamS (w : Word) (plus : Bool) : Bool := !(plus == W1Odd w)

/-- The lattice step `± v_{q_0,1}`. -/
def lam (w : Word) (plus : Bool) : Site := if lamS w plus then vQ1 w else -vQ1 w

private theorem snoc1 (v : Word) :
    stripTrailing Digit.three v ++ List.replicate (trailingCount Digit.three v + 1) Digit.three = v ++ [Digit.three] := by
  rw [List.replicate_succ', ← List.append_assoc, JointRot.strip_append_replicate]

private theorem snoc2 (v : Word) :
    stripTrailing Digit.three v ++ List.replicate (trailingCount Digit.three v + 2) Digit.three =
      v ++ [Digit.three] ++ [Digit.three] := by
  rw [List.replicate_succ', ← List.append_assoc, snoc1]

set_option maxHeartbeats 400000 in
/-- **The P sub-copy is a lattice translate of the P entry of the other sign** (offsets). -/
theorem psub_off (v : Word) (plus : Bool) :
    pSubOff (v ++ [Digit.three]) plus + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus =
      start v (!plus) true + lam (v ++ [Digit.three] ++ [Digit.three]) plus +
        (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) := by
  have p1 := snoc1 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have p2 := snoc2 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 2)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  have o2 : W1Odd (v ++ [Digit.three] ++ [Digit.three]) = W1Odd v := by rw [ConnectedAltL.W1Odd_snoc_three, o1]
  simp only [pSubOff, oppOff, lam, lamS, evenOff, start, evenLInitOff, q0Off, p0Off, altOff, vP1, vP2, vQ1, vQ2, o1, o2,
    p1, p2]
  cases plus <;> cases h : W1Odd v
  all_goals apply Prod.ext
  all_goals simp [SurgicalAlt.altQ0Coeff, SurgicalDict.offsetQ0, SurgicalDict.offsetP0, SurgicalAlt.coeffOff, texV1Odd,
    texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- **The P sub-copy is a lattice translate of the P entry of the other sign** (affine factors). -/
theorem psub_aff (v : Word) (plus : Bool) :
    pSubAff (v ++ [Digit.three]) plus + oppAff (v ++ [Digit.three] ++ [Digit.three]) plus =
      startAff v (!plus) true +
        (outerAff (v ++ [Digit.three]) plus false + (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true)) := by
  have p1 := snoc1 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have p2 := snoc2 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 2)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  have o2 : W1Odd (v ++ [Digit.three] ++ [Digit.three]) = W1Odd v := by rw [ConnectedAltL.W1Odd_snoc_three, o1]
  simp only [pSubAff, oppAff, outerAff, startAff, evenLInitAff, q0Aff, p0Aff, altAff, aP2, o1, o2, p1, p2]
  cases plus <;> cases h : W1Odd v
  all_goals apply Prod.ext
  all_goals simp [SurgicalAlt.altQ0Coeff, SurgicalAlt.coeffAffine, pairAffine, offsetA]
  all_goals ring

/-- **The opposite copy meets the short L-correction in its two sub-copies, which meet** (statements about sets), after
`2 3^k 3` with `k ≥ 1`: a site of the overlap lies, in `T(q_1)`, in the Q sub-copy `oppSub` (even register tile) or in the P
sub-copy at `pSubOff` (odd register tile), and some site lies in both sub-copies. -/
def OppSubStd2 : Prop :=
  ∀ u : Word, EvenLDefined u → ¬ IsBase u → u.getLast? = some Digit.three →
    (stripTrailing Digit.three u).getLast? = some Digit.two →
    (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two)) = false → ∀ plus : Bool,
      (∀ y ∈ evenLCells u plus false, y - oppStd (u ++ [Digit.three]) plus ∈ evenTile u →
        y - oppStd (u ++ [Digit.three]) plus - q0Off u (oppSub plus) ∈
            (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt u).2 false).dom ∨
          y - oppStd (u ++ [Digit.three]) plus - pSubOff u plus ∈
            (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt u).1 true).dom) ∧
      ∃ z : Site, z - q0Off u (oppSub plus) ∈
          (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt u).2 false).dom ∧
        z - pSubOff u plus ∈
          (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt u).1 true).dom

set_option maxHeartbeats 400000 in
/-- **The short L entry of `tOP` against the opposite copy of `T(q_1)`**, after `2 3^k 3` with `k ≥ 1`, the stripped word not a
power of `2`. -/
theorem opp_std2 (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hgeo : OppSubStd2) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length) (hn : ¬ IsBase (v ++ [Digit.three]))
    (hs2 : (stripTrailing Digit.three v).getLast? = some Digit.two)
    (hnd : (stripTrailing Digit.three v).all (fun d => decide (d = Digit.two)) = false) (plus : Bool) :
    PairCompat (tOP D f (v ++ [Digit.three] ++ [Digit.three])) (lIdx (v ++ [Digit.three] ++ [Digit.three]) plus)
      (oIdx (v ++ [Digit.three] ++ [Digit.three]) plus) := by
  have lu : (v ++ [Digit.three]).length < (v ++ [Digit.three] ++ [Digit.three]).length := by simp
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  obtain ⟨hJu, hPu⟩ := hg _ lu
  obtain ⟨hJv, -⟩ := hg v (lv.trans lu)
  obtain ⟨-, hdefu⟩ := CorrectedAdjacentPCompat.defined v hn
  have hru2 : (regsAt (v ++ [Digit.three])).2 = some v := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hru1⟩, -⟩ := JointRot.regs_some _ hn
  have hru : regsAt (v ++ [Digit.three]) = (some u1, some v) := Prod.ext hru1 hru2
  have hl1 : u1.length < (v ++ [Digit.three]).length := JointInduction.regsAt_lt _ u1 (Or.inl hru1)
  obtain ⟨hJu1, -⟩ := hg u1 (hl1.trans lu)
  have hrw : (regsAt (v ++ [Digit.three] ++ [Digit.three])).2 = some (v ++ [Digit.three] ++ [Digit.three]).dropLast := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨hpE, -⟩ := CorrectedLAdjacentP.entries D f (v ++ [Digit.three]) plus false
  simp only [Bool.false_eq_true, ↓reduceIte] at hpE
  have hqE := tOP_opp D f (v ++ [Digit.three] ++ [Digit.three]) (by simp) (by simp) hrw plus
  rw [List.dropLast_concat] at hqE
  obtain ⟨cL, hcL⟩ := lShort_ext_nd D hS hA f v hg hn hnd plus
  have e1 : below f (v ++ [Digit.three]) u1 = f u1 := JointRot.below_of_lt f _ u1 hl1
  have e2 : below f (v ++ [Digit.three]) v = f v := JointRot.below_of_lt f _ v lv
  have h3u : (v ++ [Digit.three]).getLast? = some Digit.three := by simp
  have hRT := ((hJu.2.2.1.2.1 hn).2.1 : RespectsPieces (f (v ++ [Digit.three])).tEven (tEP D f (v ++ [Digit.three])))
  have hRG := ((hJu.2.2.1.2.1 hn).2.2.2 : RespectsPieces (f (v ++ [Digit.three])).aEven (aEP D f (v ++ [Digit.three])))
  -- the Q sub-copy
  have hYQ : stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (oppSub plus)) (q0Aff (v ++ [Digit.three]) (oppSub plus)) ∈
      tEP D f (v ++ [Digit.three]) := by
    cases plus <;> simp [tEP, tileEvenPieces, hru, regOdo, e2, oppSub]
  obtain ⟨cY, hcY⟩ := LTransport.transport_val _ _ hRT _ hYQ rfl (oppOff (v ++ [Digit.three] ++ [Digit.three]) plus)
    (oppAff (v ++ [Digit.three] ++ [Digit.three]) plus)
  obtain ⟨-, hEQ⟩ := aEP_entries D f v u1 hru hl1 (!plus)
  obtain ⟨κQ, hκQ⟩ := CorrectedLQ.transl_entry _ _ hRG _
    { stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (oppSub plus)) (q0Aff (v ++ [Digit.three]) (oppSub plus)) with
      off := q0Off (v ++ [Digit.three]) (oppSub plus) + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus
      aff := q0Aff (v ++ [Digit.three]) (oppSub plus) + oppAff (v ++ [Digit.three] ++ [Digit.three]) plus }
    (List.mem_of_getElem? hEQ)
    (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true))
    (outerAff (v ++ [Digit.three]) plus false + (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true))
    rfl (opp_off v plus) (opp_aff v plus) (fun _ _ _ => Set.notMem_empty _)
  -- the P sub-copy
  have hYP : stdPiece (f u1).tOdd (pSubOff (v ++ [Digit.three]) plus) (pSubAff (v ++ [Digit.three]) plus) ∈
      tEP D f (v ++ [Digit.three]) := by
    cases plus <;> simp [tEP, tileEvenPieces, hru, regOdo, e1, pSubOff, pSubAff, h3u]
  obtain ⟨cP, hcP⟩ := LTransport.transport_val _ _ hRT _ hYP rfl (oppOff (v ++ [Digit.three] ++ [Digit.three]) plus)
    (oppAff (v ++ [Digit.three] ++ [Digit.three]) plus)
  obtain ⟨-, hEP⟩ := CorrectedLAdjacentP.entries D f v (!plus) true
  simp only [↓reduceIte] at hEP
  obtain ⟨κP, hκP⟩ := CorrectedLQ.transl_entry _ _ hRG _
    { stdPiece (f u1).tOdd (pSubOff (v ++ [Digit.three]) plus) (pSubAff (v ++ [Digit.three]) plus) with
      off := pSubOff (v ++ [Digit.three]) plus + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus
      aff := pSubAff (v ++ [Digit.three]) plus + oppAff (v ++ [Digit.three] ++ [Digit.three]) plus }
    (List.mem_of_getElem? hEP)
    (lam (v ++ [Digit.three] ++ [Digit.three]) plus +
      (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)))
    (outerAff (v ++ [Digit.three]) plus false + (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true))
    (by show (f u1).tOdd = regOdo _ _ _ _ _; rw [hru1]; simp [regOdo, e1])
    (by show pSubOff (v ++ [Digit.three]) plus + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus =
        start v (!plus) true + _; rw [psub_off v plus]; abel)
    (by show pSubAff (v ++ [Digit.three]) plus + oppAff (v ++ [Digit.three] ++ [Digit.three]) plus =
        startAff v (!plus) true + _; rw [psub_aff v plus])
    (fun _ _ _ => Set.notMem_empty _)
  -- the lattice step of the alternate odometer of `u`
  have hv1 : vQ1 (v ++ [Digit.three] ++ [Digit.three]) =
      texV1Even ((parentsAt (v ++ [Digit.three])).current .even) := by
    rw [vQ1, (HorizontalStep.par_three _).2]
  have hlat : LatticeSelfCompatible (f (v ++ [Digit.three])).aEven (vQ1 (v ++ [Digit.three] ++ [Digit.three])) 0 := by
    rw [hv1]; exact hPu.2.2.2.2.2.1
  obtain ⟨cl, hcl⟩ := CorrectedLQ.shift_lattice _ _ _ hlat (lamS (v ++ [Digit.three] ++ [Digit.three]) plus)
  -- the domains and the set facts
  have hdL : ((f (v ++ [Digit.three])).lEven plus false).dom = evenLCells (v ++ [Digit.three]) plus false := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f _ hg _ lu hdefu plus false
    rwa [JointRot.below_of_lt f _ _ lu] at this
  have hdT : (f (v ++ [Digit.three])).tEven.dom = evenTile (v ++ [Digit.three]) :=
    CorrectedLQFam.tEven_dom D hS f _ hJu
  have hdTv : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJv
  have hdT1 : (f u1).tOdd.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains D f _ hJu1).1, hS]; rfl
  have hst : stripTrailing Digit.three (v ++ [Digit.three]) = stripTrailing Digit.three v := by
    rw [JointRot.stripTrailing_snoc]; rfl
  have hnbu : ¬ IsBase (v ++ [Digit.three]) := hn
  obtain ⟨hcov, z, hz1, hz2⟩ := hgeo _ hdefu hnbu h3u (by rw [hst]; exact hs2) (by rw [hst]; exact hnd) plus
  simp only [hru2, hru1] at hcov hz1 hz2
  -- the two readings of the copy share one constant (the tie point)
  have tie : κQ - cY = κP + cl - cP := by
    have zq : z + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (oppSub plus)) (q0Aff (v ++ [Digit.three]) (oppSub plus))).placed := by
      rw [add_sub_cancel_right, LTransport.mem_placed_std, hdTv]; simpa [regOdo, domOdo] using hz1
    have zp : z + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f u1).tOdd (pSubOff (v ++ [Digit.three]) plus) (pSubAff (v ++ [Digit.three]) plus)).placed := by
      rw [add_sub_cancel_right, LTransport.mem_placed_std, hdT1]; simpa [regOdo, domOdo] using hz2
    have a1 := hcY _ zq
    have a2 := hcP _ zp
    obtain ⟨m1, b1⟩ := hκQ _ ((CorrectedLQFam.mem_placed_mv _ _ _ _).2 zq) (Set.notMem_empty _)
    obtain ⟨m2, b2⟩ := hκP _ ((CorrectedLQFam.mem_placed_mv _ _ _ _).2 zp) (Set.notMem_empty _)
    have ez : z + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus -
        (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) -
        (if lamS (v ++ [Digit.three] ++ [Digit.three]) plus then vQ1 (v ++ [Digit.three] ++ [Digit.three])
          else -vQ1 (v ++ [Digit.three] ++ [Digit.three])) =
      z + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus -
        (lam (v ++ [Digit.three] ++ [Digit.three]) plus +
          (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true))) := by
      simp only [lam]; abel
    have l := hcl _ m1 (by rw [ez]; exact m2)
    rw [ez] at l
    simp only [pieceVal, stdPiece] at a1 a2 b1 b2
    have h0 : dotS (if lamS (v ++ [Digit.three] ++ [Digit.three]) plus then (0 : Site) else -0)
        (z + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus -
          (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true))) = 0 := by
      split_ifs <;> simp [dotS]
    rw [h0] at l
    linarith
  simp only [lIdx]
  intro p q hp hq
  rw [hpE, Option.some.injEq] at hp
  rw [hqE, Option.some.injEq] at hq
  subst hp hq
  refine ⟨κQ - cY - cL - dotS (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true)
      (evenOff (v ++ [Digit.three]) plus false), fun x hx1 hx2 _ _ => ?_⟩
  have hy := (LTransport.mem_placed_std _ _ _ x).1 hx1
  have hq' := (LTransport.mem_placed_std _ _ _ x).1 hx2
  have ex : x - evenOff (v ++ [Digit.three]) plus false - oppStd (v ++ [Digit.three] ++ [Digit.three]) plus =
      x - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus := by rw [oppOff_eq]; abel
  have c := (hcL _ hy).2
  have ey : x - evenOff (v ++ [Digit.three]) plus false - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true) =
      x - (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) := by
    abel
  rw [ey] at c
  rcases hcov _ (by rw [← hdL]; exact hy) (by rw [ex, ← hdT]; exact hq') with hs | hs
  · rw [ex] at hs
    have hyY : x - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (oppSub plus)) (q0Aff (v ++ [Digit.three]) (oppSub plus))).placed := by
      rw [LTransport.mem_placed_std, hdTv]; simpa [regOdo, domOdo] using hs
    have a := hcY x hyY
    have b := (hκQ x ((CorrectedLQFam.mem_placed_mv _ _ _ x).2 hyY) (Set.notMem_empty _)).2
    simp only [pieceVal, stdPiece] at a b c ⊢
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at a b c ⊢
    linarith
  · rw [ex] at hs
    have hyP : x - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f u1).tOdd (pSubOff (v ++ [Digit.three]) plus) (pSubAff (v ++ [Digit.three]) plus)).placed := by
      rw [LTransport.mem_placed_std, hdT1]; simpa [regOdo, domOdo] using hs
    have a := hcP x hyP
    obtain ⟨m2, b⟩ := hκP x ((CorrectedLQFam.mem_placed_mv _ _ _ x).2 hyP) (Set.notMem_empty _)
    have hm1 := (hcL _ hy).1
    rw [ey] at hm1
    have ex2 : x - (evenOff (v ++ [Digit.three]) plus false +
        (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) -
        (if lamS (v ++ [Digit.three] ++ [Digit.three]) plus then vQ1 (v ++ [Digit.three] ++ [Digit.three])
          else -vQ1 (v ++ [Digit.three] ++ [Digit.three])) =
      x - (lam (v ++ [Digit.three] ++ [Digit.three]) plus +
        (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true))) := by
      simp only [lam]; abel
    have l := hcl _ hm1 (by rw [ex2]; exact m2)
    rw [ex2] at l
    have h0 : dotS (if lamS (v ++ [Digit.three] ++ [Digit.three]) plus then (0 : Site) else -0)
        (x - (evenOff (v ++ [Digit.three]) plus false +
          (evenLInitOff (v ++ [Digit.three]) plus - start v plus true))) = 0 := by
      split_ifs <;> simp [dotS]
    rw [h0] at l
    simp only [pieceVal, stdPiece] at a b c ⊢
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at a b c l ⊢
    linarith

end FLatticePaper.Tiles.CorrectedLQOppStd2
