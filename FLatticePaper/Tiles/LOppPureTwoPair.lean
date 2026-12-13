import FLatticePaper.Tiles.LOppPureTwoFamily
import FLatticePaper.Tiles.LOppPureTwoTests
import FLatticePaper.Tiles.LOppContact

/-! # The positive opposite pair at a pure-two prefix

The overlap is read through its two standard sub-copies. Their common site
identifies the two readings, while the positive short correction is compared to
the alternate even odometer away from its exceptional sites. -/

namespace FLatticePaper.Tiles.LOppPureTwoPair

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open JointFamily
open LOppPureTwoGeometry

set_option maxHeartbeats 400000 in
/-- The opposite pair follows from a comparison on the actual overlap and a
cover of that overlap by the two standard sub-copies. -/
theorem pair_of_overlap (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (plus : Bool)
    (hg : JointInduction.GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length)
    (hn : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hExt : ∃ c : ℤ, ∀ y ∈ ((f (v ++ [Digit.three])).lEven plus false).dom,
      y - CorrectedLQOppStd.oppStd (v ++ [Digit.three] ++ [Digit.three]) plus ∈ Standard.evenTile (v ++ [Digit.three]) →
      y - (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true) ∈
        (f (v ++ [Digit.three])).aEven.dom ∧
      (f (v ++ [Digit.three])).aEven.val
          (y - (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true)) =
        ((f (v ++ [Digit.three])).lEven plus false).val y +
          dotS (-(evenLInitAff (v ++ [Digit.three]) plus - CorrectedLAdjacentP.startAff v plus true)) y + c)
    (hcov : ∀ y ∈ LCorrecProps.evenLCells (v ++ [Digit.three]) plus false,
      y - CorrectedLQOppStd.oppStd (v ++ [Digit.three] ++ [Digit.three]) plus ∈ Standard.evenTile (v ++ [Digit.three]) →
      y - CorrectedLQOppStd.oppStd (v ++ [Digit.three] ++ [Digit.three]) plus - q0Off (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus) ∈
        (SurgicalWeak.regOdo LCorrecProps.cellData (fun x => LCorrecProps.domOdo (Standard.oddTile x)) (fun x => LCorrecProps.domOdo (Standard.evenTile x))
          (SurgicalWeak.regsAt (v ++ [Digit.three])).2 false).dom ∨
      y - CorrectedLQOppStd.oppStd (v ++ [Digit.three] ++ [Digit.three]) plus - CorrectedLQOppStd2.pSubOff (v ++ [Digit.three]) plus ∈
        (SurgicalWeak.regOdo LCorrecProps.cellData (fun x => LCorrecProps.domOdo (Standard.oddTile x)) (fun x => LCorrecProps.domOdo (Standard.evenTile x))
          (SurgicalWeak.regsAt (v ++ [Digit.three])).1 true).dom) :
    TileCompatInputs.PairCompat (TileStepAssembly.tOP D f (v ++ [Digit.three] ++ [Digit.three]))
      (CorrectedLQOppStd.lIdx (v ++ [Digit.three] ++ [Digit.three]) plus)
      (CorrectedLQOppStd.oIdx (v ++ [Digit.three] ++ [Digit.three]) plus) := by
  have lu : (v ++ [Digit.three]).length < (v ++ [Digit.three] ++ [Digit.three]).length := by simp
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  obtain ⟨hJu, hPu⟩ := hg _ lu
  obtain ⟨hJv, -⟩ := hg v (lv.trans lu)
  obtain ⟨-, hdefu⟩ := CorrectedAdjacentPCompat.defined v hn
  have hru2 : (SurgicalWeak.regsAt (v ++ [Digit.three])).2 = some v := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hru1⟩, -⟩ := JointRot.regs_some _ hn
  have hru : SurgicalWeak.regsAt (v ++ [Digit.three]) = (some u1, some v) := Prod.ext hru1 hru2
  have hl1 : u1.length < (v ++ [Digit.three]).length := JointInduction.regsAt_lt _ u1 (Or.inl hru1)
  obtain ⟨hJu1, -⟩ := hg u1 (hl1.trans lu)
  have hrw : (SurgicalWeak.regsAt (v ++ [Digit.three] ++ [Digit.three])).2 = some (v ++ [Digit.three] ++ [Digit.three]).dropLast := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨hpE, -⟩ := CorrectedLAdjacentP.entries D f (v ++ [Digit.three]) plus false
  simp only [Bool.false_eq_true, ↓reduceIte] at hpE
  have hqE := CorrectedLQOppStd.tOP_opp D f (v ++ [Digit.three] ++ [Digit.three]) (by simp) (by simp) hrw plus
  rw [List.dropLast_concat] at hqE
  obtain ⟨cL, hcL⟩ := hExt
  have e1 : below f (v ++ [Digit.three]) u1 = f u1 := JointRot.below_of_lt f _ u1 hl1
  have e2 : below f (v ++ [Digit.three]) v = f v := JointRot.below_of_lt f _ v lv
  have h3u : (v ++ [Digit.three]).getLast? = some Digit.three := by simp
  have hRT := ((hJu.2.2.1.2.1 hn).2.1 : RespectsPieces (f (v ++ [Digit.three])).tEven (TileStepAssembly.tEP D f (v ++ [Digit.three])))
  have hRG := ((hJu.2.2.1.2.1 hn).2.2.2 : RespectsPieces (f (v ++ [Digit.three])).aEven (TileStepAssembly.aEP D f (v ++ [Digit.three])))
  -- the Q sub-copy
  have hYQ : stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus)) (q0Aff (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus)) ∈
      TileStepAssembly.tEP D f (v ++ [Digit.three]) := by
    cases plus <;> simp [TileStepAssembly.tEP, tileEvenPieces, hru, SurgicalWeak.regOdo, e2, CorrectedLQOpp.oppSub]
  obtain ⟨cY, hcY⟩ := LTransport.transport_val _ _ hRT _ hYQ rfl (CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus)
    (CorrectedLQOpp.oppAff (v ++ [Digit.three] ++ [Digit.three]) plus)
  obtain ⟨-, hEQ⟩ := CorrectedLQ.aEP_entries D f v u1 hru hl1 (!plus)
  obtain ⟨κQ, hκQ⟩ := CorrectedLQ.transl_entry _ _ hRG _
    { stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus)) (q0Aff (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus)) with
      off := q0Off (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus) + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus
      aff := q0Aff (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus) + CorrectedLQOpp.oppAff (v ++ [Digit.three] ++ [Digit.three]) plus }
    (List.mem_of_getElem? hEQ)
    (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true))
    (CorrectedHeadHeights.outerAff (v ++ [Digit.three]) plus false + (evenLInitAff (v ++ [Digit.three]) plus - CorrectedLAdjacentP.startAff v plus true))
    rfl (CorrectedLQOpp.opp_off v plus) (CorrectedLQOpp.opp_aff v plus) (fun _ _ _ => Set.notMem_empty _)
  -- the P sub-copy
  have hYP : stdPiece (f u1).tOdd (CorrectedLQOppStd2.pSubOff (v ++ [Digit.three]) plus) (CorrectedLQOppStd2.pSubAff (v ++ [Digit.three]) plus) ∈
      TileStepAssembly.tEP D f (v ++ [Digit.three]) := by
    cases plus <;> simp [TileStepAssembly.tEP, tileEvenPieces, hru, SurgicalWeak.regOdo, e1, CorrectedLQOppStd2.pSubOff, CorrectedLQOppStd2.pSubAff, h3u]
  obtain ⟨cP, hcP⟩ := LTransport.transport_val _ _ hRT _ hYP rfl (CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus)
    (CorrectedLQOpp.oppAff (v ++ [Digit.three] ++ [Digit.three]) plus)
  obtain ⟨-, hEP⟩ := CorrectedLAdjacentP.entries D f v (!plus) true
  simp only [↓reduceIte] at hEP
  obtain ⟨κP, hκP⟩ := CorrectedLQ.transl_entry _ _ hRG _
    { stdPiece (f u1).tOdd (CorrectedLQOppStd2.pSubOff (v ++ [Digit.three]) plus) (CorrectedLQOppStd2.pSubAff (v ++ [Digit.three]) plus) with
      off := CorrectedLQOppStd2.pSubOff (v ++ [Digit.three]) plus + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus
      aff := CorrectedLQOppStd2.pSubAff (v ++ [Digit.three]) plus + CorrectedLQOpp.oppAff (v ++ [Digit.three] ++ [Digit.three]) plus }
    (List.mem_of_getElem? hEP)
    (CorrectedLQOppStd2.lam (v ++ [Digit.three] ++ [Digit.three]) plus +
      (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true)))
    (CorrectedHeadHeights.outerAff (v ++ [Digit.three]) plus false + (evenLInitAff (v ++ [Digit.three]) plus - CorrectedLAdjacentP.startAff v plus true))
    (by show (f u1).tOdd = SurgicalWeak.regOdo _ _ _ _ _; rw [hru1]; simp [SurgicalWeak.regOdo, e1])
    (by show CorrectedLQOppStd2.pSubOff (v ++ [Digit.three]) plus + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus =
        CorrectedEvenRows.start v (!plus) true + _; rw [CorrectedLQOppStd2.psub_off v plus]; abel)
    (by show CorrectedLQOppStd2.pSubAff (v ++ [Digit.three]) plus + CorrectedLQOpp.oppAff (v ++ [Digit.three] ++ [Digit.three]) plus =
        CorrectedLAdjacentP.startAff v (!plus) true + _; rw [CorrectedLQOppStd2.psub_aff v plus])
    (fun _ _ _ => Set.notMem_empty _)
  -- the lattice step of the alternate odometer of `u`
  have hv1 : vQ1 (v ++ [Digit.three] ++ [Digit.three]) =
      texV1Even ((parentsAt (v ++ [Digit.three])).current .even) := by
    rw [vQ1, (HorizontalStep.par_three _).2]
  have hlat : LatticeSelfCompatible (f (v ++ [Digit.three])).aEven (vQ1 (v ++ [Digit.three] ++ [Digit.three])) 0 := by
    rw [hv1]; exact hPu.2.2.2.2.2.1
  obtain ⟨cl, hcl⟩ := CorrectedLQ.shift_lattice _ _ _ hlat (CorrectedLQOppStd2.lamS (v ++ [Digit.three] ++ [Digit.three]) plus)
  -- the domains and the set facts
  have hdL : ((f (v ++ [Digit.three])).lEven plus false).dom = LCorrecProps.evenLCells (v ++ [Digit.three]) plus false := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f _ hg _ lu hdefu plus false
    rwa [JointRot.below_of_lt f _ _ lu] at this
  have hdT : (f (v ++ [Digit.three])).tEven.dom = Standard.evenTile (v ++ [Digit.three]) :=
    CorrectedLQFam.tEven_dom D hS f _ hJu
  have hdTv : (f v).tEven.dom = Standard.evenTile v := CorrectedLQFam.tEven_dom D hS f v hJv
  have hdT1 : (f u1).tOdd.dom = Standard.oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains D f _ hJu1).1, hS]; rfl
  obtain ⟨z, hz1, hz2⟩ := LOppContact.opposite_subcopies_meet v hn plus
  simp only [hru2, hru1] at hcov hz1 hz2
  -- the two readings of the copy share one constant (the tie point)
  have tie : κQ - cY = κP + cl - cP := by
    have zq : z + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus - CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus)) (q0Aff (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus))).placed := by
      rw [add_sub_cancel_right, LTransport.mem_placed_std, hdTv]; simpa [SurgicalWeak.regOdo, LCorrecProps.domOdo] using hz1
    have zp : z + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus - CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f u1).tOdd (CorrectedLQOppStd2.pSubOff (v ++ [Digit.three]) plus) (CorrectedLQOppStd2.pSubAff (v ++ [Digit.three]) plus)).placed := by
      rw [add_sub_cancel_right, LTransport.mem_placed_std, hdT1]; simpa [SurgicalWeak.regOdo, LCorrecProps.domOdo] using hz2
    have a1 := hcY _ zq
    have a2 := hcP _ zp
    obtain ⟨m1, b1⟩ := hκQ _ ((CorrectedLQFam.mem_placed_mv _ _ _ _).2 zq) (Set.notMem_empty _)
    obtain ⟨m2, b2⟩ := hκP _ ((CorrectedLQFam.mem_placed_mv _ _ _ _).2 zp) (Set.notMem_empty _)
    have ez : z + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus -
        (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true)) -
        (if CorrectedLQOppStd2.lamS (v ++ [Digit.three] ++ [Digit.three]) plus then vQ1 (v ++ [Digit.three] ++ [Digit.three])
          else -vQ1 (v ++ [Digit.three] ++ [Digit.three])) =
      z + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus -
        (CorrectedLQOppStd2.lam (v ++ [Digit.three] ++ [Digit.three]) plus +
          (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true))) := by
      simp only [CorrectedLQOppStd2.lam]; abel
    have l := hcl _ m1 (by rw [ez]; exact m2)
    rw [ez] at l
    simp only [JointGlue.pieceVal, stdPiece] at a1 a2 b1 b2
    have h0 : dotS (if CorrectedLQOppStd2.lamS (v ++ [Digit.three] ++ [Digit.three]) plus then (0 : Site) else -0)
        (z + CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus -
          (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true))) = 0 := by
      split_ifs <;> simp [dotS]
    rw [h0] at l
    linarith
  simp only [CorrectedLQOppStd.lIdx]
  intro p q hp hq
  rw [hpE, Option.some.injEq] at hp
  rw [hqE, Option.some.injEq] at hq
  subst hp hq
  refine ⟨κQ - cY - cL - dotS (evenLInitAff (v ++ [Digit.three]) plus - CorrectedLAdjacentP.startAff v plus true)
      (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false), fun x hx1 hx2 _ _ => ?_⟩
  have hy := (LTransport.mem_placed_std _ _ _ x).1 hx1
  have hq' := (LTransport.mem_placed_std _ _ _ x).1 hx2
  have ex : x - CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false - CorrectedLQOppStd.oppStd (v ++ [Digit.three] ++ [Digit.three]) plus =
      x - CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus := by rw [CorrectedLQOppStd.oppOff_eq]; abel
  have hmem : x - CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false - CorrectedLQOppStd.oppStd (v ++ [Digit.three] ++ [Digit.three]) plus ∈
      Standard.evenTile (v ++ [Digit.three]) := by rw [ex, ← hdT]; exact hq'
  have c := (hcL _ hy hmem).2
  have ey : x - CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false - (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true) =
      x - (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true)) := by
    abel
  rw [ey] at c
  rcases hcov _ (by rw [← hdL]; exact hy) (by rw [ex, ← hdT]; exact hq') with hs | hs
  · rw [ex] at hs
    have hyY : x - CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus)) (q0Aff (v ++ [Digit.three]) (CorrectedLQOpp.oppSub plus))).placed := by
      rw [LTransport.mem_placed_std, hdTv]; simpa [SurgicalWeak.regOdo, LCorrecProps.domOdo] using hs
    have a := hcY x hyY
    have b := (hκQ x ((CorrectedLQFam.mem_placed_mv _ _ _ x).2 hyY) (Set.notMem_empty _)).2
    simp only [JointGlue.pieceVal, stdPiece] at a b c ⊢
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at a b c ⊢
    linarith
  · rw [ex] at hs
    have hyP : x - CorrectedLQOpp.oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
        (stdPiece (f u1).tOdd (CorrectedLQOppStd2.pSubOff (v ++ [Digit.three]) plus) (CorrectedLQOppStd2.pSubAff (v ++ [Digit.three]) plus)).placed := by
      rw [LTransport.mem_placed_std, hdT1]; simpa [SurgicalWeak.regOdo, LCorrecProps.domOdo] using hs
    have a := hcP x hyP
    obtain ⟨m2, b⟩ := hκP x ((CorrectedLQFam.mem_placed_mv _ _ _ x).2 hyP) (Set.notMem_empty _)
    have hm1 := (hcL _ hy hmem).1
    rw [ey] at hm1
    have ex2 : x - (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false +
        (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true)) -
        (if CorrectedLQOppStd2.lamS (v ++ [Digit.three] ++ [Digit.three]) plus then vQ1 (v ++ [Digit.three] ++ [Digit.three])
          else -vQ1 (v ++ [Digit.three] ++ [Digit.three])) =
      x - (CorrectedLQOppStd2.lam (v ++ [Digit.three] ++ [Digit.three]) plus +
        (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true))) := by
      simp only [CorrectedLQOppStd2.lam]; abel
    have l := hcl _ hm1 (by rw [ex2]; exact m2)
    rw [ex2] at l
    have h0 : dotS (if CorrectedLQOppStd2.lamS (v ++ [Digit.three] ++ [Digit.three]) plus then (0 : Site) else -0)
        (x - (CorrectedHeadColumn.evenOff (v ++ [Digit.three]) plus false +
          (evenLInitOff (v ++ [Digit.three]) plus - CorrectedEvenRows.start v plus true))) = 0 := by
      split_ifs <;> simp [dotS]
    rw [h0] at l
    simp only [JointGlue.pieceVal, stdPiece] at a b c ⊢
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at a b c l ⊢
    linarith

/-- On the positive pure-two overlap the preceding even register and the odd
register cover the opposite standard tile. -/
theorem positive_cover (m k : ℕ) :
    let u := word m (k + 1)
    ∀ y ∈ LCorrecProps.evenLCells u true false, y - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true ∈ Standard.evenTile u →
      y - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true - q0Off u (CorrectedLQOpp.oppSub true) ∈
        (SurgicalWeak.regOdo LCorrecProps.cellData (fun x => LCorrecProps.domOdo (Standard.oddTile x)) (fun x => LCorrecProps.domOdo (Standard.evenTile x))
          (SurgicalWeak.regsAt u).2 false).dom ∨
      y - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true - CorrectedLQOppStd2.pSubOff u true ∈
        (SurgicalWeak.regOdo LCorrecProps.cellData (fun x => LCorrecProps.domOdo (Standard.oddTile x)) (fun x => LCorrecProps.domOdo (Standard.evenTile x))
          (SurgicalWeak.regsAt u).1 true).dom := by
  dsimp only
  intro y hy hx
  have ho : W1Odd (word m (k + 1)) = false := word_phase m (k + 1)
  have hr1 : (SurgicalWeak.regsAt (word m (k + 1))).1 = some (LBaseHeads.twos m) := word_register_odd m (k + 1)
  have hr2 : (SurgicalWeak.regsAt (word m (k + 1))).2 = some (word m k) := by
    rw [word_succ, WeakStepPaper.regsAt_snoc]
    simp [SurgicalWeak.regStep]
  have hq : q0Off (word m (k + 1)) (CorrectedLQOpp.oppSub true) = 0 := by
    simp [CorrectedLQOpp.oppSub, q0Off, SurgicalDict.offsetQ0, ho]
  have hp : CorrectedLQOppStd2.pSubOff (word m (k + 1)) true = vQ2 (word m (k + 1)) := by
    simp [CorrectedLQOppStd2.pSubOff, q0Off, SurgicalDict.offsetQ0, ho]
  have hdrop : (word m (k + 1)).dropLast = word m k := by
    rw [word_succ, List.dropLast_concat]
  have hgeo := LOppPureTwoTests.positive_opposite_overlap m k y hy hx
  change y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true ∈
      Standard.evenTile (word m (k + 1)).dropLast ∨
    y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true ∈
      Standard.shift (Standard.oddTile (LBaseHeads.twos m)) (vQ2 (word m (k + 1))) at hgeo
  rw [hdrop] at hgeo
  rw [hq, hp, hr1, hr2]
  change y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true - 0 ∈ Standard.evenTile (word m k) ∨
    y - CorrectedLQOppStd.oppStd (word m (k + 1) ++ [Digit.three]) true - vQ2 (word m (k + 1)) ∈
      Standard.oddTile (LBaseHeads.twos m)
  simp only [sub_zero]
  exact hgeo.elim Or.inl (fun h => Or.inr (Standard.mem_shift.mp h))

/-- The family comparison applies at every point of the positive opposite
overlap. -/
theorem positive_ext_overlap (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f (word m (k + 1) ++ [Digit.three]).length) :
    let v := word m k
    let u := word m (k + 1)
    ∃ c : ℤ, ∀ y ∈ ((f u).lEven true false).dom,
      y - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true ∈ Standard.evenTile u →
      y - (evenLInitOff u true - CorrectedEvenRows.start v true true) ∈ (f u).aEven.dom ∧
      (f u).aEven.val (y - (evenLInitOff u true - CorrectedEvenRows.start v true true)) =
        ((f u).lEven true false).val y +
          dotS (-(evenLInitAff u true - CorrectedLAdjacentP.startAff v true true)) y + c := by
  obtain ⟨c, hc⟩ := LOppPureTwoFamily.short_family_ext D hS hA hB f m k hg
  refine ⟨c, fun y hy hop => hc y hy ?_⟩
  intro he
  exact (LOppPureTwoExceptions.lastHeadExceptions_disjoint m k y he) hop

/-- The positive short L entry is compatible with its opposite standard copy
at a pure-two prefix followed by a nonempty run of threes. -/
theorem opp_std2_positive (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f (word m (k + 1) ++ [Digit.three]).length) :
    let w := word m (k + 1) ++ [Digit.three]
    TileCompatInputs.PairCompat (TileStepAssembly.tOP D f w) (CorrectedLQOppStd.lIdx w true) (CorrectedLQOppStd.oIdx w true) := by
  let v := word m k
  have hu : word m (k + 1) = v ++ [Digit.three] := word_succ m k
  have hg' : JointInduction.GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length := by
    simpa only [← hu] using hg
  have hn : ¬ Standard.IsBase (v ++ [Digit.three]) := by
    rw [← hu]
    exact word_nonbase m k
  have hpair := pair_of_overlap D hS hB f v true hg' hn
    (by simpa only [← hu] using positive_ext_overlap D hS hA hB f m k hg)
    (by simpa only [← hu] using positive_cover m k)
  simpa only [← hu] using hpair

end FLatticePaper.Tiles.LOppPureTwoPair
