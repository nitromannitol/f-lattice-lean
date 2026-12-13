import FLatticePaper.Tiles.LOppAltZeroOneTwosContact

/-! # The positive opposite pair after twos and one

Two physical contacts tie the selected register readings to the added-head
comparison, giving one constant on the complete overlap.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosPositive

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs LCorrecProps CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroOneTwosContact

set_option maxHeartbeats 400000 in
/-- The two actual contact readings have the same difference as the
added-head odd-copy segment. -/
theorem actual_contact_cycle (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 3
    let zH : Site := (2 * d - 1, 4 * d - 3)
    let zQ : Site := (d - 1, 4 * d - 4)
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    (pieceVal H zH - pieceVal Q zH) + (pieceVal Q zQ - pieceVal R zQ) =
      5 * ((m : ℤ) + 1) ^ 2 + 13 * ((m : ℤ) + 1) + 9 := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let j : ℤ := (m : ℤ) + 1
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let zH : Site := (2 * d - 1, 4 * d - 3)
  let zQ : Site := (d - 1, 4 * d - 4)
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hv : v.length < w.length := by simp [v, u, w]
  have hbase : IsBase v := Or.inr (Or.inr fun t ht => List.eq_of_mem_replicate ht)
  have hPB := SwapBaseTiles.base_tiles_paper D hS f w.length hg v hv hbase
  have hAB : PaperAltBaseCond v (f v).aOdd (f v).aEven :=
    ConnectedL.base_alt_cond D hA f v (hg v hv).1 hbase
  have hStd := EvenPlusBase.pbc_two_stem (m + 1) _ _ hPB
  have hAlt := EvenPlusBase.pal_two_head (m + 1) _ _ hAB
  have hEven := (hPB.2.2 (m + 1) (by omega) rfl).2.2.2
  obtain ⟨_, hh, hqh, _, hqq, hrq, _⟩ := calibration_placements D hS hB f m hg
  have hframe := LOppAltZeroOneTwosFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    H.off = ((2 * d - 1, 4 * d - 3) : Site) ∧ _ ∧
    P.off + q0Off u .q1Plus = ((d, 2 * d - 1) : Site) ∧
    P.off + q0Off u .p1DMinus = ((d - 3, 4 * d - 4) : Site) at hframe
  obtain ⟨_, _, _, _, _, _, _, _, _, hHoff, _, hQoff, hRoff⟩ := hframe
  have hQoff' : Q.off = ((d, 2 * d - 1) : Site) := by
    change q0Off u .q1Plus + P.off = _
    rw [add_comm, hQoff]
  have hRoff' : R.off = ((d - 3, 4 * d - 4) : Site) := by
    change q0Off u .p1DMinus + P.off = _
    rw [add_comm, hRoff]
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hHeadOdo : H.odo = (f v).aOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  have hHdom : zH - H.off ∈ (f v).aOdd.dom := by
    have h := JointRot.mem_placed.mp hh
    rwa [hHeadOdo] at h
  have hQHdom : zH - Q.off ∈ (f v).tEven.dom := JointRot.mem_placed.mp hqh
  have hQQdom : zQ - Q.off ∈ (f v).tEven.dom := JointRot.mem_placed.mp hqq
  have hRdom : zQ - R.off ∈ (f v).tOdd.dom := JointRot.mem_placed.mp hrq
  have hHcoord : zH - H.off + (0, 1) = ((0, 1) : Site) := by
    rw [hHoff]; apply Prod.ext <;> simp [zH]
  have hQHcoord : zH - Q.off + (0, 1) = ((d - 1, 2 * d - 1) : Site) := by
    rw [hQoff']; apply Prod.ext <;> simp [zH] <;> ring
  have hQQcoord : zQ - Q.off + (0, 1) = ((-1, 2 * d - 2) : Site) := by
    rw [hQoff']
    apply Prod.ext
    · change d - 1 - d + 0 = -1
      omega
    · change 4 * d - 4 - (2 * d - 1) + 1 = 2 * d - 2
      omega
  have hRcoord : zQ - R.off + (0, 1) = ((2, 1) : Site) := by
    rw [hRoff']; apply Prod.ext <;> simp [zQ]
  have hHv := hAlt.2 _ hHdom
  have hQHv := hEven _ hQHdom
  have hQQv := hEven _ hQQdom
  have hRv := hStd.2 _ hRdom
  rw [hHcoord] at hHv
  rw [hQHcoord] at hQHv
  rw [hQQcoord] at hQQv
  rw [hRcoord] at hRv
  have hdepth : 2 * ((m + 1 : ℕ) : ℤ) + 2 = d - 1 := by dsimp [d]; ring
  rw [hdepth] at hQHv hQQv
  have haff := LOppAltZeroOneTwosFrame.odd_overlap_affines D f m
  change H.aff = ((2 * (j + 1), -2 * (j + 2)) : Site) ∧
    R.aff = ((3 * j + 2, -(3 * j + 5)) : Site) at haff
  have hQaff : Q.aff = ((j + 1, -(j + 2)) : Site) := row_overlap_affine D f m
  have hscalar := LOppAltZeroOneTwosOddValues.contact_cycle j (by dsimp [j]; omega)
  change (H.odo.val (zH - H.off) + dotS H.aff zH -
    ((f v).tEven.val (zH - Q.off) + dotS Q.aff zH)) +
    ((f v).tEven.val (zQ - Q.off) + dotS Q.aff zQ -
    ((f v).tOdd.val (zQ - R.off) + dotS R.aff zQ)) = _
  rw [hHeadOdo, hHv, hQHv, hQQv, hRv, haff.1, hQaff, haff.2]
  simp only [dotS]
  dsimp [zH, zQ, d, j] at hscalar ⊢
  nlinarith [hscalar]

set_option maxHeartbeats 400000 in
/-- The entire physical overlap has one reading difference. -/
theorem positive_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∃ c : ℤ, ∀ z ∈ L.placed, z ∈ P.placed → pieceVal L z - pieceVal P z = c := by
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let zH : Site := (2 * d - 1, 4 * d - 3)
  let zQ : Site := (d - 1, 4 * d - 4)
  obtain ⟨c, hc⟩ := LOppAltZeroOneTwosRow.selected_even_comparison D hS hA hB f m hg
  obtain ⟨b, k, hb, hk, hseg⟩ :=
    LOppAltZeroOneTwosOddValues.actual_odd_readings D hS hA hB f m hg
  obtain ⟨kQ, hQread⟩ := row_copy_reading D f m hg
  obtain ⟨_, hh, hqh, hph, hqq, hrq, _⟩ := calibration_placements D hS hB f m hg
  have hcycle := actual_contact_cycle D hS hA hB f m hg
  have hrowH := hc zH hqh hph (Or.inr (Or.inr hh))
  have hHQ := (hQread zH hqh).2
  have hQQ := (hQread zQ hqq).2
  have hRQ := hk zQ hrq
  have hHH := hb zH hh
  have htie : c = 5 * ((m : ℤ) + 1) ^ 2 + 13 * ((m : ℤ) + 1) + 9 + b - k := by
    linarith [hrowH, hHQ, hQQ, hRQ, hHH, hcycle]
  refine ⟨c, ?_⟩
  intro z hzL hzP
  rcases LOppAltZeroOneTwosCover.actual_overlap_cover D hS hB f m hg z hzL hzP with
    ⟨hzQ, hzShort⟩ | ⟨hzR, hzH⟩
  · exact hc z hzQ hzP hzShort
  · linarith [hb z hzH, hk z hzR, hseg z hzH hzR, htie]

set_option maxHeartbeats 400000 in
/-- The positive correction and opposite even entry are compatible after
a nonempty pure-two predecessor and an exit by one. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    PairCompat (aEP D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three])) 0 2 := by
  have hentries := LOppAltZeroOneTwosFrame.positive_entries D f m
  obtain ⟨c, hc⟩ := positive_comparison D hS hA hB f m hg
  intro P Q hP hQ
  rw [hentries.1, Option.some.injEq] at hP
  rw [hentries.2, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c, ?_⟩
  intro z hzL hzP _ _
  exact hc z hzL hzP

end FLatticePaper.Tiles.LOppAltZeroOneTwosPositive
