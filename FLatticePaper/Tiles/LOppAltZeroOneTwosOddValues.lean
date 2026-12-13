import FLatticePaper.Tiles.LOppAltZeroOneTwosRow
import FLatticePaper.Tiles.CorrectedBaseHeads
import FLatticePaper.Tiles.SwapBaseTiles

/-! # Base values on the added-head odd-copy segment

The paper near-stair and alternate near-stair values have a constant
difference on the selected physical segment after the affine correction.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosOddValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights LOppAltZeroOneTwosChart

/-- The two paper base values have the stated affine-corrected difference
on the added-head odd-register segment. -/
theorem segment_difference (j t : ℤ) (hj : 1 ≤ j) (ht : 0 ≤ t) (ht' : t ≤ 2 * j) :
    let d := 2 * j + 3
    paperNearStairAltValue d (-1, d + t + 1) -
        paperNearStairValue d (d + 1, d + t + 2) +
        (-j) * (4 * j + 4) + (j + 1) * (10 * j + 12 + t) =
      5 * j ^ 2 + 13 * j + 9 := by
  dsimp only
  let d : ℤ := 2 * j + 3
  have hAlt : ¬ ((-1 ≤ (-1 : ℤ) ∧ (-1 : ℤ) ≤ 0 ∧ d + t + 1 = 2 * d) ∨
      (d ≤ (-1 : ℤ) ∧ (-1 : ℤ) ≤ d + 1 ∧ d + t + 1 = d - 2) ∨
      (d + t + 1 - (-1) = d - 1 ∧ 0 < (-1 : ℤ) ∧ (-1 : ℤ) < d)) := by
    dsimp [d]
    omega
  have hStd : ¬ ((d + 1 = 0 ∧ d + t + 2 = d + 1) ∨
      (d + 1 = d + 1 ∧ d + t + 2 = d - 1)) := by
    dsimp [d]
    omega
  have hmin1 : d - (d + t + 1) - 1 ≤ 0 := by omega
  have hmin2 : 0 ≤ 2 * d - 1 - (d + t + 1) := by dsimp [d]; omega
  have hmax : 0 ≤ d + t + 1 - (-1) - d + 1 := by omega
  have hmin3 : d - (d + t + 2) ≤ 0 := by omega
  have hsquare : (d + t + 2) ^ 2 / 4 =
      (t + 1) ^ 2 / 4 + (j + 2) * (t + 1) + (j + 2) ^ 2 := by
    have he : (d + t + 2) ^ 2 =
        (t + 1) ^ 2 + 4 * ((j + 2) * (t + 1) + (j + 2) ^ 2) := by dsimp [d]; ring
    rw [he, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [EvenPlusPairs.nsav_eq, EvenPlusPairs.nsv_eq]
  rw [if_neg hAlt, if_neg hStd, min_eq_left hmin1, min_eq_right hmin2,
    max_eq_left hmax, min_eq_left hmin3]
  have he1 : d + t + 1 - (-1) = d + t + 2 := by ring
  have he2 : d + t + 2 - (d + 1) = t + 1 := by ring
  rw [he1, he2, hsquare]
  dsimp [d]
  ring

/-- The two calibration points tie the selected even-copy comparison to
the added-head odd-copy comparison. -/
theorem contact_cycle (j : ℤ) (hj : 1 ≤ j) :
    let d := 2 * j + 3
    (paperNearStairAltValue d (0, 1) - paperNearLadderValue (d - 1) (d - 1, 2 * d - 1) +
        (j + 1) * (2 * d - 1) - (j + 2) * (4 * d - 3)) +
      (paperNearLadderValue (d - 1) (-1, 2 * d - 2) - paperNearStairValue d (2, 1) -
        (2 * j + 1) * (d - 1) + (2 * j + 3) * (4 * d - 4)) =
      5 * j ^ 2 + 13 * j + 9 := by
  dsimp only
  let d : ℤ := 2 * j + 3
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hA : paperNearStairAltValue d (0, 1) = 0 := by
    rw [EvenPlusPairs.nsav_eq]
    split_ifs with h
    · exfalso; omega
    · rw [min_eq_right (by omega : (0 : ℤ) ≤ d - 1 - 1),
        min_eq_right (by omega : (0 : ℤ) ≤ 2 * d - 1 - 1),
        max_eq_right (by omega : 1 - 0 - d + 1 ≤ 0)]
      norm_num
  have hO : paperNearStairValue d (2, 1) = 0 := by
    rw [EvenPlusPairs.nsv_eq]
    split_ifs with h
    · exfalso; omega
    · rw [min_eq_right (by omega : (0 : ℤ) ≤ d - 1)]
      norm_num
  have hQ1 : paperNearLadderValue (d - 1) (d - 1, 2 * d - 1) = -(d ^ 2 / 4) - d := by
    rw [HeadQRegion.nlv_eq]
    split_ifs with h
    · exfalso; omega
    · rw [min_eq_right (by omega : d - 1 - (2 * d - 1) ≤ 0),
        min_eq_right (by omega : 2 * (d - 1) - (2 * d - 1) ≤ 0),
        max_eq_left (by omega : (0 : ℤ) ≤ 2 * d - 1 - (d - 1) - (d - 1))]
      have he : 2 * d - 1 - (d - 1) = d := by ring
      rw [he]
      ring
  have hQ2 : paperNearLadderValue (d - 1) (-1, 2 * d - 2) = -((2 * d - 1) ^ 2 / 4) + 1 := by
    rw [HeadQRegion.nlv_eq]
    split_ifs with h
    · exfalso; omega
    · rw [min_eq_right (by omega : d - 1 - (2 * d - 2) ≤ 0),
        min_eq_left (by omega : (0 : ℤ) ≤ 2 * (d - 1) - (2 * d - 2)),
        max_eq_left (by omega : (0 : ℤ) ≤ 2 * d - 2 - (-1) - (d - 1))]
      have he : 2 * d - 2 - (-1) = 2 * d - 1 := by ring
      rw [he]
      ring
  have hsq : (2 * d - 1) ^ 2 / 4 = d ^ 2 / 4 + (j + 1) * d + (j + 1) ^ 2 := by
    have he : (2 * d - 1) ^ 2 = d ^ 2 + 4 * ((j + 1) * d + (j + 1) ^ 2) := by
      dsimp [d]
      ring
    rw [he, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [hA, hO, hQ1, hQ2, hsq]
  dsimp [d]
  ring

set_option maxHeartbeats 400000 in
/-- The actual added head and odd copy retain their individual readings;
their base-value difference is fixed on the whole overlap. -/
theorem actual_odd_readings (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    ∃ b k : ℤ,
      (∀ z ∈ H.placed, pieceVal L z = pieceVal H z + b) ∧
      (∀ z ∈ R.placed, pieceVal P z = pieceVal R z + k) ∧
      (∀ z ∈ H.placed, z ∈ R.placed →
        pieceVal H z - pieceVal R z = 5 * ((m : ℤ) + 1) ^ 2 + 13 * ((m : ℤ) + 1) + 9) := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let j : ℤ := (m : ℤ) + 1
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let L := outer f u true true
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  let T := stdPiece (f v).tOdd (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hv : v.length < w.length := by simp [v, u, w]
  have hu : u.length < w.length := by simp [u, w]
  have hbase : IsBase v := Or.inr (Or.inr fun t ht => List.eq_of_mem_replicate ht)
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u]); cases he
    · have he := h Digit.one (by simp [u]); cases he
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by rw [hstrip]; exact hnb
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by simp [hcount]
  obtain ⟨b, hb⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hbelow : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  have hentry : (tEP D f u)[2]? = some T := by
    simp [T, tEP, tileEvenPieces, hreg, regOdo, hbelow, u]
  have hR : RespectsPieces (f u).tEven (tEP D f u) := ((hg u hu).1.2.2.1.2.1 hnb).2.1
  obtain ⟨k, hk⟩ := LTransport.transport_val (f u).tEven (tEP D f u) hR T
    (List.mem_of_getElem? hentry) rfl P.off P.aff
  have hmove : { T with off := T.off + P.off, aff := T.aff + P.aff } = R := rfl
  have hreadP : ∀ z ∈ R.placed, pieceVal P z = pieceVal R z + k := by
    intro z hz
    have hz' : z - P.off ∈ T.placed := by
      apply JointRot.mem_placed.mpr
      have h := JointRot.mem_placed.mp hz
      change z - (q0Off u .p1DMinus + P.off) ∈ (f v).tOdd.dom at h
      have he : z - P.off - T.off = z - (q0Off u .p1DMinus + P.off) := by
        dsimp [T, stdPiece]
        abel
      rwa [he]
    have h := hk z hz'
    rw [hmove] at h
    change pieceVal R z + k = pieceVal P z at h
    exact h.symm
  have hJ := (hg v hv).1
  have hPB := SwapBaseTiles.base_tiles_paper D hS f w.length hg v hv hbase
  have hAB : PaperAltBaseCond v (f v).aOdd (f v).aEven := ConnectedL.base_alt_cond D hA f v hJ hbase
  have hStd := EvenPlusBase.pbc_two_stem (m + 1) _ _ hPB
  have hAlt := EvenPlusBase.pal_two_head (m + 1) _ _ hAB
  have hAltDom : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hframe := LOppAltZeroOneTwosFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    H.off = ((2 * d - 1, 4 * d - 3) : Site) ∧ _ ∧ _ ∧
    P.off + q0Off u .p1DMinus = ((d - 3, 4 * d - 4) : Site) at hframe
  obtain ⟨_, _, _, _, _, _, _, _, _, hHoff, _, _, hRoff⟩ := hframe
  have hRoff' : R.off = ((d - 3, 4 * d - 4) : Site) := by
    change q0Off u .p1DMinus + P.off = _
    rw [add_comm, hRoff]
  have haff := LOppAltZeroOneTwosFrame.odd_overlap_affines D f m
  change H.aff = ((2 * (j + 1), -2 * (j + 2)) : Site) ∧
    R.aff = ((3 * j + 2, -(3 * j + 5)) : Site) at haff
  have hHeadOdo : H.odo = (f v).aOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd hbelow
  refine ⟨b, k, hb, hreadP, ?_⟩
  intro z hzH hzR
  have hHdom : z - H.off ∈ (f v).aOdd.dom := by
    have h := JointRot.mem_placed.mp hzH
    rwa [hHeadOdo] at h
  have hRdom : z - R.off ∈ (f v).tOdd.dom := JointRot.mem_placed.mp hzR
  have hHchart : headChart d (z - (2 * d - 1, 4 * d - 3)) := by
    apply (LOppAltZeroOneTwosDomains.base_domains m _).2.2.mp
    rw [← hAltDom, ← hHoff]
    exact hHdom
  have hRchart : oddChart d (z - (d - 3, 4 * d - 4)) := by
    apply (LOppAltZeroOneTwosDomains.base_domains m _).1.mp
    have hdom := (WeakStepAssembly.slice_domains D f v hJ).1
    rw [hS] at hdom
    change (f v).tOdd.dom = oddTile v at hdom
    rw [← hdom, ← hRoff']
    exact hRdom
  have hseg := added_odd_segment d hd z hHchart hRchart
  let t : ℤ := z.2 - (5 * d - 3)
  have ht : 0 ≤ t := by dsimp [t]; omega
  have ht' : t ≤ 2 * j := by dsimp [t, d, j] at *; omega
  have hz : z = ((4 * j + 4, 10 * j + 12 + t) : Site) := by
    apply Prod.ext <;> simp [t, d, j, hseg.1] <;> ring
  have hHcoord : z - H.off + (0, 1) = ((-1, d + t + 1) : Site) := by
    rw [hz, hHoff]
    apply Prod.ext <;> simp [d, j] <;> ring
  have hRcoord : z - R.off + (0, 1) = ((d + 1, d + t + 2) : Site) := by
    rw [hz, hRoff']
    apply Prod.ext <;> simp [d, j] <;> ring
  have hHv := hAlt.2 _ hHdom
  have hRv := hStd.2 _ hRdom
  rw [hHcoord] at hHv
  rw [hRcoord] at hRv
  have hscalar := segment_difference j t hj ht ht'
  have hraw : pieceVal H z - pieceVal R z = 5 * j ^ 2 + 13 * j + 9 := by
    change H.odo.val (z - H.off) + dotS H.aff z -
      ((f v).tOdd.val (z - R.off) + dotS R.aff z) = _
    rw [hHeadOdo, hHv, hRv, haff.1, haff.2, hz]
    simp only [dotS]
    dsimp [d, j] at hscalar ⊢
    nlinarith [hscalar]
  exact hraw

/-- On the actual added-head overlap with the selected odd-register copy,
the elongated correction and opposite even entry have one difference. -/
theorem actual_odd_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    ∃ c : ℤ, ∀ z ∈ H.placed, z ∈ R.placed → pieceVal L z - pieceVal P z = c := by
  obtain ⟨b, k, hb, hk, hc⟩ := actual_odd_readings D hS hA hB f m hg
  refine ⟨5 * ((m : ℤ) + 1) ^ 2 + 13 * ((m : ℤ) + 1) + 9 + b - k, ?_⟩
  intro z hzH hzR
  linarith [hb z hzH, hk z hzR, hc z hzH hzR]

end FLatticePaper.Tiles.LOppAltZeroOneTwosOddValues
