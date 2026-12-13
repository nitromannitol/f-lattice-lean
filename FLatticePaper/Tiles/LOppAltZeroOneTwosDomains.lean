import FLatticePaper.Tiles.LOppAltZeroOneTwosValues

/-! # The actual base domains in the exit-one charts

The three chart predicates are exactly the two standard base tiles and the
alternate odd base tile of the nonempty pure-two predecessor.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosDomains

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction SurgicalWeak TileStepAssembly LCorrecProps LOppAltZeroOneTwosChart

private abbrev O (v : Word) := domOdo (oddTile v)
private abbrev E (v : Word) := domOdo (evenTile v)
private abbrev AO (v : Word) := domOdo (altOddT v)
private abbrev AE (v : Word) := domOdo (altEvenT v)

/-- The three normalized base domains in the common chart. -/
theorem base_domains (m : ℕ) (z : Site) :
    let v := List.replicate (m + 1) Digit.two
    let d : ℤ := 2 * (m + 1 : ℕ) + 3
    (z ∈ oddTile v ↔ oddChart d z) ∧
      (z ∈ evenTile v ↔ evenChart d z) ∧
      (z ∈ altOddT v ↔ headChart d z) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.two
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  have hd : 3 ≤ d := by dsimp [d]; omega
  constructor
  · rw [SiteBase.oddTile_rep_two, EvenPlusBase.mem_nstairN_iff]
    rfl
  constructor
  · rw [SiteBase.evenTile_rep_two (m + 1) (by omega), HeadQPieces.hq_mem_nladderN]
    have he : d - 1 = 2 * ((m + 1 : ℕ) : ℤ) + 2 := by dsimp [d]; ring
    change (z + ((0, 1) : Site) ∈ nladderF (2 * ((m + 1 : ℕ) : ℤ) + 2)) ↔
      z + ((0, 1) : Site) ∈ nladderF (d - 1)
    rw [he]
  · change z ∈ altOddT (LBaseHeads.twos (m + 1)) ↔ _
    rw [LBaseHeads.head_shape, mem_shift, PaperAltDomains.nearStairAltF_iff d hd]
    have he : z - ((0, -1) : Site) = z + (0, 1) := by ext <;> simp
    rw [he]
    rfl

set_option maxHeartbeats 400000 in
/-- The opposite even tile is covered by the six actual base-register
copies in the chart. -/
theorem opposite_in_chart (D : JointData) (f : Word → JSlice) (m : ℕ) (z : Site)
    (hz : let u := List.replicate (m + 1) Digit.two ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    oppositeChart (2 * (m + 1 : ℕ) + 3) z := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  have hf := LOppAltZeroOneTwosFrame.positions D f m
  change W1Odd u = true ∧ vP1 u = ((d + 1, d - 1) : Site) ∧
    vP2 u = ((-1, d) : Site) ∧ vQ1 u = ((d, d - 2) : Site) ∧
    vQ2 u = ((-2, 2 * d - 2) : Site) ∧ _ at hf
  obtain ⟨hphase, hA, hB, hU, hV, _, _, _, _, _, hC, _, _⟩ := hf
  change C = ((-1, d) : Site) at hC
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u])
      cases he
    · have he := h Digit.one (by simp [u])
      cases he
  change z - C ∈ evenTile u at hz
  rw [evenTile_eq_of_not_base hnb] at hz
  change z - C ∈ evenChildB (W1Odd u) (stateAt u).tOdd (stateAt u).tEven
    (parentsAt u).odd (parentsAt u).even at hz
  rw [hphase, show (stateAt u).tOdd = oddTile v from Standard.tOdd_snoc_one v,
    show (stateAt u).tEven = evenTile v from Standard.tEven_snoc_one v] at hz
  simp only [evenChildB, Finset.mem_union, mem_shift] at hz
  change (((((z - C - vP1 u ∈ evenTile v ∨ z - C - (vP2 u + vP2 u) ∈ evenTile v) ∨
    z - C ∈ oddTile v) ∨ z - C - vP2 u ∈ oddTile v) ∨
    z - C - (vQ1 u + vQ2 u) ∈ oddTile v) ∨
    z - C - (vQ1 u + vQ2 u + vP2 u) ∈ oddTile v) at hz
  have e0 : z - C = z - ((-1, d) : Site) := by rw [hC]
  have e1 : z - C - vP2 u = z - ((-2, 2 * d) : Site) := by
    rw [hC, hB]; apply Prod.ext <;> simp <;> ring
  have e2 : z - C - (vQ1 u + vQ2 u) = z - ((d - 3, 4 * d - 4) : Site) := by
    rw [hC, hU, hV]; apply Prod.ext <;> simp <;> ring
  have e3 : z - C - (vQ1 u + vQ2 u + vP2 u) = z - ((d - 4, 5 * d - 4) : Site) := by
    rw [hC, hU, hV, hB]; apply Prod.ext <;> simp <;> ring
  have e4 : z - C - vP1 u = z - ((d, 2 * d - 1) : Site) := by
    rw [hC, hA]; apply Prod.ext <;> first | (simp; ring) | simp
  have e5 : z - C - (vP2 u + vP2 u) = z - ((-3, 3 * d) : Site) := by
    rw [hC, hB]; apply Prod.ext <;> simp <;> ring
  rcases hz with (((((hq | hq) | hp) | hp) | hp) | hp)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((base_domains m _).2.1.mp (e4 ▸ hq))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((base_domains m _).2.1.mp (e5 ▸ hq))))))
  · exact Or.inl ((base_domains m _).1.mp (e0 ▸ hp))
  · exact Or.inr (Or.inl ((base_domains m _).1.mp (e1 ▸ hp)))
  · exact Or.inr (Or.inr (Or.inl ((base_domains m _).1.mp (e2 ▸ hp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((base_domains m _).1.mp (e3 ▸ hp)))) )

set_option maxHeartbeats 400000 in
/-- Every point of the actual elongated positive correction belongs to one
of the four displayed base-register chart pieces. -/
theorem correction_in_chart (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length)
    (z : Site) (hz : z ∈ (CorrectedHeadHeights.outer f
      (List.replicate (m + 1) Digit.two ++ [Digit.one]) true true).placed) :
    correctionChart (2 * (m + 1 : ℕ) + 3) z := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let G := CorrectedHeadColumn.evenOff u true true
  have hu : u.length < w.length := by simp [w]
  have hg' : GoodBelow D f w.length := by simpa [w, u, v] using hg
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hdom : ((f u).lEven true true).dom = evenLCells u true true := by
    have h := CorrectedDomainsFamily.evenL_dom D hS hB f w hg' u hu hdef true true
    rwa [JointRot.below_of_lt f w u hu] at h
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hdouble : (!u.isEmpty && u.all (fun t => decide (t = Digit.two))) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have h1 := h.2 Digit.one (by simp [u])
    cases h1
  have hframe := LOppAltZeroOneTwosFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ G = ((d + 1, d - 1) : Site) ∧
    ConnectedAltL.eStemPos u true 0 + G = ((d + 1, d - 1) : Site) ∧
    TileHalfTurnL.eBridgePos u true + G = ((2 * d + 2, 2 * d - 2) : Site) ∧
    (CorrectedHeadHeights.head D f u true true 0).off = ((2 * d, 3 * d - 3) : Site) ∧
    (CorrectedHeadHeights.head D f u true true 1).off = ((2 * d - 1, 4 * d - 3) : Site) ∧ _ at hframe
  obtain ⟨_, _, _, _, _, hG, hS0, hB0, hH0, hH1, _⟩ := hframe
  have hsO : (JointRot.eStem cellData O E u true 0).odo.dom = oddTile v := by
    change (regOdo cellData O E (regsAt (stripTrailing Digit.three u)).1 true).dom = _
    rw [hstrip, hreg]
    rfl
  have hhO (i : ℕ) : (JointRot.eHead cellData O E AO AE u true i).odo.dom = altOddT v := by
    change (regOdo cellData AO AE (regsAt (stripTrailing Digit.three u)).1 true).dom = _
    rw [hstrip, hreg]
    rfl
  have hzlocal : z - G ∈ evenLCells u true true := by
    have h := JointRot.mem_placed.mp hz
    change z - G ∈ ((f u).lEven true true).dom at h
    rwa [hdom] at h
  rw [evenLCells, JointRot.evenLPieces_split, JointGlue.mem_pieceUnion] at hzlocal
  obtain ⟨p, hp, hzp⟩ := hzlocal
  rcases List.mem_append.mp hp with hfoot | hhead
  · rcases List.mem_append.mp hfoot with hstem | hmid
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hstem
      have hj0 : j = 0 := by
        have h := List.mem_range.mp hj
        rw [hcount] at h
        omega
      subst j
      rw [JointRot.mem_placed, hsO] at hzp
      have he : (JointRot.eStem cellData O E u true 0).off + G = (d + 1, d - 1) := by
        exact hS0
      have hbase : z - ((d + 1, d - 1) : Site) ∈ oddTile v := by
        rw [← he]
        have eq : z - ((JointRot.eStem cellData O E u true 0).off + G) =
            z - G - (JointRot.eStem cellData O E u true 0).off := by abel
        rwa [eq]
      exact Or.inl ((base_domains m _).1.mp hbase)
    · unfold JointRot.eMid at hmid
      simp only [hstrip, hcount, hdouble, Bool.false_and, Bool.false_eq_true, if_false,
        List.append_nil, List.mem_singleton] at hmid
      subst p
      rw [JointRot.mem_placed] at hzp
      have hbridge : evenLInitOff u true + altOff u (JointRot.eK u true).2.1 =
          TileHalfTurnL.eBridgePos u true := by
        simp [TileHalfTurnL.eBridgePos, JointRot.eK, hstrip, hcount]
      simp only [stdPiece, Nat.cast_zero, zero_smul, zero_add] at hzp
      rw [hbridge, hreg] at hzp
      have hbase : z - ((2 * d + 2, 2 * d - 2) : Site) ∈ evenTile v := by
        rw [← hB0]
        have eq : z - (TileHalfTurnL.eBridgePos u true + G) =
            z - G - TileHalfTurnL.eBridgePos u true := by abel
        rwa [eq]
      exact Or.inr (Or.inl ((base_domains m _).2.1.mp hbase))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hhead
    have hi' : i < 2 := by
      have h := List.mem_range.mp hi
      simpa [hcount] using h
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [JointRot.mem_placed, hhO] at hzp
      have he : (JointRot.eHead cellData O E AO AE u true 0).off + G =
          ((2 * d, 3 * d - 3) : Site) := by
        change (CorrectedHeadHeights.head D f u true true 0).off = _
        exact hH0
      have hbase : z - ((2 * d, 3 * d - 3) : Site) ∈ altOddT v := by
        rw [← he]
        have eq : z - ((JointRot.eHead cellData O E AO AE u true 0).off + G) =
            z - G - (JointRot.eHead cellData O E AO AE u true 0).off := by abel
        rwa [eq]
      exact Or.inr (Or.inr (Or.inl ((base_domains m _).2.2.mp hbase)))
    · rw [JointRot.mem_placed, hhO] at hzp
      have he : (JointRot.eHead cellData O E AO AE u true 1).off + G =
          ((2 * d - 1, 4 * d - 3) : Site) := by
        change (CorrectedHeadHeights.head D f u true true 1).off = _
        exact hH1
      have hbase : z - ((2 * d - 1, 4 * d - 3) : Site) ∈ altOddT v := by
        rw [← he]
        have eq : z - ((JointRot.eHead cellData O E AO AE u true 1).off + G) =
            z - G - (JointRot.eHead cellData O E AO AE u true 1).off := by abel
        rwa [eq]
      exact Or.inr (Or.inr (Or.inr ((base_domains m _).2.2.mp hbase)))

end FLatticePaper.Tiles.LOppAltZeroOneTwosDomains
