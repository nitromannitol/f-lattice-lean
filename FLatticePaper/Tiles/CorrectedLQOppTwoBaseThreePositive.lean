import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreePositiveFrame

/-! # The positive opposite pair after threes

The short correction and the opposite even child have a constant difference
on their intersection. -/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreePositive

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict ConnectedAltL
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect
open CorrectedLQOppTwoBaseThreeTransport CorrectedLQOppTwoBaseThreePositiveFrame
open TileStepAssembly LCorrecProps

/-- The local positive correction and the opposite even child have one
constant difference, including the affine factor of the opposite copy. -/
theorem local_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let u := word m 0
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ, ∀ y ∈ ((f u).lEven true false).dom,
      y - A d - B d ∈ evenTile u →
      ((f u).lEven true false).val y -
        ((f u).tEven.val (y - A d - B d) + dotS (1, -d) (y - A d - B d)) = c := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := word m 0
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let h : Site := ((1, -1) : Site) + B d
  change ∃ c : ℤ, ∀ y ∈ ((f u).lEven true false).dom,
    y - A d - B d ∈ evenTile u →
    ((f u).lEven true false).val y -
      ((f u).tEven.val (y - A d - B d) + dotS (1, -d) (y - A d - B d)) = c
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hd' : d - 1 = 2 * (m : ℤ) + 3 := by dsimp only [d]; push_cast; ring
  have hu : u = v ++ [Digit.two] := by simp [u, v, word]
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hP : (f v).tOdd.dom = oddTile v := by
    rw [hb.1, SiteBase.oddTile_rep_three (m + 1) (by omega)]
  have hQ : (f r).tEven.dom = stairF (d - 1) := by rw [hd']; exact hb.2.2.1
  have hAlt : (f v).aOdd.dom = altOddT v := by
    ext z
    rw [hb.2.2.2.2.1, LDisjointBase.head_shape_threes (m + 1) (by omega), mem_shift,
      PaperAltDomains.ladderAltF_iff d (by omega)]
  obtain ⟨cL, hstem, hhead⟩ := local_values D hS hA f n m hg hm
  obtain ⟨cQ, hq, hp⟩ := even_selected_values D hS hA hlS f n m hg hm
  have hu' : v ++ [Digit.two] = u := hu.symm
  rw [hu'] at hq hp
  refine ⟨cL - cQ + (1 - d * (d + 3) / 2), ?_⟩
  intro y hy hx
  rcases local_cover D f n m hg hm y hy with hs | hbri | hh
  · change y - U d 0 ∈ (f v).tOdd.dom at hs
    rcases hz : y - U d 0 with ⟨a, b⟩
    have hzP : ((a, b) : Site) ∈ (f v).tOdd.dom := by simpa [hz] using hs
    have hzTile : ((a, b) : Site) ∈ oddTile v := by rwa [← hP]
    have hyS : y = ((a, b) : Site) + U d 0 := by rw [← hz]; abel
    have hrow := (stem_overlap m (a, b) hzTile).1 (by rw [← hyS]; exact hx)
    change b = d + 2 ∧ 3 ≤ a ∧ a ≤ d + 1 at hrow
    obtain ⟨rfl, ha, ha'⟩ := hrow
    have hxS : y - A d - B d = ((a - 2, 0) : Site) := by
      rw [hyS]
      apply Prod.ext <;> simp [U, A, B] <;> ring
    have hzQ : ((a - 2, 0) : Site) ∈ (f r).tEven.dom := by
      rw [hQ, mem_stairF (by omega)]
      dsimp
      omega
    have hL := (hstem (a, d + 2) hzP).2
    rw [← hyS] at hL
    have hT := (hq (a - 2, 0) hzQ).2
    have hv := CorrectedLQOppTwoBaseThreeValues.stem_comparison d a hd ha ha'
    rw [hxS]
    simp only [dotS, mul_zero, add_zero]
    linarith
  · have hzQ : y ∈ evenTile r := by
      rw [SiteBase.evenTile_rep_three m, ← hd', ← hQ]
      exact hbri
    have hno := bridge_disjoint m y hzQ
    exact (hno hx).elim
  · change y - h ∈ (f v).aOdd.dom at hh
    rcases hz : y - h with ⟨a, b⟩
    have hzH : ((a, b) : Site) ∈ (f v).aOdd.dom := by simpa [hz] using hh
    have hzAlt : ((a, b) : Site) ∈ altOddT v := by rwa [← hAlt]
    have hyH : y = ((a, b) : Site) + h := by rw [← hz]; abel
    have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m 0 0 0
    have hheadOff : eHeadPos u true 0 = h := by
      have h' := hoff.2.2.1
      change eHeadPos u true 0 = ((1, -1) : Site) + ((0 : ℤ) + 1) • B d at h'
      simpa [h] using h'
    have hopp : CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true = A d + B d := by
      exact hoff.2.2.2.1
    have hactual : ((a, b) : Site) + eHeadPos u true 0 -
        CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true = y - A d - B d := by
      rw [hheadOff, hopp, hyH]
      abel
    have hchart := (CorrectedLQOppTwoBaseThreeChart.first_placed_head_overlap m (a, b) hzAlt).1
      (by rw [hactual]; exact hx)
    change (a = 2 * d - 1 ∧ b = 3) ∨
      (a + b = 2 * d + 3 ∧ 4 ≤ b ∧ b ≤ d + 1) ∨ (a = d + 1 ∧ b = d + 3) at hchart
    have hL := (hhead (a, b) hzH).2
    rw [← hyH] at hL
    rcases hchart with he | hs | ht
    · obtain ⟨rfl, rfl⟩ := he
      have hxH : y - A d - B d = ((0, 0) : Site) := by
        rw [hyH]
        apply Prod.ext <;> simp [h, A, B] <;> ring
      have hy' : y = ((d + 1, d + 3) : Site) := by
        rw [hyH]
        apply Prod.ext <;> simp [h, B] <;> ring
      have hzQ : ((0, 0) : Site) ∈ (f r).tEven.dom := by
        rw [hQ, mem_stairF (by omega)]
        simp
      have hT := (hq (0, 0) hzQ).2
      have hv := CorrectedLQOppTwoBaseThreeValues.head_endpoint_comparison d hd
      rw [hy'] at hL
      change ((f u).lEven true false).val (d + 1, d + 3) =
        paperLadderAltValue d (((2 * d - 1, 3) : Site) - (1, 1)) +
          dotS (1, 1 - d) (d + 1, d + 3) + (cL + (d * (d - 1) / 2 - 1)) at hL
      change (f u).tEven.val (0, 0) = paperStairValue (d - 1) (0, 0) + cQ at hT
      have hpos : ((2 * d - 1, 3) : Site) - (1, 1) = (2 * d - 2, 2) := by
        ext <;> simp
        all_goals ring
      rw [hpos] at hL
      rw [hxH, hy', hL, hT]
      simp only [dotS, mul_zero, add_zero]
      linear_combination hv
    · obtain ⟨hab, hb, hb'⟩ := hs
      have hk : 3 ≤ b - 1 := by omega
      have hk' : b - 1 ≤ d := by omega
      have ha : a = 2 * d + 3 - b := by omega
      subst a
      have hxH : y - A d - B d = ((4 - b, b - 3) : Site) := by
        rw [hyH]
        apply Prod.ext <;> simp [h, A, B] <;> ring
      have hy' : y = ((d + 5 - b, b + d) : Site) := by
        rw [hyH]
        apply Prod.ext <;> simp [h, B]
        all_goals ring
      have heX : ((4 - b, b - 3) : Site) = (3 - (b - 1), (b - 1) - 2) := by
        apply Prod.ext <;> simp <;> ring
      have heY : ((d + 5 - b, b + d) : Site) = (d + 4 - (b - 1), (b - 1) + d + 1) := by
        apply Prod.ext <;> simp <;> ring
      have hzQ : ((4 - b, b - 3) : Site) ∈ (f r).tEven.dom := by
        rw [hQ, mem_stairF (by omega)]
        dsimp
        omega
      have hT := (hq (4 - b, b - 3) hzQ).2
      have hv := CorrectedLQOppTwoBaseThreeValues.head_segment_comparison d (b - 1) hd hk hk'
      rw [hxH, heX, hy', heY]
      rw [hy', heY] at hL
      rw [heX] at hT
      simp only [Prod.mk_sub_mk, dotS] at hL ⊢
      have he : 2 * d + 3 - b - 1 = 2 * d + 1 - (b - 1) := by ring
      rw [he] at hL
      linarith
    · obtain ⟨rfl, rfl⟩ := ht
      have hxH : y - A d - B d = V d 0 := by
        rw [hyH]
        apply Prod.ext <;> simp [h, A, B, V] <;> ring
      have hy' : y = ((3, 2 * d + 3) : Site) := by
        rw [hyH]
        apply Prod.ext <;> simp [h, B] <;> ring
      have hx0 : V d 0 - V d 0 ∈ tileShape ZTile.one := by simp; decide
      have hT := (hp (V d 0) hx0).2
      have hv := CorrectedLQOppTwoBaseThreeValues.head_corner_comparison d hd
      rw [hy'] at hL
      change ((f u).lEven true false).val (3, 2 * d + 3) =
        paperLadderAltValue d (((d + 1, d + 3) : Site) - (1, 1)) +
          dotS (1, 1 - d) (3, 2 * d + 3) + (cL + (d * (d - 1) / 2 - 1)) at hL
      change (f u).tEven.val (V d 0) =
        paperLadderValue d (V d 0 - V d 0) + dotS (1, 1 - d) (V d 0) +
          (cQ + (d * (d - 1) / 2 - 1)) at hT
      have hpos : ((d + 1, d + 3) : Site) - (1, 1) = (d, d + 2) := by
        ext <;> simp
        all_goals ring
      have hcorner : V d 0 = ((2 - d, d) : Site) := by simp [V]
      rw [hpos] at hL
      rw [sub_self, hcorner] at hT
      rw [hxH, hy', hcorner, hL, hT]
      simp only [dotS]
      linear_combination hv

/-- The affine factors and displacement of the positive pair in the odd child. -/
theorem outer_frame (m : ℕ) :
    let u := word m 0
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    CorrectedHeadHeights.outerAff u true false = 0 ∧
      CorrectedLQOpp.oppAff (u ++ [Digit.three]) true = (1, -d) ∧
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true = A d + B d := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := word m 0
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change CorrectedHeadHeights.outerAff u true false = 0 ∧
    CorrectedLQOpp.oppAff (u ++ [Digit.three]) true = (1, -d) ∧
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true = A d + B d
  have hu : u = v ++ [Digit.two] := by simp [u, v, word]
  have hphase : W1Odd (u ++ [Digit.three]) = false := by
    rw [W1Odd_snoc_three]
    exact CorrectedLQOppStd2ThreeRegisters.phase m 0
  have hvp := BaseTileProps.parents_three (m + 1)
  change parentsAt v = _ at hvp
  have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m 0 0 0
  change _ ∧ _ ∧ _ ∧ CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true = A d + B d ∧ _ at hoff
  refine ⟨?_, ?_, hoff.2.2.2.1⟩
  · simp [CorrectedHeadHeights.outerAff, p0Aff, hphase, pairAffine, offsetA]
  · simp only [CorrectedLQOpp.oppAff, p0Aff, hphase, Bool.false_eq_true, ↓reduceIte]
    rw [parentsAt_append_singleton, hu, parentsAt_append_singleton, hvp]
    apply Prod.ext
    all_goals simp [d, Parents.step, Parents.current, Parents.combine, pairAffine, offsetA] <;> ring

/-- The positive short correction and its opposite copy are compatible after a
nonempty run of threes followed by two. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length) :
    let w := (List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w) (CorrectedLQOppStd.lIdx w true) (CorrectedLQOppStd.oIdx w true) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := word m 0
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let o := CorrectedHeadColumn.evenOff u true false
  let p := CorrectedLQOpp.oppOff w true
  let a : Site := (1, -d)
  have hu : u = v ++ [Digit.two] := by simp [u, v, word]
  have hw : w = (v ++ [Digit.two]) ++ [Digit.three] := by rw [show w = u ++ [Digit.three] from rfl, hu]
  rw [← hw]
  change TileCompatInputs.PairCompat (tOP D f w) (CorrectedLQOppStd.lIdx w true)
    (CorrectedLQOppStd.oIdx w true)
  have hgood : GoodBelow D f w.length := by rw [hw]; exact hg
  have hlen : u.length < w.length := by simp [w]
  have hm : m + 2 < w.length := by simp [hw, v]
  have hphase : W1Odd w = false := by
    rw [show w = u ++ [Digit.three] from rfl, W1Odd_snoc_three]
    exact CorrectedLQOppStd2ThreeRegisters.phase m 0
  have hent := odd_entries D f m
  dsimp only at hent
  rw [← hu] at hent
  change (tOP D f w)[3]? = some (stdPiece ((f u).lEven true false) o
      (CorrectedHeadHeights.outerAff u true false)) ∧
    (tOP D f w)[5]? = some (stdPiece (f u).tEven p (CorrectedLQOpp.oppAff w true)) at hent
  have hframes := outer_frame m
  change CorrectedHeadHeights.outerAff u true false = 0 ∧
    CorrectedLQOpp.oppAff w true = a ∧ CorrectedLQOppStd.oppStd w true = A d + B d at hframes
  have hshift : p = o + (A d + B d) := by
    dsimp only [p, o, w]
    rw [CorrectedLQOppStd.oppOff_eq, hframes.2.2]
  have hdom : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hgood u hlen).1
  obtain ⟨c, hc⟩ := local_comparison D hS hA hlS f w.length m hgood hm
  change ∀ y ∈ ((f u).lEven true false).dom, y - A d - B d ∈ evenTile u →
    ((f u).lEven true false).val y - ((f u).tEven.val (y - A d - B d) + dotS a (y - A d - B d)) = c at hc
  simp only [CorrectedLQOppStd.lIdx, CorrectedLQOppStd.oIdx, hphase, Bool.false_eq_true, ↓reduceIte]
  intro P Q hP hQ
  rw [hent.1, Option.some.injEq] at hP
  rw [hent.2, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c - dotS a p, fun x hxL hxT _ _ => ?_⟩
  have hy : x - o ∈ ((f u).lEven true false).dom := (LTransport.mem_placed_std _ _ _ _).1 hxL
  have hx : x - p ∈ (f u).tEven.dom := (LTransport.mem_placed_std _ _ _ _).1 hxT
  have he : x - o - A d - B d = x - p := by rw [hshift]; abel
  have hx' : x - o - A d - B d ∈ evenTile u := by rw [he, ← hdom]; exact hx
  have hval := hc (x - o) hy hx'
  rw [he] at hval
  have hdot : dotS a (x - p) = dotS a x - dotS a p := by
    simp only [dotS, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hdot] at hval
  have hzero : dotS (0 : Site) x = 0 := by simp [dotS]
  simp only [pieceVal, stdPiece, hframes.1, hframes.2.1, hzero, add_zero]
  linarith

end FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreePositive
