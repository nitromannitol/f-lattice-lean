import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeValues
import FLatticePaper.Tiles.CorrectedLQOppTwo
import FLatticePaper.Tiles.AltStdLeft

/-! # The positive opposite comparison after a run of threes

The corrected odd copy is read on the kept vertical string. The first tile
of that string contains both points used to normalize the copy at `V`. -/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeTransport

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open SiteStrings CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect
open TileStepAssembly

/-- On the first tile of the kept left string, the short corrected odd
odometer and the standard odd odometer have one common difference. -/
theorem corrected_first_tile (D : JointData) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 1 < n) :
    let v := List.replicate (m + 1) Digit.three
    ∃ c : ℤ, ∀ x ∈ tileShape ZTile.one,
      x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val x = (f v).tOdd.val x + c := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  have hv : v.length < n := by simpa [v] using hm
  have hdef : OddLDefined v := by
    apply JointRot.oddLDefined_of_mem
    exact ⟨Digit.three, by simp [v], by decide⟩
  have hphase : W1Odd v = false := by simp [v, W1Odd, BaseTileProps.phase_three]
  have hL := ((hg v hv).1.2.2.2).1 true false hdef
  rw [hlS] at hL
  obtain ⟨_, c, hc⟩ := hL.2
  refine ⟨c, fun x hx => ?_⟩
  have hx' := AltStdLeft.left_first v x hx
  have hs : Side.vMinus ∈ paperLSides true (W1Odd v) true false := by
    simp [paperLSides, hphase]
  exact hc .vMinus hs x hx'

/-- The two first-tile values of the corrected odd odometer share the same
normalization relative to the paper ladder. -/
theorem corrected_contact_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 1 < n) :
    let v := List.replicate (m + 1) Digit.three
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ, ∀ x ∈ tileShape ZTile.one,
      x ∈ ((f v).lOdd true false).dom ∧
        ((f v).lOdd true false).val x = paperLadderValue d x + c := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg hm
  change (f v).tOdd.dom = ladderF d ∧
      (∀ x ∈ (f v).tOdd.dom, (f v).tOdd.val x = paperLadderValue d x) ∧ _ at hb
  obtain ⟨c, hc⟩ := corrected_first_tile D hlS f n m hg hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hL, hT, hv⟩ := hc x hx
  exact ⟨hL, by rw [hv, hb.2.1 x hT]⟩

/-- The contact points `0` and `1` of the corrected odd copy use the same
kept-side constant. -/
theorem corrected_contact_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 1 < n) :
    let v := List.replicate (m + 1) Digit.three
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ,
      ((0, 0) : Site) ∈ ((f v).lOdd true false).dom ∧
      ((1, 0) : Site) ∈ ((f v).lOdd true false).dom ∧
      ((f v).lOdd true false).val (0, 0) = paperLadderValue d (0, 0) + c ∧
      ((f v).lOdd true false).val (1, 0) = paperLadderValue d (1, 0) + c := by
  dsimp only
  obtain ⟨c, hc⟩ := corrected_contact_values D hS hA hlS f n m hg hm
  have h0 := hc ((0 : ℤ), (0 : ℤ)) (by decide)
  have h1 := hc ((1 : ℤ), (0 : ℤ)) (by decide)
  exact ⟨c, h0.1, h1.1, h0.2, h1.2⟩

/-- The two selected entries of the even standard decomposition at the
zero-run word: the `V` entry is the short corrected odd odometer. -/
theorem even_entries (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    (tEP D f u)[2]? = some (stdPiece ((f v).lOdd true false) (V d 0) (1, 1 - d)) ∧
      (tEP D f u)[4]? = some (stdPiece (f r).tEven 0 0) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change (tEP D f u)[2]? = some (stdPiece ((f v).lOdd true false) (V d 0) (1, 1 - d)) ∧
    (tEP D f u)[4]? = some (stdPiece (f r).tEven 0 0)
  have hword : word m 0 = u := by simp [word, u, v]
  have hphase : W1Odd u = false := by
    rw [← hword]
    exact CorrectedLQOppStd2ThreeRegisters.phase m 0
  have hrv : (regsAt v).2 = some r := by
    dsimp only [v, r]
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]
    rfl
  have hr : regsAt u = (some v, some r) := by
    dsimp only [u]
    rw [WeakStepPaper.regsAt_snoc]
    simp [regStep, hrv]
  have hvlen : v.length < u.length := by simp [u]
  have hrlen : r.length < u.length := by simp [u, v, r]
  have hvbelow : below f u v = f v := JointRot.below_of_lt f u v hvlen
  have hrbelow : below f u r = f r := JointRot.below_of_lt f u r hrlen
  have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m 0 0 0
  dsimp only at hoff
  rw [hword] at hoff
  have hpOff : q0Off u .p1DMinus = V d 0 := by
    have h := hoff.2.2.2.2.2
    simpa only [d, CorrectedLQOppStd2.pSubOff, if_true] using h
  have hqOff : q0Off u .q1Plus = 0 := by
    have h := hoff.2.2.2.2.1
    simpa [CorrectedLQOpp.oppSub] using h
  have hqAff : q0Aff u .q1Plus = 0 := by
    simp [q0Aff, hphase, pairAffine, offsetA]
  have hvp := BaseTileProps.parents_three (m + 1)
  change parentsAt v = _ at hvp
  have hpAff : q0Aff u .p1DMinus = ((1, 1 - d) : Site) := by
    simp only [q0Aff, hphase, Bool.false_eq_true, ↓reduceIte]
    rw [show u = v ++ [Digit.two] from rfl, parentsAt_append_singleton, hvp]
    apply Prod.ext
    all_goals simp [d, Parents.step, Parents.current, Parents.combine, pairAffine, offsetA]
    all_goals ring
  have hlast : u.getLast? = some Digit.two := by simp [u]
  have hdrop : u.dropLast = v := by simp [u]
  constructor
  · simp [tEP, tileEvenPieces, hlast, hdrop, hvbelow, hpOff, hpAff]
  · simp [tEP, tileEvenPieces, hr, regOdo, hrbelow, hqOff, hqAff]

/-- The even child reads the corrected copy at `V` as the standard base
ladder plus one constant on the first tile of its kept string. -/
theorem even_V_first_tile (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ, ∀ x : Site, x - V d 0 ∈ tileShape ZTile.one →
      x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperLadderValue d (x - V d 0) + dotS (1, 1 - d) x + c := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change ∃ c : ℤ, ∀ x : Site, x - V d 0 ∈ tileShape ZTile.one →
    x ∈ (f u).tEven.dom ∧
      (f u).tEven.val x = paperLadderValue d (x - V d 0) + dotS (1, 1 - d) x + c
  have hlen : u.length < n := by simp [u, v]; omega
  have hnb : ¬ IsBase u := by
    have hw : word m 0 = u := by simp [word, u, v]
    exact hw ▸ CorrectedLQOppStd2ThreeRegisters.nonbase m 0
  have hR := (((hg u hlen).1.2.2.1.2.1 hnb).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have he := (even_entries D f m).1
  change (tEP D f u)[2]? = some (stdPiece ((f v).lOdd true false) (V d 0) (1, 1 - d)) at he
  let p := stdPiece ((f v).lOdd true false) (V d 0) ((1, 1 - d) : Site)
  have hp : p ∈ tEP D f u := List.mem_of_getElem? he
  obtain ⟨cL, hcL⟩ := corrected_contact_values D hS hA hlS f n m hg (by omega)
  obtain ⟨cP, hcP⟩ := hR.2 p hp
  refine ⟨cL + cP, fun x hx => ?_⟩
  obtain ⟨hL, hv⟩ := hcL (x - V d 0) hx
  have hplaced : x ∈ p.placed := by
    change x ∈ (stdPiece ((f v).lOdd true false) (V d 0) (1, 1 - d)).placed
    exact (LTransport.mem_placed_std _ _ _ _).2 hL
  have hdom : x ∈ (f u).tEven.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.2 ⟨p, hp, hplaced⟩
  have hval := hcP x hplaced (by simp [p, stdPiece])
  change (f u).tEven.val x = ((f v).lOdd true false).val (x - V d 0) +
    dotS (1, 1 - d) x + cP at hval
  rw [hv] at hval
  exact ⟨hdom, by linarith⟩

/-- The even child reads its unshifted even register with one constant. -/
theorem even_Q_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (n m : ℕ)
    (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ, ∀ x ∈ (f r).tEven.dom,
      x ∈ (f u).tEven.dom ∧ (f u).tEven.val x = paperStairValue (d - 1) x + c := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change ∃ c : ℤ, ∀ x ∈ (f r).tEven.dom,
    x ∈ (f u).tEven.dom ∧ (f u).tEven.val x = paperStairValue (d - 1) x + c
  have hlen : u.length < n := by simp [u, v]; omega
  have hnb : ¬ IsBase u := by
    have hw : word m 0 = u := by simp [word, u, v]
    exact hw ▸ CorrectedLQOppStd2ThreeRegisters.nonbase m 0
  have hR := (((hg u hlen).1.2.2.1.2.1 hnb).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have he := (even_entries D f m).2
  change (tEP D f u)[4]? = some (stdPiece (f r).tEven 0 0) at he
  let p := stdPiece (f r).tEven 0 0
  have hp : p ∈ tEP D f u := List.mem_of_getElem? he
  obtain ⟨c, hc⟩ := hR.2 p hp
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hq : ∀ x ∈ (f r).tEven.dom, (f r).tEven.val x = paperStairValue (d - 1) x := by
    have h := hb.2.2.2.1
    have hd : d - 1 = 2 * (m : ℤ) + 3 := by dsimp only [d]; push_cast; ring
    rw [← hd] at h
    exact h
  refine ⟨c, fun x hx => ?_⟩
  have hplaced : x ∈ p.placed := by
    change x ∈ (stdPiece (f r).tEven 0 0).placed
    simpa only [sub_zero] using (LTransport.mem_placed_std (f r).tEven 0 0 x).2 (by simpa using hx)
  have hdom : x ∈ (f u).tEven.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.2 ⟨p, hp, hplaced⟩
  have hv := hc x hplaced (by simp [p, stdPiece])
  change (f u).tEven.val x = (f r).tEven.val (x - 0) + dotS 0 x + c at hv
  simp only [sub_zero, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hv
  rw [hq x hx] at hv
  exact ⟨hdom, hv⟩

/-- The corrected `V` copy meets the unshifted stair at the kept-side point
`V + (1, 0)`, with the same increment as the stem-head contact. -/
theorem kept_contact_increment (d : ℤ) (hd : 4 ≤ d) :
    (3 - d, d) ∈ stairF (d - 1) ∧
    ((3 - d, d) : Site) = V d 0 + (1, 0) ∧
    paperStairValue (d - 1) (3 - d, d) -
      (paperLadderValue d (1, 0) + dotS (1, 1 - d) (3 - d, d)) =
        d * (d - 1) / 2 - 1 := by
  have hQ := BaseTileProps.stairV_2d (d - 1) (by omega)
  rw [show 2 - (d - 1) = 3 - d by omega, show 1 + (d - 1) = d by omega] at hQ
  have hP : paperLadderValue d (1, 0) = 0 := by
    rw [BaseTileProps.plV]
    simp only [Prod.mk.injEq]
    split_ifs with h
    · exfalso; omega
    · rw [min_eq_left (by omega : (0 : ℤ) ≤ d + 1 - 1),
        max_eq_right (by omega : (1 : ℤ) + 0 - d - 2 ≤ 0)]
      norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_stairF (by omega)]
    omega
  · apply Prod.ext
    all_goals simp [V]
    all_goals ring
  · rw [hQ, hP]
    simp only [dotS]
    have ht := BaseTileProps.two_mul_T2 d
    have ht' := BaseTileProps.two_mul_T2 (d - 1)
    rw [show (d - 1) * (d - 1 + 1) = d * (d - 1) by ring] at ht'
    nlinarith

/-- The two selected readings of the even child have the same normalization
on the unshifted stair and on the kept first tile of the corrected `V` copy. -/
theorem even_selected_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ,
      (∀ x ∈ (f r).tEven.dom, x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperStairValue (d - 1) x + c) ∧
      (∀ x : Site, x - V d 0 ∈ tileShape ZTile.one → x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperLadderValue d (x - V d 0) + dotS (1, 1 - d) x +
          (c + (d * (d - 1) / 2 - 1))) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let x : Site := (3 - d, d)
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hd' : d - 1 = 2 * (m : ℤ) + 3 := by dsimp only [d]; push_cast; ring
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hrd : (f r).tEven.dom = stairF (d - 1) := by
    rw [hd']
    exact hb.2.2.1
  obtain ⟨cQ, hcQ⟩ := even_Q_values D hS hA f n m hg hm
  obtain ⟨cV, hcV⟩ := even_V_first_tile D hS hA hlS f n m hg hm
  have hq : x ∈ (f r).tEven.dom := by
    rw [hrd]
    exact (kept_contact_increment d hd).1
  have hx : x - V d 0 = ((1, 0) : Site) := by
    apply Prod.ext <;> simp [x, V]
  have hkept : x - V d 0 ∈ tileShape ZTile.one := by rw [hx]; decide
  have q := (hcQ x hq).2
  have p := (hcV x hkept).2
  rw [hx] at p
  have htie : cV = cQ + (d * (d - 1) / 2 - 1) := by
    have ht := (kept_contact_increment d hd).2.2
    change paperStairValue (d - 1) x -
      (paperLadderValue d (1, 0) + dotS (1, 1 - d) x) = _ at ht
    linarith
  refine ⟨cQ, hcQ, ?_⟩
  intro y hy
  obtain ⟨hmem, hval⟩ := hcV y hy
  rw [htie] at hval
  exact ⟨hmem, hval⟩

/-- The original even register is contained in the zero-run even child. -/
theorem register_subset (m : ℕ) : register m 0 ⊆ evenTile (word m 0) := by
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hchild : evenTile (word m 0) = CorrectedLQOppStd2ThreeStrips.child
      (oddTile (List.replicate (m + 1) Digit.three)) (register m 0)
      (A d) (B d) (U d 0) (V d 0) := by
    change register m 1 = _
    simpa only [A, B, U, V] using register_succ m 0
  intro x hx
  rw [hchild]
  simp [CorrectedLQOppStd2ThreeStrips.child, hx]

/-- The bridge has no overlap with the opposite even tile. -/
theorem bridge_disjoint (m : ℕ) (z : Site)
    (hz : z ∈ evenTile (List.replicate m Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    z - A d - B d ∉ evenTile (word m 0) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let x : Site := z - A d - B d
  change x ∉ evenTile (word m 0)
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hzcoord := CorrectedLQOppStd2ThreeBounds.even_base_coordinates m z hz
  change 3 - d ≤ z.1 ∧ z.1 ≤ d - 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ d at hzcoord
  have hx : x.2 ≤ -3 := by
    simp only [x, A, B, Prod.snd_sub]
    omega
  have hxV : (x - V d 0).2 < 0 := by
    simp only [Prod.snd_sub, V, Nat.cast_zero, mul_zero, zero_smul, add_zero]
    omega
  intro hmem
  have h := CorrectedLQOppStd2ThreePieces.actual_bridge m 0 z hz
  change x ∈ evenTile (word m 0) → x ∈ register m 0 ∨
    x - V d 0 ∈ oddTile (List.replicate (m + 1) Digit.three) at h
  rcases h hmem with hQ | hP
  · have hQ' := CorrectedLQOppStd2ThreeBounds.even_base_coordinates m x hQ
    change 3 - d ≤ x.1 ∧ x.1 ≤ d - 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ d at hQ'
    omega
  · rw [SiteBase.oddTile_rep_three (m + 1) (by omega), mem_ladderF (by omega)] at hP
    omega

/-- A first-stem point meets the opposite even tile exactly on its top row;
the overlap lies in the unshifted even register. -/
theorem stem_overlap (m : ℕ) (z : Site)
    (hz : z ∈ oddTile (List.replicate (m + 1) Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    z + U d 0 - A d - B d ∈ evenTile (word m 0) ↔
      z.2 = d + 2 ∧ 3 ≤ z.1 ∧ z.1 ≤ d + 1 := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hd : 4 ≤ d := by dsimp only [d]; omega
  obtain ⟨a, b⟩ := z
  let x : Site := (a - 2, b - d - 2)
  have hx : ((a, b) : Site) + U d 0 - A d - B d = x := by
    apply Prod.ext <;> simp [x, U, A, B] <;> ring
  rw [hx]
  have hzP := hz
  rw [SiteBase.oddTile_rep_three (m + 1) (by omega), mem_ladderF (by omega)] at hzP
  have hQ : x ∈ register m 0 ↔ b = d + 2 ∧ 3 ≤ a ∧ a ≤ d + 1 := by
    change x ∈ evenTile (List.replicate m Digit.three) ↔ _
    rw [SiteBase.evenTile_rep_three]
    have hd' : d - 1 = 2 * (m : ℤ) + 3 := by dsimp only [d]; push_cast; ring
    rw [← hd', mem_stairF (by omega)]
    simp only [x]
    omega
  have hP : x - V d 0 ∉ oddTile (List.replicate (m + 1) Digit.three) := by
    intro h
    rw [SiteBase.oddTile_rep_three (m + 1) (by omega), mem_ladderF (by omega)] at h
    simp only [x, V, Nat.cast_zero, mul_zero, zero_smul, add_zero,
      Prod.mk_sub_mk] at h
    omega
  have hsel := CorrectedLQOppStd2ThreePieces.actual_stem m 0 0 (a, b) hz
  dsimp only at hsel
  have hsel' : x ∈ evenTile (word m 0) → x ∈ register m 0 ∨
      x - V d 0 ∈ oddTile (List.replicate (m + 1) Digit.three) := by
    rw [← hx]
    simpa only [Nat.cast_zero, zero_add, one_smul] using hsel
  constructor
  · intro h
    rcases hsel' h with h | h
    · exact hQ.1 h
    · exact (hP h).elim
  · intro h
    exact register_subset m (hQ.2 h)

/-- The positive short correction and its opposite even copy occupy entries
`3` and `5` of the odd standard decomposition. -/
theorem odd_entries (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let u := List.replicate (m + 1) Digit.three ++ [Digit.two]
    let w := u ++ [Digit.three]
    (tOP D f w)[3]? = some (stdPiece ((f u).lEven true false)
      (CorrectedHeadColumn.evenOff u true false) (CorrectedHeadHeights.outerAff u true false)) ∧
    (tOP D f w)[5]? = some (stdPiece (f u).tEven
      (CorrectedLQOpp.oppOff w true) (CorrectedLQOpp.oppAff w true)) := by
  dsimp only
  let u := List.replicate (m + 1) Digit.three ++ [Digit.two]
  let w := u ++ [Digit.three]
  change (tOP D f w)[3]? = some (stdPiece ((f u).lEven true false)
      (CorrectedHeadColumn.evenOff u true false) (CorrectedHeadHeights.outerAff u true false)) ∧
    (tOP D f w)[5]? = some (stdPiece (f u).tEven
      (CorrectedLQOpp.oppOff w true) (CorrectedLQOpp.oppAff w true))
  have hphase : W1Odd w = false := by
    rw [show w = u ++ [Digit.three] from rfl, ConnectedAltL.W1Odd_snoc_three]
    simp [u, W1Odd, Farey.phase, List.count_append, List.count_replicate]
  obtain ⟨hL, _⟩ := CorrectedLAdjacentP.entries D f u true false
  have hreg : (regsAt w).2 = some w.dropLast := by
    dsimp only [w]
    rw [WeakStepPaper.regsAt_snoc]
    simp [regStep]
  have hO := CorrectedLQOppStd.tOP_opp D f w (by simp [w]) (by simp [w]) hreg true
  constructor
  · simpa [w, hphase] using hL
  · simpa [CorrectedLQOppStd.oIdx, hphase, w] using hO

end FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeTransport
