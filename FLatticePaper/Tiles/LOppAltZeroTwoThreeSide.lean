import FLatticePaper.Tiles.LOppAltZeroTwoThreeChart
import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeTransport
import FLatticePaper.Tiles.BaseVertPiece
import FLatticePaper.Tiles.BaseCasePseudoSquares
import FLatticePaper.Tiles.LOppAltZeroTwoThirdEntry

/-! # The retained base-ladder side after a two

The boundary segment selected by the added head lies in the retained side
of the corrected odd copy and shares the first-tile normalization.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThreeSide

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly SiteStrings CorrectedLQOppStd2ThreeSelect

/-- The selected diagonal of the base ladder belongs to its left string. -/
theorem segment_on_left (m : ℕ) (b : ℤ)
    (hb : 3 ≤ b) (hb' : b ≤ 2 * (m + 1 : ℕ) + 2) :
    ((2 - b, b - 1) : Site) ∈
      placedSites (vRevStringAt (vWordOf (List.replicate (m + 1) Digit.three) false).reverse 0) := by
  rw [BaseVertPiece.vWordOf_three_false]
  change ((2 - b, b - 1) : Site) ∈ placedSites (vRevStringAt (ladderV (m + 1)).reverse (0, 0))
  rw [piece_left]
  let j := (b - 2).toNat
  have hj : (j : ℤ) = b - 2 := Int.toNat_of_nonneg (by omega)
  have hjbound : j ≤ 2 * (m + 1) := by
    have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    exact_mod_cast (show (j : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) by push_cast; omega)
  right
  refine ⟨j, hjbound, ?_⟩
  simp only [zeroAt, zero_sub, zero_add, hj]
  omega

/-- The corrected odd odometer and the base ladder have one difference on
the entire retained left string. -/
theorem corrected_left_reading (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 1 < n) :
    let v := List.replicate (m + 1) Digit.three
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ, ∀ x ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
      x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val x = paperLadderValue d x + c := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hv : v.length < n := by simpa [v] using hm
  have hdef : OddLDefined v := by
    apply JointRot.oddLDefined_of_mem
    exact ⟨Digit.three, by simp [v], by decide⟩
  have hphase : W1Odd v = false := by simp [v, W1Odd, BaseTileProps.phase_three]
  have hL := ((hg v hv).1.2.2.2).1 true false hdef
  rw [hlS] at hL
  obtain ⟨_, c, hc⟩ := hL.2
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg hm
  refine ⟨c, fun x hx => ?_⟩
  have hs : Side.vMinus ∈ paperLSides true (W1Odd v) true false := by
    simp [paperLSides, hphase]
  have hx' : x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vMinus) := by
    simpa [sideString] using hx
  obtain ⟨hcor, hstd, hval⟩ := hc .vMinus hs x hx'
  exact ⟨hcor, hstd, by rw [hval, hb.2.1 x hstd]⟩

set_option maxHeartbeats 400000 in
/-- The unshifted stair and the corrected V copy have the same normalization
on the full retained left string. -/
theorem even_selected_left_reading (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    ∃ c : ℤ,
      (∀ x ∈ (f r).tEven.dom, x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperStairValue (d - 1) x + c) ∧
      (∀ x : Site, x - V d 0 ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) →
        x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperLadderValue d (x - V d 0) + dotS (1, 1 - d) x +
          (c + (d * (d - 1) / 2 - 1))) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let p := stdPiece ((f v).lOdd true false) (V d 0) ((1, 1 - d) : Site)
  let x0 : Site := (3 - d, d)
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hlen : u.length < n := by simp [u, v]; omega
  have hnb : ¬ IsBase u := by
    have hw : CorrectedLQOppStd2ThreeRegisters.word m 0 = u := by
      simp [CorrectedLQOppStd2ThreeRegisters.word, u, v]
    exact hw ▸ CorrectedLQOppStd2ThreeRegisters.nonbase m 0
  have hR := (((hg u hlen).1.2.2.1.2.1 hnb).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have he := (CorrectedLQOppTwoBaseThreeTransport.even_entries D f m).1
  have hp : p ∈ tEP D f u := List.mem_of_getElem? he
  obtain ⟨cL, hcL⟩ := corrected_left_reading D hS hA hlS f n m hg (by omega)
  obtain ⟨cP, hcP⟩ := hR.2 p hp
  obtain ⟨cQ, hcQ⟩ := CorrectedLQOppTwoBaseThreeTransport.even_Q_values D hS hA f n m hg hm
  have hcopy : ∀ x : Site, x - V d 0 ∈
      placedSites (vRevStringAt (vWordOf v false).reverse 0) →
      x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperLadderValue d (x - V d 0) + dotS (1, 1 - d) x + (cL + cP) := by
    intro x hx
    obtain ⟨hL, _, hval⟩ := hcL (x - V d 0) hx
    have hplaced : x ∈ p.placed := by
      change x ∈ (stdPiece ((f v).lOdd true false) (V d 0) (1, 1 - d)).placed
      exact (LTransport.mem_placed_std _ _ _ _).2 hL
    have hdom : x ∈ (f u).tEven.dom := by
      rw [hR.1]
      exact JointGlue.mem_pieceUnion.2 ⟨p, hp, hplaced⟩
    have hread := hcP x hplaced (by simp [p, stdPiece])
    change (f u).tEven.val x = ((f v).lOdd true false).val (x - V d 0) +
      dotS (1, 1 - d) x + cP at hread
    rw [hval] at hread
    exact ⟨hdom, by linarith⟩
  have hbase := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hrd : (f r).tEven.dom = stairF (d - 1) := by
    have heq : d - 1 = 2 * (m : ℤ) + 3 := by dsimp [d]; ring
    rw [heq]
    exact hbase.2.2.1
  have hq0 : x0 ∈ (f r).tEven.dom := by
    rw [hrd]
    exact (CorrectedLQOppTwoBaseThreeTransport.kept_contact_increment d hd).1
  have hx0 : x0 - V d 0 = ((1, 0) : Site) := by
    apply Prod.ext <;> simp [x0, V]
  have hside0 : x0 - V d 0 ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) := by
    rw [hx0]
    exact AltStdLeft.left_first v (1, 0) (by decide)
  have hqv := (hcQ x0 hq0).2
  have hpv := (hcopy x0 hside0).2
  rw [hx0] at hpv
  have htie : cL + cP = cQ + (d * (d - 1) / 2 - 1) := by
    have ht := (CorrectedLQOppTwoBaseThreeTransport.kept_contact_increment d hd).2.2
    change paperStairValue (d - 1) x0 -
      (paperLadderValue d (1, 0) + dotS (1, 1 - d) x0) = _ at ht
    linarith
  refine ⟨cQ, hcQ, ?_⟩
  intro x hx
  obtain ⟨hmem, hval⟩ := hcopy x hx
  rw [htie] at hval
  exact ⟨hmem, hval⟩

set_option maxHeartbeats 400000 in
/-- The neighboring plain odd copy is normalized at its common point with
the retained corrected copy. -/
theorem even_plain_reading (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (n m : ℕ) (hg : GoodBelow D f n) (hm : m + 2 < n) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let u := v ++ [Digit.two]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let x0 := V d 0 + B d + ((1, 0) : Site)
    let δ := paperLadderValue d (2 - d, d + 1) - paperLadderValue d (1, 0) - dotS (aP2 u) x0
    ∃ c : ℤ,
      (∀ x ∈ (f r).tEven.dom, x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperStairValue (d - 1) x + c) ∧
      (∀ x : Site, x - V d 0 ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) →
        x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperLadderValue d (x - V d 0) + dotS (1, 1 - d) x +
          (c + (d * (d - 1) / 2 - 1))) ∧
      (∀ x : Site, x - (V d 0 + B d) ∈ (f v).tOdd.dom →
        x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperLadderValue d (x - (V d 0 + B d)) +
          dotS ((1, 1 - d) + aP2 u) x + (c + (d * (d - 1) / 2 - 1) + δ)) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let x0 := V d 0 + B d + ((1, 0) : Site)
  let δ := paperLadderValue d (2 - d, d + 1) - paperLadderValue d (1, 0) - dotS (aP2 u) x0
  let p := stdPiece (f v).tOdd (V d 0 + B d) ((1, 1 - d) + aP2 u)
  have hlen : u.length < n := by simp [u, v]; omega
  have hnb : ¬ IsBase u := by
    have hw : CorrectedLQOppStd2ThreeRegisters.word m 0 = u := by
      simp [CorrectedLQOppStd2ThreeRegisters.word, u, v]
    exact hw ▸ CorrectedLQOppStd2ThreeRegisters.nonbase m 0
  have hR := (((hg u hlen).1.2.2.1.2.1 hnb).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have hword : CorrectedLQOppStd2ThreeRegisters.word m 0 = u := by
    simp [CorrectedLQOppStd2ThreeRegisters.word, u, v]
  have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m 0 0 0
  dsimp only at hoff
  rw [hword] at hoff
  have hpOff : q0Off u .p1DMinus = V d 0 := by
    have h := hoff.2.2.2.2.2
    simpa [CorrectedLQOppStd2.pSubOff, d] using h
  have hP : vP2 u = B d := by
    have h := (CorrectedLQOppStd2ThreeRegisters.periods m 0).2.1
    simpa [hword, A, B, d] using h
  have hphase : W1Odd u = false := by
    simp [u, v, W1Odd, phase, List.count_append, List.count_replicate]
  have hvp := BaseTileProps.parents_three (m + 1)
  change parentsAt v = _ at hvp
  have hpAff : q0Aff u .p1DMinus = ((1, 1 - d) : Site) := by
    simp only [q0Aff, hphase, Bool.false_eq_true, ↓reduceIte]
    rw [show u = v ++ [Digit.two] from rfl, parentsAt_append_singleton, hvp]
    apply Prod.ext <;> simp [d, Parents.step, Parents.current, Parents.combine, pairAffine, offsetA]
    all_goals ring
  have hp : p ∈ tEP D f u := by
    apply List.mem_of_getElem?
    have h := LOppAltZeroTwoThirdEntry.third_entry D f v
    change (tEP D f u)[3]? = some (stdPiece (f v).tOdd
      (q0Off u .p1DMinus + vP2 u) (q0Aff u .p1DMinus + aP2 u)) at h
    rw [hpOff, hpAff, hP] at h
    exact h
  obtain ⟨cP, hcP⟩ := hR.2 p hp
  obtain ⟨c, hcQ, hcV⟩ := even_selected_left_reading D hS hA hlS f n m hg hm
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hside : x0 - V d 0 ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) := by
    have he : x0 - V d 0 = ((2 - d, d + 1) : Site) := by
      apply Prod.ext <;> simp [x0, V, B]
      all_goals ring
    rw [he, BaseVertPiece.vWordOf_three_false]
    change ((2 - d, d + 1) : Site) ∈ placedSites (vRevStringAt (ladderV (m + 1)).reverse (0, 0))
    rw [piece_left]
    right
    refine ⟨2 * (m + 1), le_rfl, ?_⟩
    simp only [zeroAt, zero_sub, zero_add]
    dsimp [d]
    omega
  have hx0 : x0 - (V d 0 + B d) = ((1, 0) : Site) := by dsimp [x0]; abel
  have hbase : ((1, 0) : Site) ∈ (f v).tOdd.dom := by
    rw [hb.1, mem_ladderF (by dsimp [d]; omega)]
    dsimp only [d]
    omega
  have hplaced : x0 ∈ p.placed := by
    apply JointRot.mem_placed.mpr
    change x0 - (V d 0 + B d) ∈ (f v).tOdd.dom
    rwa [hx0]
  have hvalP := hcP x0 hplaced (by simp [p, stdPiece])
  change (f u).tEven.val x0 = (f v).tOdd.val (x0 - (V d 0 + B d)) +
    dotS ((1, 1 - d) + aP2 u) x0 + cP at hvalP
  rw [hx0, hb.2.1 (1, 0) hbase] at hvalP
  have hvalV := (hcV x0 hside).2
  have hxV : x0 - V d 0 = ((2 - d, d + 1) : Site) := by
    apply Prod.ext <;> simp [x0, V, B]
    all_goals ring
  rw [hxV] at hvalV
  have htie : cP = c + (d * (d - 1) / 2 - 1) + δ := by
    change (f u).tEven.val x0 = paperLadderValue d (2 - d, d + 1) +
      dotS (1, 1 - d) x0 + (c + (d * (d - 1) / 2 - 1)) at hvalV
    dsimp only [δ, d] at hvalP hvalV ⊢
    simp only [dotS, Prod.fst_add, Prod.snd_add, add_mul] at hvalP hvalV ⊢
    linarith only [hvalP, hvalV]
  refine ⟨c, hcQ, hcV, ?_⟩
  intro x hx
  have hplaced' : x ∈ p.placed := by
    apply JointRot.mem_placed.mpr
    exact hx
  have hdom : x ∈ (f u).tEven.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.2 ⟨p, hp, hplaced'⟩
  have hval := hcP x hplaced' (by simp [p, stdPiece])
  change (f u).tEven.val x = (f v).tOdd.val (x - (V d 0 + B d)) +
    dotS ((1, 1 - d) + aP2 u) x + cP at hval
  rw [hb.2.1 _ hx, htie] at hval
  exact ⟨hdom, hval⟩

end FLatticePaper.Tiles.LOppAltZeroTwoThreeSide
