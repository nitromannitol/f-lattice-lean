import FLatticePaper.Tiles.LOppAltZeroBridgeAssembly
import FLatticePaper.Tiles.LOppAltZeroEntryTwoContact
import FLatticePaper.Tiles.LOppAltZeroSecondHeadEvenProjection
import FLatticePaper.Tiles.LOppAltZeroOneSigned
import FLatticePaper.Tiles.LOppAltZeroTwoAll
import FLatticePaper.Tiles.CorrectedLQAltAll

/-! # Assembly of the zero-run alternate opposite comparison

The nonbase exit by one uses a single constant on the two actual registered
overlaps. The base predecessor and the exit by two use their signed comparisons.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneAssembly

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroStemHeadFrame LOppAltZeroEntryTwoContact

set_option maxHeartbeats 400000 in
/-- The physical overlap after a nonbase exit by one is covered by the
row against the stem or either head, and by entry two against the added head. -/
theorem overlap_cover (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let H := head D f u true true
    ∀ z ∈ L.placed, z ∈ P.placed →
      (z ∈ (physicalRow f v).placed ∧
        (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed)) ∨
        (z ∈ (physicalEntryTwo f v).placed ∧ z ∈ (H 1).placed) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let G := evenOff u true true
  let o := fun t => (below f u t).tOdd
  let e := fun t => (below f u t).tEven
  let ao := fun t => (below f u t).aOdd
  let ae := fun t => (below f u t).aEven
  let H := JointRot.eHead D.S o e ao ae u true
  have hu : u.length < w.length := by simp [w]
  have hlen : v.length < u.length := by simp [u]
  have hvlen : v.length < w.length := hlen.trans hu
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hdouble : (!u.isEmpty && u.all (fun t => decide (t = Digit.two))) = false := by
    simp [u, List.all_append]
  have hbelow : below f u v = f v := below_of_lt f u v hlen
  have hstem : JointRot.eStem D.S o e u true 0 = localStem f v :=
    local_correction_stem D f v
  have hmid : JointRot.eMid D.S o e u true =
      [stdPiece (f v).tEven (TileHalfTurnL.eBridgePos u true)
        (evenLInitAff u true + altAff u (JointRot.eK u true).2.1)] := by
    simp [JointRot.eMid, hstrip, hcount, hdouble, hreg, regOdo, e, hbelow,
      TileHalfTurnL.eBridgePos, JointRot.eK]
  have hR := ((hg u hu).1.2.2.2.2 true true hdef).1
  change RespectsPieces ((f u).lEven true true) (evenLPieces D.S o e ao ae u true true) at hR
  have huDom := CorrectedLQFam.tEven_dom D hS f u (hg u hu).1
  have hvDom := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  change ∀ z ∈ (outer f u true true).placed,
    z ∈ (stdPiece (f u).tEven (CorrectedLQ.offQ w false)
      (CorrectedLQ.affQ w false)).placed →
      (z ∈ (physicalRow f v).placed ∧
        (z ∈ (physicalStem f v).placed ∨ z ∈ (head D f u true true 0).placed ∨
          z ∈ (head D f u true true 1).placed)) ∨
        (z ∈ (physicalEntryTwo f v).placed ∧ z ∈ (head D f u true true 1).placed)
  intro z hz hzP
  have hlocal : z - G ∈ ((f u).lEven true true).dom := JointRot.mem_placed.mp hz
  rw [hR.1, JointRot.evenLPieces_split, hmid, JointGlue.mem_pieceUnion] at hlocal
  obtain ⟨p, hp, hzp⟩ := hlocal
  rcases List.mem_append.mp hp with hfoot | hhead
  · rcases List.mem_append.mp hfoot with hstem_mem | hbridge
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hstem_mem
      have hi0 : i = 0 := by
        have hn := List.mem_range.mp hi
        rw [hcount] at hn
        omega
      subst i
      change z - G ∈ (JointRot.eStem D.S o e u true 0).placed at hzp
      rw [hstem] at hzp
      have hs : z ∈ (physicalStem f v).placed := by
        apply JointRot.mem_placed.mpr
        change z - ((localStem f v).off + G) ∈ (localStem f v).odo.dom
        rw [show z - ((localStem f v).off + G) = z - G - (localStem f v).off by abel]
        exact JointRot.mem_placed.mp hzp
      exact Or.inl ⟨LOppAltZeroExitOneCover.physical_stem_opposite_only_row D hS f v hv hg z hs hzP,
        Or.inl hs⟩
    · obtain rfl := List.mem_singleton.mp hbridge
      have hb := JointRot.mem_placed.mp hzp
      change z - G - TileHalfTurnL.eBridgePos u true ∈ (f v).tEven.dom at hb
      have hb' : z - (G + TileHalfTurnL.eBridgePos u true) ∈ evenTile v := by
        rw [← hvDom, sub_add_eq_sub_sub]
        exact hb
      have hP := JointRot.mem_placed.mp hzP
      change z - CorrectedLQ.offQ w false ∈ (f u).tEven.dom at hP
      rw [huDom] at hP
      exact False.elim (LOppAltZeroBridgeAssembly.bridge_opposite_disjoint v hv z hb' hP)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hhead
    have hi' : i = 0 ∨ i = 1 := by
      have hi2 := List.mem_range.mp hi
      simp only [hcount, zero_add, if_true, Nat.sub_zero, mul_one] at hi2
      omega
    have hh : z ∈ (head D f u true true i).placed := by
      apply JointRot.mem_placed.mpr
      change z - ((H i).off + G) ∈ (H i).odo.dom
      rw [show z - ((H i).off + G) = z - G - (H i).off by abel]
      exact JointRot.mem_placed.mp hzp
    rcases hi' with rfl | rfl
    · exact Or.inl ⟨LOppAltZeroFirstHeadLastCopy.physical_first_head_opposite_only_row
        D hS hB f v hv hg z hh hzP, Or.inr (Or.inl hh)⟩
    · rcases LOppAltZeroSecondHeadEvenProjection.physical_head_one_opposite_two_copies
        D hS hB f v hv hg z hh hzP with hQ | hR
      · exact Or.inl ⟨hQ, Or.inr (Or.inr hh)⟩
      · exact Or.inr ⟨hR, hh⟩

/-- The shared physical comparison implies compatibility at the two
actual alternate-even indices. -/
theorem positive_pair_of_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hcomparison :
      let u := v ++ [Digit.one]
      let w := u ++ [Digit.three]
      let L := outer f u true true
      let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
      let H := head D f u true true
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
        ∃ C : ℤ,
          (∀ z ∈ (physicalRow f v).placed,
            (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed) →
              pieceVal L z - pieceVal P z = C) ∧
          ∀ z ∈ (H 1).placed, z ∈ (physicalEntryTwo f v).placed → pieceVal L z - pieceVal P z = C) :
    PairCompat (aEP D f ((v ++ [Digit.one]) ++ [Digit.three])) 0 2 := by
  obtain ⟨hL, hP, C, hrow, hodd⟩ := hcomparison
  intro L P hL' hP'
  rw [hL, Option.some.injEq] at hL'
  rw [hP, Option.some.injEq] at hP'
  subst L P
  refine ⟨C, ?_⟩
  intro z hzL hzP _ _
  rcases overlap_cover D hS hB f v hv hg z hzL hzP with ⟨hq, h⟩ | ⟨hr, hh⟩
  · exact hrow z hq h
  · exact hodd z hh hr

/-- The zero-run input follows from the positive nonbase exit-one pair. -/
theorem zero_of_nonbase_one (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides)
    (hone : ∀ (f : Word → JSlice) (v : Word), ¬ IsBase v →
      GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length) →
        PairCompat (aEP D f ((v ++ [Digit.one]) ++ [Digit.three])) 0 2) :
    CorrectedLQAltAll.AltOppZeroInput D := by
  intro f u hg _ hdef hlast plus
  obtain ⟨v, s, k, hs, hu⟩ := hdef
  cases k with
  | zero =>
    have hu' : u = v ++ [s] := by simpa using hu
    subst u
    simp only [List.replicate_zero, List.append_nil] at hg ⊢
    cases s
    · by_cases hv : IsBase v
      · exact LOppAltZeroOneSigned.base_signed_pair D hS hA hB f v hv hg plus
      · exact LOppAltZeroOneSigned.signed_of_positive D hS hA f v hg (hone f v hv hg) plus
    · exact LOppAltZeroTwoAll.exit_two D hS hA hB hAnc hlS f (v ++ [Digit.two]) hg (by simp) plus
    · exact False.elim (hs rfl)
  | succ k =>
    apply False.elim
    apply hlast
    rw [hu, List.replicate_succ', ← List.append_assoc, List.getLast?_append]
    simp

end FLatticePaper.Tiles.LOppAltZeroOneAssembly
