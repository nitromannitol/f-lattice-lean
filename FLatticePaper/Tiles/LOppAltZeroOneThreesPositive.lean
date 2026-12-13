import FLatticePaper.Tiles.LOppAltZeroOneThreesReadings

/-! # The positive opposite pair after threes and one

The short and added-head overlaps share the same comparison constant,
determined at the head and register-copy contacts.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneThreesPositive

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs LCorrecProps CorrectedHeadColumn CorrectedHeadHeights

set_option maxHeartbeats 400000 in
/-- The positive correction and opposite entry have one difference on
their complete physical overlap. -/
theorem positive_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∃ c : ℤ, ∀ z ∈ L.placed, z ∈ P.placed → pieceVal L z - pieceVal P z = c := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let zS : Site := (d + 4, 2 * d + 3)
  let zC : Site := (d + 4, 2 * d + 5)
  let zH : Site := (d + 3, 2 * d + 5)
  let zQ : Site := (d + 2, 2 * d + 5)
  have hu : u.length < w.length := by simp [u, w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u]); cases he
    · have he := h Digit.one (by simp [u]); cases he
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by rwa [hstrip]
  have hi0 : 0 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by simp [hcount]
  have hi1 : 1 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by simp [hcount]
  obtain ⟨b0, hb0⟩ := CorrectedBaseHeads.on_head D f u true true 0 hdef hpre (hg u hu).1 hi0
  obtain ⟨b1, hb1⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi1
  obtain ⟨c, hc⟩ := LOppAltZeroOneThreesShort.stem_and_head_comparison D hS hA hB f m hg
  obtain ⟨kQ, hQ⟩ := LOppAltZeroOneThreesContact.row_copy_reading D f m hg
  obtain ⟨kR, hR⟩ := LOppAltZeroOneThreesContact.odd_copy_reading D f m hg
  obtain ⟨hs0, hsQ, hsP, hc0, hc1, hh1, hhQ, _, hqQ, hqR, _⟩ :=
    LOppAltZeroOneThreesContact.contact_placements D hS hB f m hg
  have hinc := LOppAltZeroOneThreesReadings.contact_increments D hS hA hB f m hg
  have hshort := hc zS (Or.inr hs0) hsP
  have h0S := hb0 zS hs0
  have h0C := hb0 zC hc0
  have h1C := hb1 zC hc1
  have h1H := hb1 zH hh1
  have hQS := (hQ zS hsQ).2
  have hQH := (hQ zH hhQ).2
  have hQQ := (hQ zQ hqQ).2
  have hRQ := (hR zQ hqR).2
  have hH : pieceVal (outer f u true true) zH -
      pieceVal (stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)) zH = c := by
    linarith [hshort, h0S, h0C, h1C, h1H, hQS, hQH, hinc.1, hinc.2.1, hinc.2.2.1]
  have htie : c = 2 * d + 5 + b1 - kR := by
    linarith [hH, h1H, hQH, hQQ, hRQ, hinc.2.2.2]
  refine ⟨c, ?_⟩
  intro z hzL hzP
  rcases LOppAltZeroOneThreesCover.actual_overlap_cover D hS hB f m hg z hzL hzP with
    ⟨hzQ, hzS | hzH0 | hzH1⟩ | ⟨hzR, hzH1⟩
  · exact hc z (Or.inl hzS) hzP
  · exact hc z (Or.inr hzH0) hzP
  · have hz := LOppAltZeroOneThreesContact.added_even_contact D hS hB f m hg z hzH1 hzQ
    change z = zH at hz
    rw [hz]
    exact hH
  · have hseg := LOppAltZeroOneThreesReadings.added_odd_difference D hS hA hB f m hg z hzH1 hzR
    have hL := hb1 z hzH1
    have hP := (hR z hzR).2
    linarith [hseg, hL, hP, htie]

set_option maxHeartbeats 400000 in
/-- The positive correction and opposite even entry are compatible after
a nonempty pure-three predecessor and an exit by one. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    PairCompat (aEP D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three])) 0 2 := by
  have hentries := LOppAltZeroOneThreesFrame.positive_entries D f m
  obtain ⟨c, hc⟩ := positive_comparison D hS hA hB f m hg
  intro P Q hP hQ
  rw [hentries.1, Option.some.injEq] at hP
  rw [hentries.2, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c, ?_⟩
  intro z hzL hzP _ _
  exact hc z hzL hzP

end FLatticePaper.Tiles.LOppAltZeroOneThreesPositive
