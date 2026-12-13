import FLatticePaper.Tiles.CorrectedRunGlue
import FLatticePaper.Tiles.LOppPureTwoStemContact

/-! # Endpoint contacts for the positive pure-two run

The corner contacts at the first stem and the last head connect the two ends
to the translated middle decomposition. -/

namespace FLatticePaper.Tiles.LOppPureTwoRunGlue

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open JointFamily SurgicalWeak
open CorrectedRunGlue
open LOppPureTwoGeometry
open LOppPureTwoExceptions
open LOppPureTwoStemContact

/-- A translated first-head exception is among the added exceptions of the
last positive head when the two head placements agree. -/
theorem transported_head_avoids_exception
    (S : WeakData) (pO pE aO aE : Word → PartialOdometer) (m k : ℕ) (off t y : Site)
    (hoff : (JointRot.eHead S pO pE aO aE (word m k) false 0).off + off + t =
      ConnectedAltL.eHeadPos (word m (k + 1)) true (2 * (k + 1)))
    (hy : y ∉ lastHeadExceptions m (k + 1)) :
    y - t - off ∉ (JointRot.eHead S pO pE aO aE (word m k) false 0).exc := by
  intro he
  have hstair : y - t - off - (JointRot.eHead S pO pE aO aE (word m k) false 0).off +
      ((0 : ℤ), (1 : ℤ)) ∈
        paperNearStairAltA (2 * ((stripTrailing Digit.three (word m k)).length : ℤ) + 1) := by
    simp only [JointRot.eHead] at he ⊢
    split_ifs at he
    · exact he.1
    · simp at he
  have hsize : 2 * ((stripTrailing Digit.three (word m k)).length : ℤ) + 1 = 2 * (m : ℤ) + 3 := by
    rw [word_strip]
    simp only [LBaseHeads.twos, List.length_replicate, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsize] at hstair
  have hcoord : y - t - off - (JointRot.eHead S pO pE aO aE (word m k) false 0).off =
      y - ConnectedAltL.eHeadPos (word m (k + 1)) true (2 * (k + 1)) := by
    rw [← hoff]
    abel
  rw [hcoord] at hstair
  exact hy hstair

/-- The two good endpoint contacts enter the translated middle whenever the
second stem and the penultimate head have the placements of its moved pieces. -/
theorem endpoint_contacts (m k : ℕ) (prior : List Piece) (p q : Piece) (s a : Site)
    (hp : p.placed = (positiveStem m (k + 1) 0).placed)
    (hpe : p.exc = (positiveStem m (k + 1) 0).exc)
    (hq : q.placed = (positiveHead m (k + 1) (2 * (k + 1))).placed)
    (hqe : q.exc = (positiveHead m (k + 1) (2 * (k + 1))).exc)
    (hstem : ∃ v ∈ prior, (positiveStem m (k + 1) 1).placed = (CorrectedLAdjacentP.moved s a v).placed)
    (hhead : ∃ v ∈ prior,
      (positiveHead m (k + 1) (2 * (k + 1) - 1)).placed = (CorrectedLAdjacentP.moved s a v).placed) :
    (∃ x ∈ p.placed, x ∉ p.exc ∧ x - s ∈ pieceUnion prior) ∧
    (∃ x ∈ q.placed, x ∉ q.exc ∧ x ∉ lastHeadExceptions m (k + 1) ∧ x - s ∈ pieceUnion prior) := by
  obtain ⟨u, hu, hu_eq⟩ := hstem
  obtain ⟨v, hv, hv_eq⟩ := hhead
  obtain ⟨x, hxp, hxpe, hxu, -, -, -⟩ := first_stem_contact m k
  obtain ⟨y, hyv, -, hyq, hyqe, hyE, -, -⟩ := last_head_contact m k
  have hxu' : x - s ∈ u.placed := (mem_moved u s a x).1 (hu_eq ▸ hxu)
  have hyv' : y - s ∈ v.placed := (mem_moved v s a y).1 (hv_eq ▸ hyv)
  refine ⟨⟨x, ?_, ?_, JointGlue.mem_pieceUnion.mpr ⟨u, hu, hxu'⟩⟩,
    ⟨y, ?_, ?_, hyE, JointGlue.mem_pieceUnion.mpr ⟨v, hv, hyv'⟩⟩⟩
  · rwa [hp]
  · rwa [hpe]
  · rwa [hq]
  · rwa [hqe]

/-- A common comparison on the positive pure-two correction, provided the
piece transports and the four placement identifications are known. -/
theorem common_ext (o G : PartialOdometer) (prior : List Piece) (p q : Piece)
    (m k : ℕ) (s a t α : Site)
    (hR : RespectsPieces o (p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q])))
    (hconn : (overlapGraph (JointGlue.goodPart prior)).Connected)
    (hprior_cov : JointGlue.PiecesCovered prior)
    (hfull_cov : JointGlue.PiecesCovered (p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q])))
    (hprior : ∀ v ∈ prior, ∃ κ : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a v).placed,
      x ∉ (CorrectedLAdjacentP.moved s a v).exc → x - t ∈ G.dom ∧
        G.val (x - t) = JointGlue.pieceVal (CorrectedLAdjacentP.moved s a v) x + dotS α x + κ)
    (hfirst : ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc →
      x - t ∈ G.dom ∧ G.val (x - t) = JointGlue.pieceVal p x + dotS α x + κ)
    (hlast : ∃ κ : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ lastHeadExceptions m (k + 1) →
      x - t ∈ G.dom ∧ G.val (x - t) = JointGlue.pieceVal q x + dotS α x + κ)
    (hp : p.placed = (positiveStem m (k + 1) 0).placed)
    (hpe : p.exc = (positiveStem m (k + 1) 0).exc)
    (hq : q.placed = (positiveHead m (k + 1) (2 * (k + 1))).placed)
    (hqe : q.exc = (positiveHead m (k + 1) (2 * (k + 1))).exc)
    (hstem : ∃ v ∈ prior, (positiveStem m (k + 1) 1).placed = (CorrectedLAdjacentP.moved s a v).placed)
    (hhead : ∃ v ∈ prior,
      (positiveHead m (k + 1) (2 * (k + 1) - 1)).placed = (CorrectedLAdjacentP.moved s a v).placed) :
    ∃ c : ℤ, ∀ x ∈ o.dom, x ∉ lastHeadExceptions m (k + 1) →
      x - t ∈ G.dom ∧ G.val (x - t) = o.val x + dotS α x + c := by
  obtain ⟨hs, hh⟩ := endpoint_contacts m k prior p q s a hp hpe hq hqe hstem hhead
  exact common_ext_with_endpoints o G prior p q s a t α (lastHeadExceptions m (k + 1))
    hR hconn hprior_cov hfull_cov hprior hfirst hlast hs hh

end FLatticePaper.Tiles.LOppPureTwoRunGlue
