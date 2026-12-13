import FLatticePaper.Tiles.CorrectedLQOppFamK0
import FLatticePaper.Tiles.CorrectedLQOppStd
import FLatticePaper.Tiles.TileHalfTurnLRot

/-! # Gluing and half-turn transport for an opposite comparison

A common unexceptional site fixes the constants on the pieces of an
L-correction.  A common half-turn transports a comparison between two pairs
of placed pieces without using an odometer on the glued child.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppFamK0Glue

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue

/-- Compare a respected decomposition with a piece by comparing each of its
nonexceptional subpieces at a common site. -/
theorem compare_of_respects (L : PartialOdometer) (ps : List Piece) (Q : Piece)
    (hR : RespectsPieces L ps) (hcover : PiecesCovered ps) (z : Site)
    (hpieces : ∀ p ∈ ps, ∀ x ∈ p.placed, x ∉ p.exc → x ∈ Q.placed → x ∉ Q.exc →
      z ∈ p.placed ∧ z ∉ p.exc ∧ pieceVal p x - pieceVal Q x = pieceVal p z - pieceVal Q z) :
    ∃ c : ℤ, ∀ x ∈ L.dom, x ∈ Q.placed → x ∉ Q.exc → L.val x - pieceVal Q x = c := by
  refine ⟨L.val z - pieceVal Q z, ?_⟩
  intro x hx hQx hQxe
  have hx' : x ∈ pieceUnion ps := by rwa [← hR.1]
  obtain ⟨i, p, hp, hxp, hxpe⟩ := hcover x hx'
  have hp' : p ∈ ps := List.mem_of_getElem? hp
  obtain ⟨hzp, hzpe, hpq⟩ := hpieces p hp' x hxp hxpe hQx hQxe
  obtain ⟨b, hb⟩ := hR.2 p hp'
  have h1 := hb x hxp hxpe
  have h2 := hb z hzp hzpe
  change L.val x = pieceVal p x + b at h1
  change L.val z = pieceVal p z + b at h2
  linarith

/-- Two comparisons transported through the same physical half-turn give a
comparison of the original pieces. -/
theorem compare_of_halfturn (P Q P' Q' : Piece) (C E : Site)
    (hP : ∃ M : ℤ, ∀ x ∈ P.placed, x ∉ P.exc →
      C - x ∈ P'.placed ∧ C - x ∉ P'.exc ∧
        2 * (pieceVal P' (C - x) - pieceVal P x) = dotS (-(2 : ℤ) • E) x + M)
    (hQ : ∃ M : ℤ, ∀ x ∈ Q.placed, x ∉ Q.exc →
      C - x ∈ Q'.placed ∧ C - x ∉ Q'.exc ∧
        2 * (pieceVal Q' (C - x) - pieceVal Q x) = dotS (-(2 : ℤ) • E) x + M)
    (hplus : ∃ c : ℤ, ∀ x ∈ P'.placed, x ∈ Q'.placed → x ∉ P'.exc → x ∉ Q'.exc →
      pieceVal P' x - pieceVal Q' x = c) :
    ∃ c : ℤ, ∀ x ∈ P.placed, x ∈ Q.placed → x ∉ P.exc → x ∉ Q.exc →
      pieceVal P x - pieceVal Q x = c := by
  classical
  by_cases h : ∃ x, x ∈ P.placed ∧ x ∈ Q.placed ∧ x ∉ P.exc ∧ x ∉ Q.exc
  · obtain ⟨z, hzP, hzQ, hzPe, hzQe⟩ := h
    obtain ⟨MP, hP⟩ := hP
    obtain ⟨MQ, hQ⟩ := hQ
    obtain ⟨c, hc⟩ := hplus
    obtain ⟨hzP', hzPe', hzPv⟩ := hP z hzP hzPe
    obtain ⟨hzQ', hzQe', hzQv⟩ := hQ z hzQ hzQe
    have hz := hc (C - z) hzP' hzQ' hzPe' hzQe'
    refine ⟨pieceVal P z - pieceVal Q z, ?_⟩
    intro x hxP hxQ hxPe hxQe
    obtain ⟨hxP', hxPe', hxPv⟩ := hP x hxP hxPe
    obtain ⟨hxQ', hxQe', hxQv⟩ := hQ x hxQ hxQe
    have hx := hc (C - x) hxP' hxQ' hxPe' hxQe'
    linarith
  · refine ⟨0, ?_⟩
    intro x hxP hxQ hxPe hxQe
    exact False.elim (h ⟨x, hxP, hxQ, hxPe, hxQe⟩)


/-- Transport indexed compatibility through two piecewise half-turns. -/
theorem pairCompat_of_halfturn (ps : List Piece) (i j i' j' : ℕ) (P Q P' Q' : Piece) (C E : Site)
    (hP : ps[i]? = some P) (hQ : ps[j]? = some Q)
    (hP' : ps[i']? = some P') (hQ' : ps[j']? = some Q')
    (hrotP : ∃ M : ℤ, ∀ x ∈ P.placed, x ∉ P.exc →
      C - x ∈ P'.placed ∧ C - x ∉ P'.exc ∧
        2 * (pieceVal P' (C - x) - pieceVal P x) = dotS (-(2 : ℤ) • E) x + M)
    (hrotQ : ∃ M : ℤ, ∀ x ∈ Q.placed, x ∉ Q.exc →
      C - x ∈ Q'.placed ∧ C - x ∉ Q'.exc ∧
        2 * (pieceVal Q' (C - x) - pieceVal Q x) = dotS (-(2 : ℤ) • E) x + M)
    (hplus : TileCompatInputs.PairCompat ps i' j') : TileCompatInputs.PairCompat ps i j := by
  intro p q hp hq
  rw [hP, Option.some.injEq] at hp
  rw [hQ, Option.some.injEq] at hq
  subst hp hq
  exact compare_of_halfturn P Q P' Q' C E hrotP hrotQ (hplus P' Q' hP' hQ')

end FLatticePaper.Tiles.CorrectedLQOppFamK0Glue
