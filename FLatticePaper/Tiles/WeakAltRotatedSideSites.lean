import FLatticePaper.Tiles.ReflectedCoverConverse
import FLatticePaper.Tiles.StdCornerAnchors
import FLatticePaper.Tiles.VerticalRevBridge

/-! # Rotated sites of the selected standard strings

The vertical strings of a rotated odd register use the letter-swapped horizontal word of the original even register. -/

namespace FLatticePaper.Tiles.WeakAltRotatedSideSites

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (swapW oddTile evenTile)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf halfTurnCentre)

/-- The rotation chart from the swapped odd standard tile to the even standard tile. -/
def registerTurn (u : Word) (x : Site) : Site :=
  mulI x + texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))

/-- The actual reversed vertical word is the reversed letter-swapped even horizontal word. -/
theorem reverse_vertical_word (u : Word) :
    (vWordOf (swapW u) false).reverse = ((hWordOf u true).map swapLetter).reverse := by
  simp [vWordOf, hWordOf, StandardHalfTurn.swapW_swapW]

/-- The horizontal word determines the position of the rotation chart. -/
theorem registerTurn_eq_lastPos (u : Word) (x : Site) :
    registerTurn u x = mulI x + lastPosOf (hStringAt (hWordOf u true) 0) + ((1 : ℤ), (0 : ℤ)) := by
  change registerTurn u x = mulI x + lastPosOf (hStringAt (hWordOf u true) (0, 0)) + ((1 : ℤ), (0 : ℤ))
  rw [StdCornerAnchors.stdAnchorX_even]
  unfold registerTurn
  abel

/-- The exact finite-word covering statement needed for the first rotated-side containment. -/
def ReverseVerticalWordCover (h : BinaryWord) : Prop :=
  ∀ x ∈ placedSites (vRevStringAt ((h.map swapLetter).reverse) 0),
    mulI x + lastPosOf (hStringAt h 0) + ((1 : ℤ), (0 : ℤ)) ∈ placedSites (hStringAt h 0)

/-- The word-level cover gives the first containment for the actual standard register. -/
theorem reverse_vertical_of_word_cover (u : Word)
    (hcover : ReverseVerticalWordCover (hWordOf u true)) :
    ∀ x ∈ placedSites (vRevStringAt (vWordOf (swapW u) false).reverse 0),
      registerTurn u x ∈ placedSites (hStringAt (hWordOf u true) 0) := by
  intro x hx
  rw [reverse_vertical_word] at hx
  rw [registerTurn_eq_lastPos]
  exact hcover x hx

/-- A rotated vertical square lies in the horizontal `p` tile. -/
theorem turn_square_in_p (x : Site) (hx : x ∈ tileShape ZTile.one) :
    mulI x + ((1 : ℤ), (0 : ℤ)) ∈ tileShape ZTile.zero := by
  simp only [tileShape, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num [mulI, tileShape]

/-- A rotated vertical `p` tile is covered by the current horizontal `q` tile and its successor. -/
theorem turn_p_in_q_or_successor (a : Letter) (x : Site) (hx : x ∈ tileShape ZTile.zero) :
    mulI x + ((2 : ℤ), (0 : ℤ)) ∈ tileShape ZTile.one ∨
      mulI x + ((2 : ℤ), (0 : ℤ)) - hOffset a ∈ tileShape (HBottom.zTileOf (some Letter.q) a) := by
  simp only [tileShape, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases a <;> norm_num [mulI, hOffset, HBottom.zTileOf, tileShape, ← Prod.mk_zero_zero]
  all_goals exact Or.inl rfl

/-- The reversed-complement cursor sends a vertical site to the corresponding horizontal cursor. -/
theorem rotated_cursor (L Q k j Bk Bk1 Qj Qj1 : ℤ) (b : Site)
    (hj : k + j + 1 = L) (hBk : Bk = k - Q + Qj1) (hBk1 : Bk1 = k + 1 - Q + Qj) :
    mulI ((-k + Bk + b.1, k + Bk1 + b.2 - 1) : Site) +
        ((2 * L - Q, Q) : Site) - ((0 : ℤ), (1 : ℤ)) =
      ((2 * j + 1 - Qj1, Qj1 - 1) : Site) + ((1 + (Qj1 - Qj) - b.2, b.1) : Site) := by
  ext <;> simp [mulI] <;> linarith

/-- A horizontal `q` in a word ending in `p` has a successor. -/
theorem q_has_successor (h : BinaryWord) (hlast : h.getLast? = some Letter.p)
    (j : ℕ) (hj : j < h.length) (hq : h.getD j Letter.p = Letter.q) : j + 1 < h.length := by
  by_contra hn
  have he : j = h.length - 1 := by omega
  have hp := getD_last_of_getLast? hlast
  rw [he, hp] at hq
  cases hq

/-- Every `q` of an even standard horizontal word has a successor. -/
theorem even_horizontal_q_has_successor (u : Word) (j : ℕ)
    (hj : j < (hWordOf u true).length) (hq : (hWordOf u true).getD j Letter.p = Letter.q) :
    j + 1 < (hWordOf u true).length :=
  q_has_successor _ (hWordOf_head_last u true).2 j hj hq

/-- The centres of the standard registers agree under the quarter-turn chart. -/
theorem registerTurn_centres (u : Word) :
    halfTurnCentre (evenTile u) = mulI (halfTurnCentre (oddTile (swapW u))) +
      (texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))) +
      (texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))) := by
  have hpar : ((fracEven u).num + (fracEven u).den) % 2 = 0 :=
    (parentsAt_valid u).current_even_parity
  have hrot : fracOdd (swapW u) = (fracEven u).rotate := by
    change (parentsAt (swapW u)).current .odd = ((parentsAt u).current .even).rotate
    rw [Standard.parentsAt_swapW]
    exact ((parentsAt_valid u).rotate_current_even).symm
  rw [StdHalfTurnCentre.stdCentre_even, StdHalfTurnCentre.stdCentre_odd, hrot, Fraction.rotate_of_even hpar]
  ext <;> simp [texV1Even, texV1Odd, texV2, mulI] <;> omega

/-- Rotation conjugates the two standard half-turns. -/
theorem registerTurn_halfTurn (u : Word) (x : Site) :
    registerTurn u (halfTurnCentre (oddTile (swapW u)) - x) =
      halfTurnCentre (evenTile u) - registerTurn u x := by
  rw [registerTurn_centres]
  unfold registerTurn
  ext <;> simp [mulI] <;> ring

/-- The first containment implies the second one by the actual half-turns of the two marked strings. -/
theorem forward_vertical_of_reverse_vertical (u : Word)
    (hfirst : ∀ x ∈ placedSites (vRevStringAt (vWordOf (swapW u) false).reverse 0),
      registerTurn u x ∈ placedSites (hStringAt (hWordOf u true) 0)) :
    ∀ x ∈ placedSites (vStringAt (vWordOf (swapW u) false)
      (lastPosOf (hStringAt (hWordOf (swapW u) false) 0))),
      registerTurn u x ∈ placedSites (hRevStringAt (hWordOf u true).reverse
        (lastPosOf (vRevStringAt (vWordOf u true).reverse 0))) := by
  intro x hx
  have hx' := (ReflectedCoverConverse.vFwd_halfTurn_odd (swapW u) x).1 hx
  have h := hfirst (halfTurnCentre (oddTile (swapW u)) - x) hx'
  rw [registerTurn_halfTurn] at h
  exact (ReflectedCoverConverse.hRev_halfTurn_even u (registerTurn u x)).2 h

/-- The same word-level covering statement implies the second containment. -/
theorem forward_vertical_of_word_cover (u : Word)
    (hcover : ReverseVerticalWordCover (hWordOf u true)) :
    ∀ x ∈ placedSites (vStringAt (vWordOf (swapW u) false)
      (lastPosOf (hStringAt (hWordOf (swapW u) false) 0))),
      registerTurn u x ∈ placedSites (hRevStringAt (hWordOf u true).reverse
        (lastPosOf (vRevStringAt (vWordOf u true).reverse 0))) :=
  forward_vertical_of_reverse_vertical u (reverse_vertical_of_word_cover u hcover)

/-- The first rotated-side containment for the standard register of the word `2`. -/
theorem reverse_vertical_two :
    ∀ x ∈ placedSites (vRevStringAt (vWordOf (swapW [Digit.two]) false).reverse 0),
      registerTurn [Digit.two] x ∈ placedSites (hStringAt (hWordOf [Digit.two] true) 0) := by
  have h : (placedSites (vRevStringAt (vWordOf (swapW [Digit.two]) false).reverse 0)).all
      (fun x => decide (registerTurn [Digit.two] x ∈ placedSites (hStringAt (hWordOf [Digit.two] true) 0))) = true := by
    decide
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- The reflected side containment for the standard register of the word `2`. -/
theorem forward_vertical_two :
    ∀ x ∈ placedSites (vStringAt (vWordOf (swapW [Digit.two]) false)
      (lastPosOf (hStringAt (hWordOf (swapW [Digit.two]) false) 0))),
      registerTurn [Digit.two] x ∈ placedSites (hRevStringAt (hWordOf [Digit.two] true).reverse
        (lastPosOf (vRevStringAt (vWordOf [Digit.two] true).reverse 0))) :=
  forward_vertical_of_reverse_vertical [Digit.two] reverse_vertical_two

end FLatticePaper.Tiles.WeakAltRotatedSideSites
