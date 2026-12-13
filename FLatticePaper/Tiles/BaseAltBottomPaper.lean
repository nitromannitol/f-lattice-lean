import FLatticePaper.Tiles.LSidesBaseFacts
import FLatticePaper.Tiles.BaseAltEmpty
import FLatticePaper.Tiles.BaseAltThree
import FLatticePaper.Tiles.BaseAltTwo
import FLatticePaper.Tiles.BaseHpStair
import FLatticePaper.Tiles.BaseHpNearEven
import FLatticePaper.Tiles.AltItem3
import FLatticePaper.Tiles.SwapBaseInputAssembly

/-! # The base fact `BaseAltBottomInput`

At a base word `u` the forward horizontal string of `hWordOf u true` at the origin lies in the even alternate tile of `u`.
At `[]`, `3^k` and `2^k` the forward word is `stairH 0`, `stairH k` and `nlaWord k`, and the respects clauses of the alternate
base odometers (`altStair_respectsPartialHAt`, `nla_respectsPartialH`) place the tiles of that string inside
`paperStairAltTile` (resp. `paperNearLadderAltTile`). The membership in the even alternate tile is the `evenE_mem`, `evenT_mem`,
`evenW_mem` of the base files. The shift of `2^k` to the anchor `(0,0)` is `AltItem3.mem_placedSites_map`. -/

namespace FLatticePaper.Tiles.BaseAltBottomPaper

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.Standard

/-- The placed sites of the forward string at `c` of a partial family lie in its tile. -/
theorem fwd_mem {T : Set GInt} {w : BinaryWord} {c c' : GInt} (h : InsideTile T (hPartialTiles w c c'))
    {x : GInt} (hx : x ∈ placedSites (hStringAt w c)) : x ∈ T := by
  refine h x ?_
  unfold placedSites at hx ⊢
  unfold hPartialTiles
  rw [List.flatMap_append]
  exact List.mem_append_left _ hx

/-- The empty word: the forward string is `stairH 0 = q p`, and the tile is `paperStairAltTile 3`. -/
theorem empty_case (x : GInt) (hx : x ∈ placedSites (hStringAt (hWordOf ([] : Word) true) 0)) :
    x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles ([] : Word) := by
  have hw : hWordOf ([] : Word) true = stairH 0 := by decide
  rw [hw] at hx
  obtain ⟨c', hIn, -, -⟩ := altStair_respectsPartialHAt 0
  have e3 : (2 * ((0 : ℕ) : ℤ) + 3) = 3 := by norm_num
  rw [e3] at hIn
  exact (BaseAltEmpty.evenE_mem x).mpr (fwd_mem hIn hx)

/-- The word `3^k` (`k ≥ 1`): the forward string is `stairH k`, and the tile is `paperStairAltTile (2k+3)`. -/
theorem three_case (k : ℕ) (hk : 1 ≤ k) (x : GInt)
    (hx : x ∈ placedSites (hStringAt (hWordOf (List.replicate k Digit.three) true) 0)) :
    x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.three) := by
  have hw : hWordOf (List.replicate k Digit.three) true = stairH k := BaseHpStair.hWordOf_three_true k
  rw [hw] at hx
  obtain ⟨c', hIn, -, -⟩ := altStair_respectsPartialHAt k
  exact (BaseAltThree.evenT_mem k hk x).mpr (fwd_mem hIn hx)

/-- The word `2^k` (`k ≥ 1`): the forward string is `nlaWord k` at the anchor `(0,1)`, translated by `(0,-1)` to the origin;
the tile is `paperNearLadderAltTile (2k+2)`, translated by `(0,-1)` in `evenW`. -/
theorem two_case (k : ℕ) (hk : 1 ≤ k) (x : GInt)
    (hx : x ∈ placedSites (hStringAt (hWordOf (List.replicate k Digit.two) true) 0)) :
    x ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (List.replicate k Digit.two) := by
  have hw : hWordOf (List.replicate k Digit.two) true = nlaWord k := BaseHpNearEven.hWordOf_two_true k
  rw [hw] at hx
  obtain ⟨c, hLL, c', hIn, -, -⟩ := nla_respectsPartialH k hk
  have hc : c = ((0 : ℤ), (1 : ℤ)) := AltRotStep.isLowerLeftPt_unique hLL (nla_lowerLeft k hk)
  subst hc
  have hsh : (hStringAt (nlaWord k) 0).map (fun p => (p.1, p.2 + ((0 : ℤ), (1 : ℤ))))
      = hStringAt (nlaWord k) ((0 : ℤ), (1 : ℤ)) := by
    have h := FLatticePaper.Tiles.GlueChain.hStringAt_shift (nlaWord k) 0 ((0 : ℤ), (1 : ℤ))
    rwa [zero_add] at h
  have hx' : x + ((0 : ℤ), (1 : ℤ)) ∈ placedSites (hStringAt (nlaWord k) ((0 : ℤ), (1 : ℤ))) := by
    rw [← hsh]
    apply (AltItem3.mem_placedSites_map _ _ _).mpr
    rw [add_sub_cancel_right]
    exact hx
  exact (BaseAltTwo.evenW_mem k hk x).mpr (fwd_mem hIn hx')

/-- **`BaseAltBottomInput`**: at a base word the forward horizontal string at the origin lies in the even alternate tile. -/
theorem baseAltBottomInput : LSidesBaseFacts.BaseAltBottomInput := by
  unfold LSidesBaseFacts.BaseAltBottomInput
  intro u hu x hx
  rcases SwapBaseInputAssembly.base_cases hu with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
  · subst h
    exact empty_case x hx
  · subst h
    exact three_case k hk x hx
  · subst h
    exact two_case k hk x hx

end FLatticePaper.Tiles.BaseAltBottomPaper
