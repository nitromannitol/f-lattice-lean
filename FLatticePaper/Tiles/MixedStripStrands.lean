import FLatticePaper.Tiles.MixedCompatGeneral

/-! # The strips of the mixed contacts lie in the strands of the stacked strings

`MixedCompatGeneral.sides` places every common site of a mixed pair of copies in the grade strip of one side of the odd
parent and of the opposite side of the even parent (`OS`, `ES`). Here the strip on the side `stringSide k` is shown to lie in
the strand `k` of the tile (`MixedOverlapStrings.strPart`): the forward horizontal string (`k = 0`), its half-turn (`k = 2`),
the reversed vertical string (`k = 1`) and its half-turn (`k = 3`). -/

namespace FLatticePaper.Tiles.MixedStripStrands

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak MixedOverlapStrings MixedCompatEdges
open MixedCompatGeneral

/-- The half-turn of the odd standard tile. -/
theorem halfTurn_odd (u : Word) (y : Site) :
    halfTurn (oddTile u) y = XO u + texV2 (fracOdd u) + ((1,-1) : Site) - y := by
  simp only [halfTurn, SiteHullOdd.centre_odd, curO, XO, fracOdd, texV1Odd, texV2, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by ring, by ring⟩

/-- The half-turn of the even standard tile. -/
theorem halfTurn_even (v : Word) (y : Site) :
    halfTurn (evenTile v) y = XE v + texV2 (fracEven v) + ((1,-1) : Site) - y := by
  simp only [halfTurn, SiteHullEven.centre_even, curE, XE, fracEven, texV1Even, texV2, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by ring, by ring⟩

private theorem part0_odd (u : Word) :
    strPart (oddTile u) (hWordOf u false) (vWordOf u false) 0 = stringSites false false (hWordOf u false) := by
  simp [strPart, SiteLowLeft.lowLeft_oddTile]

private theorem part2_odd (u : Word) :
    strPart (oddTile u) (hWordOf u false) (vWordOf u false) 2 =
      (stringSites false false (hWordOf u false)).map (halfTurn (oddTile u)) := by
  simp [strPart, SiteLowLeft.lowLeft_oddTile]

private theorem part0_even (v : Word) :
    strPart (evenTile v) (hWordOf v true) (vWordOf v true) 0 = stringSites false false (hWordOf v true) := by
  simp [strPart, SiteLowLeft.lowLeft_evenTile]

private theorem part2_even (v : Word) :
    strPart (evenTile v) (hWordOf v true) (vWordOf v true) 2 =
      (stringSites false false (hWordOf v true)).map (halfTurn (evenTile v)) := by
  simp [strPart, SiteLowLeft.lowLeft_evenTile]

/-- The strip of the positive horizontal side of the odd tile lies in its forward horizontal string. -/
theorem strand0_odd (u : Word) (z : Site) (h : OS u .hPlus z) : z ∈ oddStr u 0 := by
  obtain ⟨hz,hg⟩ := h
  show z ∈ strPart (oddTile u) (hWordOf u false) (vWordOf u false) 0
  rw [part0_odd]
  exact MixedGradeValues.odd_strip_mem u z hz hg

/-- The strip of the negative horizontal side of the odd tile lies in the half-turn of its forward horizontal string. -/
theorem strand2_odd (u : Word) (z : Site) (h : OS u .hMinus z) : z ∈ oddStr u 2 := by
  obtain ⟨hz,hg⟩ := h
  show z ∈ strPart (oddTile u) (hWordOf u false) (vWordOf u false) 2
  rw [part2_odd]
  exact List.mem_map.2 ⟨_,MixedGradeValues.odd_strip_mem u _ hz hg,by rw [halfTurn_odd]; abel⟩

/-- The strip of the positive horizontal side of the even tile lies in its forward horizontal string. -/
theorem strand0_even (v : Word) (z : Site) (h : ES v .hPlus z) : z ∈ evenStr v 0 := by
  obtain ⟨hz,hg⟩ := h
  show z ∈ strPart (evenTile v) (hWordOf v true) (vWordOf v true) 0
  rw [part0_even]
  exact MixedGradeValues.even_strip_mem v z hz hg

/-- The strip of the negative horizontal side of the even tile lies in the half-turn of its forward horizontal string. -/
theorem strand2_even (v : Word) (z : Site) (h : ES v .hMinus z) : z ∈ evenStr v 2 := by
  obtain ⟨hz,hg⟩ := h
  show z ∈ strPart (evenTile v) (hWordOf v true) (vWordOf v true) 2
  rw [part2_even]
  exact List.mem_map.2 ⟨_,MixedGradeValues.even_strip_mem v _ hz hg,by rw [halfTurn_even]; abel⟩

end FLatticePaper.Tiles.MixedStripStrands
