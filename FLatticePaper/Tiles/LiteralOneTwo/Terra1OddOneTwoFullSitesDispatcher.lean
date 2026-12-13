import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP0Q0Sites
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP0Q1Sites
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP0Q2Sites
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP0Q3Sites
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP1Q0Sites
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP1Q1Sites
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP1Q2Sites
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoP1Q3Sites

set_option maxRecDepth 8192
namespace FLatticePaper.Tiles.Terra1OddOneTwoFullSitesDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak SiteStrings SiteInduction ChildGlue MixedOverlapStrings

abbrev node : Word := [Digit.one, Digit.two]
abbrev a (i : Fin 2) : Site := (oddP node).getD i.val 0
abbrev b (j : Fin 4) : Site := (oddQ node).getD j.val 0

def selectedSites (i : Fin 2) (j : Fin 4) : Set Site :=
  match i.val, j.val with
  | 0, 0 => shiftS (oddStr [Digit.one] 3) (a i) ∩ shiftS (evenStr [] 1) (b j)
  | 0, 2 | 0, 3 => shiftS (oddStr [Digit.one] 2) (a i) ∩ shiftS (evenStr [] 0) (b j)
  | 1, 0 | 1, 1 => shiftS (oddStr [Digit.one] 0) (a i) ∩ shiftS (evenStr [] 2) (b j)
  | 1, 3 => shiftS (oddStr [Digit.one] 1) (a i) ∩ shiftS (evenStr [] 3) (b j)
  | _, _ => ∅

/-- Exact full site intersection for every actual indexed mixed pair. -/
theorem full_sites (i : Fin 2) (j : Fin 4) :
    shiftS (tOddSet [Digit.one]) (a i) ∩ shiftS (tEvenSet []) (b j) = selectedSites i j := by
  fin_cases i <;> fin_cases j
  · exact Terra1OddOneTwoP0Q0Sites.full_sites
  · exact Terra1OddOneTwoP0Q1Sites.full_sites
  · exact Terra1OddOneTwoP0Q2Sites.full_sites
  · exact Terra1OddOneTwoP0Q3Sites.full_sites
  · exact Terra1OddOneTwoP1Q0Sites.full_sites
  · exact Terra1OddOneTwoP1Q1Sites.full_sites
  · exact Terra1OddOneTwoP1Q2Sites.full_sites
  · exact Terra1OddOneTwoP1Q3Sites.full_sites
end FLatticePaper.Tiles.Terra1OddOneTwoFullSitesDispatcher
