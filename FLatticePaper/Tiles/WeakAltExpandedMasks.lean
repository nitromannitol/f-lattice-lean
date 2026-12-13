import FLatticePaper.Tiles.WeakAltExpandedGrade
import FLatticePaper.Tiles.WeakAltPartialPairBridge
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.CorrectedCellRotation

/-! Expanded masks for marked alternate copies. -/

namespace FLatticePaper.Tiles.WeakAltExpandedMasks

open FLatticePaper.Farey FLatticePaper.Construction
open Standard (swapW)
open StandardClause (fracEven fracOdd)
open SiteStrings SiteInduction
open JointFamily JointInduction JointFamilyPaper
open SurgicalWeak (regsAt)
open WeakAltExpandedGrade WeakAltPartialPairBridge

/-- The image of the rotated standard odd parent's horizontal marks on the
right of the even register. -/
def rightMarks (u : Word) : Set Site :=
  {z | ∃ x ∈ placedSites (hStringAt (hWordOf (swapW u) false) 0),
    z = mulI x + texV1Even (fracEven u) - (0, 1)}

/-- The image of those marks on the left, by the even parent's half-turn. -/
def leftMarks (u : Word) : Set Site :=
  {z | ∃ x ∈ placedSites (hStringAt (hWordOf (swapW u) false) 0),
    z = ((fracEven u).num + 1 - (fracEven u).den + x.2,
      (fracEven u).num + (fracEven u).den - x.1)}

/-- The left and right expanded sides are reflected about the actual centre. -/
theorem left_marks_reflection (w u : Word) (hu : (regsAt w).2 = some u) (z : Site) :
    centre w - z ∈ leftMarks u ↔ z ∈ rightMarks u := by
  have hq := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hcoord (x : Site) :
      centre w - (mulI x + texV1Even (fracEven u) - (0,1)) =
        ((fracEven u).num + 1 - (fracEven u).den + x.2,
          (fracEven u).num + (fracEven u).den - x.1) := by
    simp [centre, hq, texV1Even, texV2, mulI]
    constructor <;> ring
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, ?_⟩
    rw [← hcoord x] at he
    have he' := congrArg (fun y => centre w - y) he
    simpa using he'
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hcoord x⟩

/-- The expanded left marks obey the scalar bound in the actual even
register frame. -/
theorem left_marks_grade (w u : Word) (hu : (regsAt w).2 = some u) (z : Site)
    (hz : z ∈ leftMarks u) :
    sCo (parentsAt w).even z ≤ max (5 * (parentsAt w).even.den - (parentsAt w).even.num)
      (3 * (parentsAt w).even.den + 3 * (parentsAt w).even.num) - 2 := by
  have hq := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hrot : curO (swapW u) = (fracEven u).rotate := (SeamSymm.current_swap u).2
  obtain ⟨x, hx, rfl⟩ := hz
  rw [hq]
  have ht := odd_horizontal_lower (swapW u) x hx
  rw [hrot] at ht
  exact expanded_left_grade (fracEven u) x (parentsAt_valid u).current_even_parity ht

/-- The expanded vertical marks and the horizontal marks required at kept
index zero. The opposite is obtained by the centre of the parent. -/
def expandedFirstMask (w u : Word) : Set Site :=
  {x | x ∈ placedSites (hStringAt (hWordOf u true) 0) ∨
    if phase w = 1 then x ∈ rightMarks u else x ∈ leftMarks u}

end FLatticePaper.Tiles.WeakAltExpandedMasks
