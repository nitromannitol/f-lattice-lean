import FLatticePaper.Tiles.LOppFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `+` at a `1` exit: a piece and the opposite
full copy against the faces of the sub-copy (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LOppTestsPlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LOppFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r true prev (decide (orientation true prev ≠ 1)) true i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r true prev (decide (orientation true prev ≠ 1)) true i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r true sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 6, (shape r true prev (decide (orientation true prev ≠ 1)) true i.val).lattice r (orientation true prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 6) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 6) (j : Fin 4) : ((shape r true prev (decide (orientation true prev ≠ 1)) true i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  have s := h.regular.run
  have m := h.regular.scale
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,LSlotFrame.shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [shape,LSlotFrame.shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

set_option hygiene false in
local macro "close_case" : tactic =>
  `(tactic| (all_goals first | omega | (rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;> rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;> omega)))

private theorem fact0 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact5 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact6 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact7 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact8 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact9 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact10 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact11 {r : Register} (b0 : Yes r 1 false 0 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact12 {r : Register} (b0 : Yes r 1 false 0 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact13 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact14 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact15 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact16 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact18 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    r.M < r.S + r.X ∨ r.S + r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact20 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X - (-r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact21 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact22 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact23 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact24 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 2) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact30 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X ≤ 4 + (-r.S + r.M) := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - (r.M + -1) + 2 * r.n < 1 + (2 * r.S - r.M) ∨ r.X - r.T + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact34 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact35 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact36 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact37 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact38 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact39 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact40 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact41 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact42 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact43 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact44 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact45 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact46 {r : Register} (b0 : Frame r 1 false 1) :
    r.M < r.S + r.X ∨ r.S + r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact47 {r : Register} (b0 : Frame r 1 false 1) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 0 0

private theorem fact48 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 5

private theorem fact49 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 6

private theorem fact50 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact51 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact52 {r : Register} (b0 : Yes r 1 false 1 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact53 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact54 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact55 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact57 {r : Register} (b0 : Frame r 1 false 1) :
    r.M < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < r.M ∨ r.X - (-r.S + r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (-r.S + r.M) + r.d := by
  normalize_fact gap b0 0 1 0 0 0

private theorem fact58 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X - (-r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact59 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact60 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact61 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact62 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact63 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact64 {r : Register} (b0 : Yes r 1 false 1 2) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact65 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact66 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact67 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X ≤ 4 + (-r.S + r.M) := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact69 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact70 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - (r.M + -1) + (r.d - r.n) < 2 * r.S - r.M ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact73 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X + r.S < 3 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X + r.S < 2 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact75 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X + r.S < 1 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact76 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact77 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact78 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact79 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact80 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact81 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact82 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact83 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact84 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact85 {r : Register} (b0 : Frame r 1 false 2) :
    r.M < r.S + r.X ∨ r.S + r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact86 {r : Register} (b0 : Frame r 1 false 2) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 0 0

private theorem fact87 {r : Register} (b0 : No r 1 false 2 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 5

private theorem fact88 {r : Register} (b0 : No r 1 false 2 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 6

private theorem fact89 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact90 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact91 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact92 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact93 {r : Register} (b0 : Yes r 1 false 2 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact94 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact95 {r : Register} (b0 : No r 1 false 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact97 {r : Register} (b0 : Frame r 1 false 2) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact98 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X - (-r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact99 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact100 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact101 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact102 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact103 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact104 {r : Register} (b0 : Yes r 1 false 2 2) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact105 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact106 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact107 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact108 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X ≤ 4 + (-r.S + r.M) := by
  normalize_fact b0 0

private theorem fact109 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact110 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact111 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact112 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact113 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact114 {r : Register} (b0 : No r 1 true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact115 {r : Register} (b0 : No r 1 true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact116 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact117 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact118 {r : Register} (b0 : Yes r 1 true 0 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact119 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact120 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact121 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact122 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact123 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact124 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact125 {r : Register} (b0 : No r 1 true 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact126 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact127 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact128 {r : Register} (b0 : Frame r 1 true 0) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact129 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact130 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact131 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact132 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T - r.M < r.X - (-r.S + r.M) + r.n ∨ 0 < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact133 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact134 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X + r.S + r.n < 1 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact135 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact136 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact137 {r : Register} (b0 : Yes r 1 true 0 2) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact138 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact139 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact140 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact141 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact142 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact143 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact144 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact145 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact146 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact147 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact148 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact149 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact150 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact151 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact152 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact153 {r : Register} (b0 : No r 1 true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact154 {r : Register} (b0 : No r 1 true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact155 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact156 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact157 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact158 {r : Register} (b0 : Yes r 1 true 1 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact159 {r : Register} (b0 : Yes r 1 true 1 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact160 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact161 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact162 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact163 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact164 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact165 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact166 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact167 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T - r.M < r.X - (-r.S + r.M) + r.n ∨ 0 < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact168 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact169 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X + r.S + r.n < 4 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact170 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X + r.S + r.n < 3 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact171 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X + r.S + r.n < 2 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact172 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X + r.S + r.n < 1 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact173 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact174 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact175 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact176 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact177 {r : Register} (b0 : Yes r 1 true 1 2) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact178 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact179 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact180 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact181 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact182 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact183 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y - (r.M + -1) < 3 + (2 * r.S - r.M) ∨ 3 * r.T + r.X ≤ r.T := by
  normalize_fact b0 1 2

private theorem fact184 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y - (r.M + -1) < 1 + (2 * r.S - r.M) ∨ r.X ≤ 0 := by
  normalize_fact b0 1 4

private theorem fact185 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact186 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact187 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact188 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact189 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact190 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact191 {r : Register} (b0 : No r 1 true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact192 {r : Register} (b0 : No r 1 true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact193 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - (-r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact194 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact195 {r : Register} (b0 : Yes r 1 true 2 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact196 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact197 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.X + r.S + r.n := by
  normalize_fact b0 2 0

private theorem fact198 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X + r.S + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact199 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact200 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact201 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact202 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact203 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact204 {r : Register} (b0 : Frame r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact205 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact206 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact207 {r : Register} (b0 : Frame r 1 true 2) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact208 {r : Register} (b0 : Frame r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact209 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.X - (-r.S + r.M) + r.n ∨ r.X - (-r.S + r.M) + r.n < 0 ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact210 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - (-r.S + r.M) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact211 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - (-r.S + r.M) + r.n < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.n + r.d + (r.M - r.Y) := by
  normalize_fact b0 6

private theorem fact212 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact213 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact214 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact215 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact216 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X + r.S + (r.d + -r.n) < r.S + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact217 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact218 {r : Register} (b0 : Yes r 1 true 2 2) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact219 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact220 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact221 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact222 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact223 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact224 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y - (r.M + -1) < 1 + (2 * r.S - r.M) ∨ r.X ≤ 0 := by
  normalize_fact b0 1 4

private theorem fact225 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact226 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact227 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact228 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact229 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact230 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact231 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact232 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact233 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact234 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact235 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact236 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M < 1 + (r.Y - 1 + 2 * r.n) ∨ r.Y - 1 + 2 * r.n - r.M < -1 ∨ r.X - r.T + (-r.d + -r.n) + r.T ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 0 1 (-1) 0 1

private theorem fact237 {r : Register} (b0 : Frame r (-1) false 0) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact238 {r : Register} (b0 : Frame r (-1) false 0) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.X - r.M < r.S + r.T - r.M + r.n ∨ r.Y - r.M + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - r.M + (r.d + r.n) - 1 := by
  normalize_fact gap b0 5 3 0 0 0

private theorem fact239 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact240 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact241 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact242 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact243 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact244 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact245 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact246 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact247 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact248 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact249 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact250 {r : Register} (b0 : Yes r (-1) false 0 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact251 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y - r.M + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact252 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact253 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact254 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact255 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact256 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact257 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact258 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact259 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact260 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact261 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact262 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact263 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact264 {r : Register} (b0 : Yes r (-1) false 0 2) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact265 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact266 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact267 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) - r.M < r.Y := by
  normalize_fact b0 6

private theorem fact268 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact269 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact270 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact271 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact272 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact273 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact274 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact275 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact276 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact277 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact278 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact279 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact280 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact281 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact282 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact283 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact284 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact285 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact286 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact287 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -2 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact288 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact289 {r : Register} (b0 : Yes r (-1) false 1 4) :
    0 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact290 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact291 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact292 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact293 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact294 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact295 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact296 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact297 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact298 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact299 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact300 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact301 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact302 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact303 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact304 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 1 2) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact306 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact307 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact308 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact309 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) - r.M < r.Y := by
  normalize_fact b0 6

private theorem fact310 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact311 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 + (2 * r.S - r.M) ∨ r.M - r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 1 3

private theorem fact312 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact313 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact314 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact315 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact316 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact317 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact318 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact319 {r : Register} (b0 : No r (-1) false 2 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact320 {r : Register} (b0 : No r (-1) false 2 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact321 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact322 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact323 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact324 {r : Register} (b0 : Yes r (-1) false 2 4) :
    0 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact325 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact326 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact327 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact328 {r : Register} (b0 : No r (-1) false 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact330 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact331 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact332 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact333 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact334 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact335 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact336 {r : Register} (b0 : Frame r (-1) false 2) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact337 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact338 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact339 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact340 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact341 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact342 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact343 {r : Register} (b0 : Yes r (-1) false 2 2) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact344 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact345 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact347 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) - r.M < r.Y := by
  normalize_fact b0 6

private theorem fact348 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 + (2 * r.S - r.M) ∨ r.M - r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 1 3

private theorem fact350 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact351 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact352 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact353 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact354 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact355 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact356 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact357 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact358 {r : Register} (b0 : Frame r (-1) true 0) :
    r.S < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact359 {r : Register} (b0 : Frame r (-1) true 0) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact360 {r : Register} (b0 : No r (-1) true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact361 {r : Register} (b0 : No r (-1) true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact362 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact363 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact364 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact365 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact366 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact367 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact368 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact369 {r : Register} (b0 : Yes r (-1) true 0 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact370 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact371 {r : Register} (b0 : Yes r (-1) true 0 4) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact372 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact373 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact374 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact375 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact376 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - r.M + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact377 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 6

private theorem fact378 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact379 {r : Register} (b0 : Frame r (-1) true 0) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact380 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact381 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T - r.M - (r.X - r.M + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < 1 - (r.Y - r.M + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact382 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact383 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact384 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact385 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ -(2 * r.T) := by
  normalize_fact b0 0 3

private theorem fact386 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact387 {r : Register} (b0 : Yes r (-1) true 0 2) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact388 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact389 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact390 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact391 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact392 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact393 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact394 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact395 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact396 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact397 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact398 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact399 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact400 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact401 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact402 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact403 {r : Register} (b0 : Frame r (-1) true 1) :
    r.S < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact404 {r : Register} (b0 : Frame r (-1) true 1) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact405 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact406 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact407 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact408 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact409 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact410 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact411 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact412 {r : Register} (b0 : Yes r (-1) true 1 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact413 {r : Register} (b0 : Yes r (-1) true 1 4) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact414 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - r.M + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact415 {r : Register} (b0 : No r (-1) true 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact416 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 6

private theorem fact417 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact418 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact419 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T - r.M - (r.X - r.M + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < 1 - (r.Y - r.M + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact420 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact421 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact422 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact423 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact424 {r : Register} (b0 : Yes r (-1) true 1 2) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact425 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact426 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact427 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact428 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact429 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y - (r.M - 1) < 1 + (2 * r.S - r.M) ∨ r.M ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact430 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact431 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact432 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact433 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact434 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact435 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact436 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact437 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact438 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact439 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact440 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact441 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact442 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact443 {r : Register} (b0 : Frame r (-1) true 2) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact444 {r : Register} (b0 : Frame r (-1) true 2) :
    r.S + r.T - r.M < r.X - r.M + (r.d + -r.n) ∨ r.X - r.M + (r.d + -r.n) < r.S + r.T - r.M ∨ r.Y - r.M + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y - r.M + 2 * r.d - 1 := by
  normalize_fact gap b0 5 3 0 0 0

private theorem fact445 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact446 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact447 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact448 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - r.T + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact451 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact452 {r : Register} (b0 : Yes r (-1) true 2 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact453 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact454 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact455 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact456 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - r.M + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact457 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact458 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact459 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - r.M + r.n < 0 ∨ 0 < r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact460 {r : Register} (b0 : Frame r (-1) true 2) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact461 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact462 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T - r.M < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact463 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact464 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact465 {r : Register} (b0 : Yes r (-1) true 2 2) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact466 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact467 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact468 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact469 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact470 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - r.M + r.n < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact471 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact472 {r : Register} (b0 : Yes r (-1) true 2 4) :
    0 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n; have f6 := fact6 n; have f7 := fact7 q; have f8 := fact8 q; have f9 := fact9 q
  have f10 := fact10 p; have f11 := fact11 p; have f12 := fact12 p; have f13 := fact13 p
  have f14 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact15 h
  have f4 := fact16 n; have f5 := fact7 q; have f6 := fact9 q; have f7 := fact10 p
  have f8 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) : False := by
  have f0 := fact17 h; have f1 := fact1 h; have f2 := fact18 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 n
  have f8 := fact7 q; have f9 := fact8 q; have f10 := fact9 q; have f11 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact15 h; have f5 := fact21 n; have f6 := fact7 q; have f7 := fact8 q
  have f8 := fact9 q; have f9 := fact11 p; have f10 := fact13 p; have f11 := fact14 p
  have f12 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact23 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact25 q; have f6 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact23 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact25 q; have f6 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact23 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact25 q; have f6 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact23 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact25 q; have f6 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) : False := by
  have f0 := fact0 h; have f1 := fact23 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact2 h; have f5 := fact24 h; have f6 := fact3 h; have f7 := fact5 n
  have f8 := fact26 q; have f9 := fact27 q; have f10 := fact28 q; have f11 := fact14 p
  have f12 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 5 1) : False := by
  have f0 := fact23 h; have f1 := fact1 h; have f2 := fact24 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact16 n; have f6 := fact29 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) : False := by
  have f0 := fact23 h; have f1 := fact1 h; have f2 := fact24 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact30 n; have f6 := fact29 q; have f7 := fact27 q
  have f8 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact0 h; have f1 := fact23 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact24 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact31 h; have f9 := fact21 n; have f10 := fact26 q; have f11 := fact32 q
  have f12 := fact27 q; have f13 := fact28 q; have f14 := fact14 p; have f15 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact23 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact33 q; have f6 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact23 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact33 q; have f6 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 5 2) : False := by
  have f0 := fact15 h; have f1 := fact34 h; have f2 := fact30 n; have f3 := fact33 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact23 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact33 q; have f6 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 0) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q p n
    · exact cell_p00_0_1 h q p n
    · exact cell_p00_0_2 h q p n
    · exact cell_p00_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q p
    · exact cell_p00_1_1 h q p
    · exact cell_p00_1_2 h q p
    · exact cell_p00_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q p n
    · exact cell_p00_2_1 h q n
    · exact cell_p00_2_2 h q p n
    · exact cell_p00_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q p
    · exact cell_p00_3_1 h q p
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) : False := by
  have f0 := fact35 h; have f1 := fact36 h; have f2 := fact37 h; have f3 := fact38 h
  have f4 := fact39 h; have f5 := fact40 h; have f6 := fact41 h; have f7 := fact42 h
  have f8 := fact43 h; have f9 := fact44 h; have f10 := fact45 h; have f11 := fact46 h
  have f12 := fact47 h; have f13 := fact48 n; have f14 := fact49 n; have f15 := fact50 q
  have f16 := fact51 q; have f17 := fact52 p; have f18 := fact53 p; have f19 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) : False := by
  have f0 := fact37 h; have f1 := fact38 h; have f2 := fact40 h; have f3 := fact41 h
  have f4 := fact42 h; have f5 := fact43 h; have f6 := fact44 h; have f7 := fact55 n
  have f8 := fact50 q; have f9 := fact56 q; have f10 := fact53 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact42 h; have f7 := fact43 h
  have f8 := fact44 h; have f9 := fact45 h; have f10 := fact57 h; have f11 := fact46 h
  have f12 := fact58 n; have f13 := fact50 q; have f14 := fact51 q; have f15 := fact52 p
  have f16 := fact59 p; have f17 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) : False := by
  have f0 := fact35 h; have f1 := fact36 h; have f2 := fact37 h; have f3 := fact38 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact42 h; have f7 := fact43 h
  have f8 := fact44 h; have f9 := fact60 n; have f10 := fact61 q; have f11 := fact50 q
  have f12 := fact52 p; have f13 := fact54 p; have f14 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact42 h; have f7 := fact63 q
  have f8 := fact54 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact42 h; have f7 := fact63 q
  have f8 := fact54 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact42 h; have f7 := fact63 q
  have f8 := fact54 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact42 h; have f7 := fact63 q
  have f8 := fact54 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact40 h
  have f4 := fact41 h; have f5 := fact42 h; have f6 := fact43 h; have f7 := fact48 n
  have f8 := fact64 q; have f9 := fact65 q; have f10 := fact66 q; have f11 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 5 1) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact41 h
  have f4 := fact42 h; have f5 := fact43 h; have f6 := fact55 n; have f7 := fact65 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact40 h
  have f4 := fact41 h; have f5 := fact42 h; have f6 := fact43 h; have f7 := fact67 n
  have f8 := fact65 q; have f9 := fact66 q; have f10 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) : False := by
  have f0 := fact35 h; have f1 := fact36 h; have f2 := fact69 h; have f3 := fact37 h
  have f4 := fact38 h; have f5 := fact39 h; have f6 := fact40 h; have f7 := fact41 h
  have f8 := fact42 h; have f9 := fact43 h; have f10 := fact70 n; have f11 := fact60 n
  have f12 := fact64 q; have f13 := fact71 q; have f14 := fact66 q; have f15 := fact72 q
  have f16 := fact54 p; have f17 := fact73 p; have f18 := fact74 p; have f19 := fact75 p
  have f20 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact41 h; have f5 := fact42 h; have f6 := fact76 q; have f7 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact41 h; have f5 := fact42 h; have f6 := fact76 q; have f7 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact41 h; have f5 := fact42 h; have f6 := fact76 q; have f7 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact35 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact41 h; have f5 := fact42 h; have f6 := fact76 q; have f7 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 1) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q p n
    · exact cell_p01_0_1 h q p n
    · exact cell_p01_0_2 h q p n
    · exact cell_p01_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q p
    · exact cell_p01_1_1 h q p
    · exact cell_p01_1_2 h q p
    · exact cell_p01_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q p n
    · exact cell_p01_2_1 h q n
    · exact cell_p01_2_2 h q p n
    · exact cell_p01_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q p
    · exact cell_p01_3_1 h q p
    · exact cell_p01_3_2 h q p
    · exact cell_p01_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact79 h; have f3 := fact80 h
  have f4 := fact81 h; have f5 := fact82 h; have f6 := fact83 h; have f7 := fact84 h
  have f8 := fact85 h; have f9 := fact86 h; have f10 := fact87 n; have f11 := fact88 n
  have f12 := fact89 q; have f13 := fact90 q; have f14 := fact91 q; have f15 := fact92 p
  have f16 := fact93 p; have f17 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) : False := by
  have f0 := fact78 h; have f1 := fact81 h; have f2 := fact83 h; have f3 := fact84 h
  have f4 := fact95 n; have f5 := fact89 q; have f6 := fact92 p; have f7 := fact96 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact79 h; have f3 := fact80 h
  have f4 := fact81 h; have f5 := fact82 h; have f6 := fact83 h; have f7 := fact97 h
  have f8 := fact84 h; have f9 := fact85 h; have f10 := fact98 n; have f11 := fact89 q
  have f12 := fact90 q; have f13 := fact93 p; have f14 := fact96 p; have f15 := fact99 p
  have f16 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact79 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact83 h; have f6 := fact84 h; have f7 := fact100 n
  have f8 := fact101 q; have f9 := fact89 q; have f10 := fact93 p; have f11 := fact94 p
  have f12 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact103 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact103 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact103 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact103 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact79 h; have f3 := fact80 h
  have f4 := fact81 h; have f5 := fact82 h; have f6 := fact83 h; have f7 := fact84 h
  have f8 := fact87 n; have f9 := fact104 q; have f10 := fact105 q; have f11 := fact106 q
  have f12 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 5 1) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact81 h; have f3 := fact82 h
  have f4 := fact83 h; have f5 := fact95 n; have f6 := fact107 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact81 h; have f3 := fact82 h
  have f4 := fact83 h; have f5 := fact108 n; have f6 := fact107 q; have f7 := fact105 q
  have f8 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact81 h; have f3 := fact82 h
  have f4 := fact83 h; have f5 := fact100 n; have f6 := fact104 q; have f7 := fact107 q
  have f8 := fact94 p; have f9 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact109 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact109 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact109 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact78 h; have f1 := fact79 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact109 q; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 2) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q p n
    · exact cell_p02_0_1 h q p n
    · exact cell_p02_0_2 h q p n
    · exact cell_p02_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q p
    · exact cell_p02_1_1 h q p
    · exact cell_p02_1_2 h q p
    · exact cell_p02_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q p n
    · exact cell_p02_2_1 h q n
    · exact cell_p02_2_2 h q p n
    · exact cell_p02_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q p
    · exact cell_p02_3_1 h q p
    · exact cell_p02_3_2 h q p
    · exact cell_p02_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) : False := by
  have f0 := fact110 h; have f1 := fact111 h; have f2 := fact112 h; have f3 := fact113 h
  have f4 := fact114 n; have f5 := fact115 n; have f6 := fact116 q; have f7 := fact117 q
  have f8 := fact118 p; have f9 := fact119 p; have f10 := fact120 p; have f11 := fact121 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) : False := by
  have f0 := fact122 h; have f1 := fact110 h; have f2 := fact123 h; have f3 := fact112 h
  have f4 := fact113 h; have f5 := fact124 h; have f6 := fact125 n; have f7 := fact126 q
  have f8 := fact120 p; have f9 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) : False := by
  have f0 := fact127 h; have f1 := fact110 h; have f2 := fact111 h; have f3 := fact112 h
  have f4 := fact128 h; have f5 := fact124 h; have f6 := fact129 n; have f7 := fact130 n
  have f8 := fact126 q; have f9 := fact116 q; have f10 := fact117 q; have f11 := fact119 p
  have f12 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) : False := by
  have f0 := fact110 h; have f1 := fact111 h; have f2 := fact112 h; have f3 := fact113 h
  have f4 := fact131 n; have f5 := fact132 n; have f6 := fact126 q; have f7 := fact116 q
  have f8 := fact117 q; have f9 := fact133 p; have f10 := fact118 p; have f11 := fact120 p
  have f12 := fact121 p; have f13 := fact134 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact122 h; have f1 := fact135 h; have f2 := fact110 h; have f3 := fact123 h
  have f4 := fact113 h; have f5 := fact136 q; have f6 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact122 h; have f1 := fact135 h; have f2 := fact110 h; have f3 := fact123 h
  have f4 := fact113 h; have f5 := fact136 q; have f6 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact122 h; have f1 := fact135 h; have f2 := fact110 h; have f3 := fact123 h
  have f4 := fact113 h; have f5 := fact136 q; have f6 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact122 h; have f1 := fact135 h; have f2 := fact110 h; have f3 := fact123 h
  have f4 := fact113 h; have f5 := fact136 q; have f6 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) : False := by
  have f0 := fact135 h; have f1 := fact110 h; have f2 := fact111 h; have f3 := fact112 h
  have f4 := fact113 h; have f5 := fact114 n; have f6 := fact137 q; have f7 := fact138 q
  have f8 := fact139 q; have f9 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 5 1) : False := by
  have f0 := fact122 h; have f1 := fact110 h; have f2 := fact123 h; have f3 := fact112 h
  have f4 := fact113 h; have f5 := fact125 n; have f6 := fact140 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) : False := by
  have f0 := fact122 h; have f1 := fact110 h; have f2 := fact123 h; have f3 := fact112 h
  have f4 := fact113 h; have f5 := fact129 n; have f6 := fact140 q; have f7 := fact138 q
  have f8 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) : False := by
  have f0 := fact135 h; have f1 := fact110 h; have f2 := fact112 h; have f3 := fact113 h
  have f4 := fact132 n; have f5 := fact142 n; have f6 := fact143 q; have f7 := fact140 q
  have f8 := fact138 q; have f9 := fact139 q; have f10 := fact121 p; have f11 := fact134 p
  have f12 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact122 h; have f1 := fact135 h; have f2 := fact110 h; have f3 := fact123 h
  have f4 := fact113 h; have f5 := fact145 q; have f6 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact122 h; have f1 := fact135 h; have f2 := fact110 h; have f3 := fact123 h
  have f4 := fact113 h; have f5 := fact145 q; have f6 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 5 2) : False := by
  have f0 := fact124 h; have f1 := fact146 h; have f2 := fact129 n; have f3 := fact145 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact122 h; have f1 := fact135 h; have f2 := fact110 h; have f3 := fact123 h
  have f4 := fact113 h; have f5 := fact145 q; have f6 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 0) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q p n
    · exact cell_p10_0_1 h q p n
    · exact cell_p10_0_2 h q p n
    · exact cell_p10_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q p
    · exact cell_p10_1_1 h q p
    · exact cell_p10_1_2 h q p
    · exact cell_p10_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q p n
    · exact cell_p10_2_1 h q n
    · exact cell_p10_2_2 h q p n
    · exact cell_p10_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q p
    · exact cell_p10_3_1 h q p
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) : False := by
  have f0 := fact147 h; have f1 := fact148 h; have f2 := fact149 h; have f3 := fact150 h
  have f4 := fact151 h; have f5 := fact152 h; have f6 := fact153 n; have f7 := fact154 n
  have f8 := fact155 q; have f9 := fact156 q; have f10 := fact157 q; have f11 := fact158 p
  have f12 := fact159 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) : False := by
  have f0 := fact147 h; have f1 := fact148 h; have f2 := fact160 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact151 h; have f6 := fact161 h; have f7 := fact162 n
  have f8 := fact155 q; have f9 := fact157 q; have f10 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) : False := by
  have f0 := fact164 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact151 h; have f6 := fact161 h; have f7 := fact165 n
  have f8 := fact166 n; have f9 := fact155 q; have f10 := fact156 q; have f11 := fact157 q
  have f12 := fact159 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) : False := by
  have f0 := fact164 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact151 h; have f6 := fact152 h; have f7 := fact167 n
  have f8 := fact168 q; have f9 := fact155 q; have f10 := fact156 q; have f11 := fact157 q
  have f12 := fact158 p; have f13 := fact163 p; have f14 := fact169 p; have f15 := fact170 p
  have f16 := fact171 p; have f17 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact160 h; have f5 := fact149 h; have f6 := fact150 h; have f7 := fact175 q
  have f8 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact160 h; have f5 := fact149 h; have f6 := fact150 h; have f7 := fact175 q
  have f8 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact160 h; have f5 := fact149 h; have f6 := fact150 h; have f7 := fact175 q
  have f8 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact160 h; have f5 := fact149 h; have f6 := fact150 h; have f7 := fact175 q
  have f8 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) : False := by
  have f0 := fact164 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact160 h; have f5 := fact149 h; have f6 := fact150 h; have f7 := fact151 h
  have f8 := fact153 n; have f9 := fact177 q; have f10 := fact178 q; have f11 := fact179 q
  have f12 := fact180 q; have f13 := fact181 p; have f14 := fact176 p; have f15 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 5 1) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact151 h; have f6 := fact162 n; have f7 := fact178 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact160 h
  have f4 := fact149 h; have f5 := fact150 h; have f6 := fact151 h; have f7 := fact161 h
  have f8 := fact165 n; have f9 := fact179 q; have f10 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) : False := by
  have f0 := fact147 h; have f1 := fact174 h; have f2 := fact160 h; have f3 := fact149 h
  have f4 := fact151 h; have f5 := fact152 h; have f6 := fact167 n; have f7 := fact182 n
  have f8 := fact177 q; have f9 := fact183 q; have f10 := fact184 q; have f11 := fact179 q
  have f12 := fact180 q; have f13 := fact176 p; have f14 := fact172 p; have f15 := fact185 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact149 h; have f5 := fact150 h; have f6 := fact186 q; have f7 := fact176 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact149 h; have f5 := fact150 h; have f6 := fact186 q; have f7 := fact176 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact149 h; have f5 := fact150 h; have f6 := fact186 q; have f7 := fact176 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact173 h; have f1 := fact147 h; have f2 := fact148 h; have f3 := fact174 h
  have f4 := fact149 h; have f5 := fact150 h; have f6 := fact186 q; have f7 := fact176 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 1) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q p n
    · exact cell_p11_0_1 h q p n
    · exact cell_p11_0_2 h q p n
    · exact cell_p11_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q p
    · exact cell_p11_1_1 h q p
    · exact cell_p11_1_2 h q p
    · exact cell_p11_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q p n
    · exact cell_p11_2_1 h q n
    · exact cell_p11_2_2 h q p n
    · exact cell_p11_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q p
    · exact cell_p11_3_1 h q p
    · exact cell_p11_3_2 h q p
    · exact cell_p11_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 n; have f5 := fact192 n; have f6 := fact193 q; have f7 := fact194 q
  have f8 := fact195 p; have f9 := fact196 p; have f10 := fact197 p; have f11 := fact198 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact189 h; have f3 := fact200 h
  have f4 := fact190 h; have f5 := fact201 h; have f6 := fact202 n; have f7 := fact203 q
  have f8 := fact197 p; have f9 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) : False := by
  have f0 := fact204 h; have f1 := fact188 h; have f2 := fact199 h; have f3 := fact205 h
  have f4 := fact206 h; have f5 := fact200 h; have f6 := fact190 h; have f7 := fact207 h
  have f8 := fact201 h; have f9 := fact208 h; have f10 := fact209 h; have f11 := fact210 n
  have f12 := fact211 n; have f13 := fact203 q; have f14 := fact193 q; have f15 := fact194 q
  have f16 := fact196 p; have f17 := fact212 p; have f18 := fact198 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) : False := by
  have f0 := fact188 h; have f1 := fact213 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact201 h; have f5 := fact214 n; have f6 := fact215 q; have f7 := fact203 q
  have f8 := fact193 q; have f9 := fact194 q; have f10 := fact195 p; have f11 := fact197 p
  have f12 := fact198 p; have f13 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact217 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact217 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact217 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact217 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact190 h; have f5 := fact191 n; have f6 := fact218 q; have f7 := fact219 q
  have f8 := fact220 q; have f9 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 5 1) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact189 h; have f3 := fact200 h
  have f4 := fact190 h; have f5 := fact202 n; have f6 := fact221 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact189 h; have f3 := fact200 h
  have f4 := fact190 h; have f5 := fact210 n; have f6 := fact221 q; have f7 := fact219 q
  have f8 := fact222 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact190 h; have f6 := fact214 n; have f7 := fact223 q
  have f8 := fact224 q; have f9 := fact219 q; have f10 := fact220 q; have f11 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact225 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact225 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact225 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact188 h; have f1 := fact199 h; have f2 := fact205 h; have f3 := fact189 h
  have f4 := fact200 h; have f5 := fact225 q; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 2) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q p n
    · exact cell_p12_0_1 h q p n
    · exact cell_p12_0_2 h q p n
    · exact cell_p12_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q p
    · exact cell_p12_1_1 h q p
    · exact cell_p12_1_2 h q p
    · exact cell_p12_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q p n
    · exact cell_p12_2_1 h q n
    · exact cell_p12_2_2 h q p n
    · exact cell_p12_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q p
    · exact cell_p12_3_1 h q p
    · exact cell_p12_3_2 h q p
    · exact cell_p12_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) : False := by
  have f0 := fact226 h; have f1 := fact227 h; have f2 := fact228 h; have f3 := fact229 h
  have f4 := fact230 h; have f5 := fact231 h; have f6 := fact232 h; have f7 := fact233 h
  have f8 := fact234 h; have f9 := fact235 h; have f10 := fact236 h; have f11 := fact237 h
  have f12 := fact238 h; have f13 := fact239 n; have f14 := fact240 n; have f15 := fact241 q
  have f16 := fact242 q; have f17 := fact243 q; have f18 := fact244 q; have f19 := fact245 p
  have f20 := fact246 p; have f21 := fact247 p; have f22 := fact248 p; have f23 := fact249 p
  have f24 := fact250 p; have f25 := fact251 p; have f26 := fact252 p; have f27 := fact253 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) : False := by
  have f0 := fact229 h; have f1 := fact232 h; have f2 := fact233 h; have f3 := fact234 h
  have f4 := fact254 n; have f5 := fact241 q; have f6 := fact242 q; have f7 := fact245 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) : False := by
  have f0 := fact255 h; have f1 := fact229 h; have f2 := fact256 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact257 h; have f6 := fact258 n; have f7 := fact241 q
  have f8 := fact242 q; have f9 := fact243 q; have f10 := fact244 q; have f11 := fact245 p
  have f12 := fact259 p; have f13 := fact260 p; have f14 := fact253 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact261 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact235 h; have f6 := fact262 n; have f7 := fact242 q
  have f8 := fact243 q; have f9 := fact244 q; have f10 := fact245 p; have f11 := fact246 p
  have f12 := fact247 p; have f13 := fact248 p; have f14 := fact249 p; have f15 := fact250 p
  have f16 := fact252 p; have f17 := fact253 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact231 h
  have f4 := fact233 h; have f5 := fact263 q; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact231 h
  have f4 := fact233 h; have f5 := fact263 q; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact231 h
  have f4 := fact233 h; have f5 := fact263 q; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact231 h
  have f4 := fact233 h; have f5 := fact263 q; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) : False := by
  have f0 := fact227 h; have f1 := fact229 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact239 n; have f6 := fact264 q; have f7 := fact265 q
  have f8 := fact266 q; have f9 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 5 1) : False := by
  have f0 := fact227 h; have f1 := fact229 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact254 n; have f6 := fact265 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact261 h
  have f4 := fact231 h; have f5 := fact232 h; have f6 := fact233 h; have f7 := fact234 h
  have f8 := fact258 n; have f9 := fact267 n; have f10 := fact268 q; have f11 := fact265 q
  have f12 := fact260 p; have f13 := fact269 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) : False := by
  have f0 := fact227 h; have f1 := fact229 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact270 n; have f6 := fact265 q; have f7 := fact266 q
  have f8 := fact245 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact231 h
  have f4 := fact233 h; have f5 := fact271 q; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact231 h
  have f4 := fact233 h; have f5 := fact271 q; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact229 h; have f3 := fact231 h
  have f4 := fact233 h; have f5 := fact271 q; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 5 3) : False := by
  have f0 := fact234 h; have f1 := fact235 h; have f2 := fact270 n; have f3 := fact271 q
  clear * - f0 f1 f2 f3
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 0) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q p n
    · exact cell_m00_0_1 h q p n
    · exact cell_m00_0_2 h q p n
    · exact cell_m00_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q p
    · exact cell_m00_1_1 h q p
    · exact cell_m00_1_2 h q p
    · exact cell_m00_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q p n
    · exact cell_m00_2_1 h q n
    · exact cell_m00_2_2 h q p n
    · exact cell_m00_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q p
    · exact cell_m00_3_1 h q p
    · exact cell_m00_3_2 h q p
    · exact cell_m00_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) : False := by
  have f0 := fact272 h; have f1 := fact273 h; have f2 := fact274 h; have f3 := fact275 h
  have f4 := fact276 h; have f5 := fact277 h; have f6 := fact278 h; have f7 := fact279 h
  have f8 := fact280 n; have f9 := fact281 n; have f10 := fact282 q; have f11 := fact283 q
  have f12 := fact284 q; have f13 := fact285 q; have f14 := fact286 p; have f15 := fact287 p
  have f16 := fact288 p; have f17 := fact289 p; have f18 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) : False := by
  have f0 := fact291 h; have f1 := fact274 h; have f2 := fact275 h; have f3 := fact276 h
  have f4 := fact277 h; have f5 := fact278 h; have f6 := fact292 h; have f7 := fact293 n
  have f8 := fact283 q; have f9 := fact284 q; have f10 := fact294 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) : False := by
  have f0 := fact272 h; have f1 := fact274 h; have f2 := fact275 h; have f3 := fact277 h
  have f4 := fact278 h; have f5 := fact279 h; have f6 := fact295 n; have f7 := fact282 q
  have f8 := fact283 q; have f9 := fact284 q; have f10 := fact285 q; have f11 := fact287 p
  have f12 := fact288 p; have f13 := fact296 p; have f14 := fact290 p; have f15 := fact297 p
  have f16 := fact298 p; have f17 := fact299 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact275 h
  have f4 := fact276 h; have f5 := fact277 h; have f6 := fact278 h; have f7 := fact292 h
  have f8 := fact300 n; have f9 := fact301 n; have f10 := fact283 q; have f11 := fact284 q
  have f12 := fact285 q; have f13 := fact289 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact275 h; have f5 := fact276 h; have f6 := fact277 h; have f7 := fact303 q
  have f8 := fact290 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact275 h; have f5 := fact276 h; have f6 := fact277 h; have f7 := fact303 q
  have f8 := fact290 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact275 h; have f5 := fact276 h; have f6 := fact277 h; have f7 := fact303 q
  have f8 := fact290 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact275 h; have f5 := fact276 h; have f6 := fact277 h; have f7 := fact303 q
  have f8 := fact290 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) : False := by
  have f0 := fact272 h; have f1 := fact304 h; have f2 := fact291 h; have f3 := fact274 h
  have f4 := fact302 h; have f5 := fact276 h; have f6 := fact277 h; have f7 := fact278 h
  have f8 := fact280 n; have f9 := fact305 q; have f10 := fact306 q; have f11 := fact307 q
  have f12 := fact308 q; have f13 := fact290 p; have f14 := fact299 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 5 1) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact276 h
  have f4 := fact277 h; have f5 := fact278 h; have f6 := fact293 n; have f7 := fact306 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact302 h; have f3 := fact276 h
  have f4 := fact277 h; have f5 := fact278 h; have f6 := fact279 h; have f7 := fact295 n
  have f8 := fact309 n; have f9 := fact310 q; have f10 := fact306 q; have f11 := fact311 q
  have f12 := fact307 q; have f13 := fact308 q; have f14 := fact299 p; have f15 := fact312 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact275 h
  have f4 := fact276 h; have f5 := fact277 h; have f6 := fact278 h; have f7 := fact300 n
  have f8 := fact306 q; have f9 := fact308 q; have f10 := fact286 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact276 h; have f5 := fact277 h; have f6 := fact313 q; have f7 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact276 h; have f5 := fact277 h; have f6 := fact313 q; have f7 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact276 h; have f5 := fact277 h; have f6 := fact313 q; have f7 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact272 h; have f1 := fact291 h; have f2 := fact274 h; have f3 := fact302 h
  have f4 := fact276 h; have f5 := fact277 h; have f6 := fact313 q; have f7 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 1) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q p n
    · exact cell_m01_0_1 h q p n
    · exact cell_m01_0_2 h q p n
    · exact cell_m01_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q p
    · exact cell_m01_1_1 h q p
    · exact cell_m01_1_2 h q p
    · exact cell_m01_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q p n
    · exact cell_m01_2_1 h q n
    · exact cell_m01_2_2 h q p n
    · exact cell_m01_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q p
    · exact cell_m01_3_1 h q p
    · exact cell_m01_3_2 h q p
    · exact cell_m01_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  have f0 := fact314 h; have f1 := fact315 h; have f2 := fact316 h; have f3 := fact317 h
  have f4 := fact318 h; have f5 := fact319 n; have f6 := fact320 n; have f7 := fact321 q
  have f8 := fact322 q; have f9 := fact323 p; have f10 := fact324 p; have f11 := fact325 p
  have f12 := fact326 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) : False := by
  have f0 := fact314 h; have f1 := fact316 h; have f2 := fact317 h; have f3 := fact327 h
  have f4 := fact328 n; have f5 := fact329 q; have f6 := fact321 q; have f7 := fact322 q
  have f8 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) : False := by
  have f0 := fact331 h; have f1 := fact314 h; have f2 := fact316 h; have f3 := fact317 h
  have f4 := fact332 n; have f5 := fact333 q; have f6 := fact329 q; have f7 := fact321 q
  have f8 := fact322 q; have f9 := fact334 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) : False := by
  have f0 := fact331 h; have f1 := fact314 h; have f2 := fact335 h; have f3 := fact317 h
  have f4 := fact336 h; have f5 := fact327 h; have f6 := fact337 n; have f7 := fact338 n
  have f8 := fact321 q; have f9 := fact322 q; have f10 := fact324 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact342 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact342 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact342 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact342 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  have f0 := fact314 h; have f1 := fact340 h; have f2 := fact315 h; have f3 := fact316 h
  have f4 := fact317 h; have f5 := fact318 h; have f6 := fact319 n; have f7 := fact343 q
  have f8 := fact344 q; have f9 := fact345 q; have f10 := fact325 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 5 1) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact316 h; have f3 := fact341 h
  have f4 := fact317 h; have f5 := fact328 n; have f6 := fact346 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) : False := by
  have f0 := fact314 h; have f1 := fact340 h; have f2 := fact316 h; have f3 := fact317 h
  have f4 := fact332 n; have f5 := fact347 n; have f6 := fact348 q; have f7 := fact346 q
  have f8 := fact349 q; have f9 := fact344 q; have f10 := fact345 q; have f11 := fact334 p
  have f12 := fact350 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact316 h; have f3 := fact341 h
  have f4 := fact317 h; have f5 := fact337 n; have f6 := fact346 q; have f7 := fact345 q
  have f8 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact351 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact351 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact351 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact314 h; have f1 := fact339 h; have f2 := fact340 h; have f3 := fact316 h
  have f4 := fact341 h; have f5 := fact351 q; have f6 := fact325 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 2) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q p n
    · exact cell_m02_0_1 h q p n
    · exact cell_m02_0_2 h q p n
    · exact cell_m02_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q p
    · exact cell_m02_1_1 h q p
    · exact cell_m02_1_2 h q p
    · exact cell_m02_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q p n
    · exact cell_m02_2_1 h q n
    · exact cell_m02_2_2 h q p n
    · exact cell_m02_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q p
    · exact cell_m02_3_1 h q p
    · exact cell_m02_3_2 h q p
    · exact cell_m02_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) : False := by
  have f0 := fact352 h; have f1 := fact353 h; have f2 := fact354 h; have f3 := fact355 h
  have f4 := fact356 h; have f5 := fact357 h; have f6 := fact358 h; have f7 := fact359 h
  have f8 := fact360 n; have f9 := fact361 n; have f10 := fact362 q; have f11 := fact363 q
  have f12 := fact364 q; have f13 := fact365 q; have f14 := fact366 p; have f15 := fact367 p
  have f16 := fact368 p; have f17 := fact369 p; have f18 := fact370 p; have f19 := fact371 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) : False := by
  have f0 := fact372 h; have f1 := fact353 h; have f2 := fact373 h; have f3 := fact355 h
  have f4 := fact356 h; have f5 := fact357 h; have f6 := fact374 n; have f7 := fact363 q
  have f8 := fact375 p; have f9 := fact376 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact353 h; have f1 := fact354 h; have f2 := fact355 h; have f3 := fact356 h
  have f4 := fact357 h; have f5 := fact377 n; have f6 := fact362 q; have f7 := fact363 q
  have f8 := fact364 q; have f9 := fact365 q; have f10 := fact366 p; have f11 := fact367 p
  have f12 := fact368 p; have f13 := fact370 p; have f14 := fact371 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact378 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact354 h
  have f4 := fact355 h; have f5 := fact379 h; have f6 := fact356 h; have f7 := fact357 h
  have f8 := fact358 h; have f9 := fact380 n; have f10 := fact381 n; have f11 := fact362 q
  have f12 := fact363 q; have f13 := fact365 q; have f14 := fact366 p; have f15 := fact369 p
  have f16 := fact370 p; have f17 := fact375 p; have f18 := fact376 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact372 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact373 h
  have f4 := fact356 h; have f5 := fact382 q; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact372 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact373 h
  have f4 := fact356 h; have f5 := fact382 q; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact372 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact373 h
  have f4 := fact356 h; have f5 := fact382 q; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact372 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact373 h
  have f4 := fact356 h; have f5 := fact382 q; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) : False := by
  have f0 := fact352 h; have f1 := fact353 h; have f2 := fact354 h; have f3 := fact355 h
  have f4 := fact356 h; have f5 := fact357 h; have f6 := fact383 h; have f7 := fact360 n
  have f8 := fact384 q; have f9 := fact385 q; have f10 := fact386 q; have f11 := fact387 q
  have f12 := fact388 q; have f13 := fact389 q; have f14 := fact390 q; have f15 := fact375 p
  have f16 := fact391 p; have f17 := fact371 p; have f18 := fact376 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 5 1) : False := by
  have f0 := fact372 h; have f1 := fact353 h; have f2 := fact373 h; have f3 := fact355 h
  have f4 := fact356 h; have f5 := fact374 n; have f6 := fact388 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact372 h; have f1 := fact353 h; have f2 := fact373 h; have f3 := fact355 h
  have f4 := fact356 h; have f5 := fact377 n; have f6 := fact384 q; have f7 := fact388 q
  have f8 := fact371 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact372 h; have f1 := fact353 h; have f2 := fact373 h; have f3 := fact355 h
  have f4 := fact356 h; have f5 := fact380 n; have f6 := fact388 q; have f7 := fact390 q
  have f8 := fact366 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact372 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact373 h
  have f4 := fact356 h; have f5 := fact392 q; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact372 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact373 h
  have f4 := fact356 h; have f5 := fact392 q; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact372 h; have f1 := fact352 h; have f2 := fact353 h; have f3 := fact373 h
  have f4 := fact356 h; have f5 := fact392 q; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact357 h; have f1 := fact383 h; have f2 := fact380 n; have f3 := fact392 q
  clear * - f0 f1 f2 f3
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 0) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q p n
    · exact cell_m10_0_1 h q p n
    · exact cell_m10_0_2 h q p n
    · exact cell_m10_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q p
    · exact cell_m10_1_1 h q p
    · exact cell_m10_1_2 h q p
    · exact cell_m10_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q p n
    · exact cell_m10_2_1 h q n
    · exact cell_m10_2_2 h q p n
    · exact cell_m10_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q p
    · exact cell_m10_3_1 h q p
    · exact cell_m10_3_2 h q p
    · exact cell_m10_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) : False := by
  have f0 := fact393 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact401 h; have f9 := fact402 h; have f10 := fact403 h; have f11 := fact404 h
  have f12 := fact405 n; have f13 := fact406 n; have f14 := fact407 q; have f15 := fact408 q
  have f16 := fact409 q; have f17 := fact410 q; have f18 := fact411 p; have f19 := fact412 p
  have f20 := fact413 p; have f21 := fact414 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact397 h; have f3 := fact398 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact401 h; have f7 := fact415 n
  have f8 := fact408 q; have f9 := fact409 q; have f10 := fact414 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) : False := by
  have f0 := fact393 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact398 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact401 h; have f7 := fact402 h
  have f8 := fact416 n; have f9 := fact408 q; have f10 := fact409 q; have f11 := fact410 q
  have f12 := fact411 p; have f13 := fact413 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact401 h; have f9 := fact402 h; have f10 := fact403 h; have f11 := fact418 n
  have f12 := fact419 n; have f13 := fact407 q; have f14 := fact408 q; have f15 := fact409 q
  have f16 := fact410 q; have f17 := fact411 p; have f18 := fact412 p; have f19 := fact420 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact421 q
  have f8 := fact422 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact421 q
  have f8 := fact422 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact421 q
  have f8 := fact422 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact421 q
  have f8 := fact422 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) : False := by
  have f0 := fact417 h; have f1 := fact393 h; have f2 := fact394 h; have f3 := fact395 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact405 n; have f9 := fact423 q; have f10 := fact424 q; have f11 := fact425 q
  have f12 := fact426 q; have f13 := fact427 q; have f14 := fact420 p; have f15 := fact428 p
  have f16 := fact413 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 5 1) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact398 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact415 n; have f7 := fact425 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) : False := by
  have f0 := fact417 h; have f1 := fact393 h; have f2 := fact394 h; have f3 := fact395 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact416 n; have f9 := fact423 q; have f10 := fact429 q; have f11 := fact426 q
  have f12 := fact427 q; have f13 := fact420 p; have f14 := fact428 p; have f15 := fact413 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact397 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact401 h
  have f8 := fact418 n; have f9 := fact427 q; have f10 := fact414 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact430 q; have f7 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact430 q; have f7 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact430 q; have f7 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact417 h; have f1 := fact394 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact430 q; have f7 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 1) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q p n
    · exact cell_m11_0_1 h q p n
    · exact cell_m11_0_2 h q p n
    · exact cell_m11_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q p
    · exact cell_m11_1_1 h q p
    · exact cell_m11_1_2 h q p
    · exact cell_m11_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q p n
    · exact cell_m11_2_1 h q n
    · exact cell_m11_2_2 h q p n
    · exact cell_m11_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q p
    · exact cell_m11_3_1 h q p
    · exact cell_m11_3_2 h q p
    · exact cell_m11_3_3 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact431 h; have f1 := fact432 h; have f2 := fact433 h; have f3 := fact434 h
  have f4 := fact435 h; have f5 := fact436 h; have f6 := fact437 h; have f7 := fact438 h
  have f8 := fact439 h; have f9 := fact440 h; have f10 := fact441 h; have f11 := fact442 h
  have f12 := fact443 h; have f13 := fact444 h; have f14 := fact445 n; have f15 := fact446 n
  have f16 := fact447 q; have f17 := fact448 q; have f18 := fact449 q; have f19 := fact450 q
  have f20 := fact451 p; have f21 := fact452 p; have f22 := fact453 p; have f23 := fact454 p
  have f24 := fact455 p; have f25 := fact456 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact440 h; have f6 := fact457 n; have f7 := fact448 q
  have f8 := fact453 p; have f9 := fact456 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact458 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact438 h; have f6 := fact459 n; have f7 := fact447 q
  have f8 := fact448 q; have f9 := fact449 q; have f10 := fact450 q; have f11 := fact451 p
  have f12 := fact455 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact435 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact460 h; have f6 := fact440 h; have f7 := fact461 n
  have f8 := fact462 n; have f9 := fact448 q; have f10 := fact450 q; have f11 := fact452 p
  have f12 := fact453 p; have f13 := fact456 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact463 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact463 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact463 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact463 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact431 h; have f1 := fact432 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact438 h; have f5 := fact445 n; have f6 := fact464 q; have f7 := fact465 q
  have f8 := fact466 q; have f9 := fact467 q; have f10 := fact468 q; have f11 := fact469 p
  have f12 := fact453 p; have f13 := fact454 p; have f14 := fact455 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact457 n; have f6 := fact466 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) : False := by
  have f0 := fact431 h; have f1 := fact432 h; have f2 := fact433 h; have f3 := fact434 h
  have f4 := fact436 h; have f5 := fact437 h; have f6 := fact438 h; have f7 := fact440 h
  have f8 := fact459 n; have f9 := fact470 n; have f10 := fact471 q; have f11 := fact466 q
  have f12 := fact455 p; have f13 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact461 n; have f6 := fact466 q; have f7 := fact468 q
  have f8 := fact469 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact473 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact473 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact473 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact436 h
  have f4 := fact437 h; have f5 := fact473 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 2) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q p n
    · exact cell_m12_0_1 h q p n
    · exact cell_m12_0_2 h q p n
    · exact cell_m12_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q p
    · exact cell_m12_1_1 h q p
    · exact cell_m12_1_2 h q p
    · exact cell_m12_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q p n
    · exact cell_m12_2_1 h q n
    · exact cell_m12_2_2 h q p n
    · exact cell_m12_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q p
    · exact cell_m12_3_1 h q p
    · exact cell_m12_3_2 h q p
    · exact cell_m12_3_3 h q p

/-- **The short L entry of sign `+` against the opposite copy** at a `1` exit, in register
coordinates. -/
theorem arith : Arith true true := by
  intro r prev par sec h sign m lat i hc h4
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact case_p00 ⟨h,m,lat⟩ i hc h4
  · exact case_p01 ⟨h,m,lat⟩ i hc h4
  · exact case_p02 ⟨h,m,lat⟩ i hc h4
  · exact case_p10 ⟨h,m,lat⟩ i hc h4
  · exact case_p11 ⟨h,m,lat⟩ i hc h4
  · exact case_p12 ⟨h,m,lat⟩ i hc h4
  · exact case_m00 ⟨h,m,lat⟩ i hc h4
  · exact case_m01 ⟨h,m,lat⟩ i hc h4
  · exact case_m02 ⟨h,m,lat⟩ i hc h4
  · exact case_m10 ⟨h,m,lat⟩ i hc h4
  · exact case_m11 ⟨h,m,lat⟩ i hc h4
  · exact case_m12 ⟨h,m,lat⟩ i hc h4

end FLatticePaper.Tiles.LOppTestsPlus
