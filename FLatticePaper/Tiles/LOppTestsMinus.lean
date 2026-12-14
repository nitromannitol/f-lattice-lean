import FLatticePaper.Tiles.LOppFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `-` at a `1` exit: a piece and the opposite
full copy against the faces of the sub-copy (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LOppTestsMinus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LOppFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r true prev (decide (orientation true prev ≠ 1)) false i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r true prev (decide (orientation true prev ≠ 1)) false i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r true sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 6, (shape r true prev (decide (orientation true prev ≠ 1)) false i.val).lattice r (orientation true prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 6) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 6) (j : Fin 4) : ((shape r true prev (decide (orientation true prev ≠ 1)) false i.val).line r par sec j).valid := by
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
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact4 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact5 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact6 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact7 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 1 + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact10 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + 2 * r.n ∨ 0 < r.X - (r.M + r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact11 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + 2 * r.n) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact12 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact13 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact14 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 1 + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact15 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 1 + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact16 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact17 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact18 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact19 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M + r.M := by
  normalize_fact b0 5

private theorem fact20 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact22 {r : Register} (b0 : Frame r 1 false 0) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact23 {r : Register} (b0 : Frame r 1 false 0) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact24 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact26 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact27 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact30 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact32 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + 2 * r.n < 2 * r.S - r.M ∨ r.X - (r.T + -1 + (r.M - r.T)) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact34 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact35 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact36 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact37 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact38 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact39 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact40 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact41 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact42 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact43 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact45 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact46 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact47 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact48 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact49 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact50 {r : Register} (b0 : Frame r 1 false 1) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact51 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (r.S + r.T) - r.M - r.M < 1 + (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) - (2 * (r.S + r.T) - r.M - r.M) < -1 ∨ r.X - (r.M + r.T) + r.d + 1 - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - (r.M + r.T) + r.d + 1 - r.T := by
  normalize_fact gap b0 5 1 (-1) (-1) 1

private theorem fact52 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact54 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact55 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact56 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + 1 + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact57 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact58 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M + r.M := by
  normalize_fact b0 5

private theorem fact59 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact60 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact62 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact63 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact64 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact65 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact66 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 3) :
    1 < 2 * r.S - r.M - (r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n)) ∨ r.X - (r.T + -1 + (r.M - r.T)) + r.d ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact68 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact69 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact70 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 3) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T + -1 + (r.M - r.T) - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact73 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.M + r.T < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 2

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.M + r.T < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 3

private theorem fact75 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact76 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact77 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact78 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact79 {r : Register} (b0 : No r 1 false 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact81 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact82 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact83 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact84 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact85 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact86 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact87 {r : Register} (b0 : Frame r 1 false 2) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact88 {r : Register} (b0 : Frame r 1 false 2) :
    2 * (r.S + r.T) - r.M - r.M < 1 + (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) - (2 * (r.S + r.T) - r.M - r.M) < -1 ∨ r.X - (r.M + r.T) + r.d + 1 - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - (r.M + r.T) + r.d + 1 - r.T := by
  normalize_fact gap b0 5 1 (-1) (-1) 1

private theorem fact89 {r : Register} (b0 : No r 1 false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact90 {r : Register} (b0 : No r 1 false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact91 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact92 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.Y + 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact93 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact94 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact95 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact96 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact97 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M + r.M := by
  normalize_fact b0 5

private theorem fact98 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact99 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact100 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact101 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact102 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact103 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact104 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact105 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact106 {r : Register} (b0 : Yes r 1 false 2 3) :
    1 < 2 * r.S - r.M - (r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n)) ∨ r.X - (r.T + -1 + (r.M - r.T)) + r.d ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact107 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact108 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact109 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact110 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact111 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact112 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact113 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact114 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact115 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact116 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact117 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact118 {r : Register} (b0 : No r 1 true 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact120 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact121 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (r.M + r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact122 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact123 {r : Register} (b0 : No r 1 true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact124 {r : Register} (b0 : No r 1 true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 6

private theorem fact125 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact126 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact127 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact128 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact129 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact130 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - (2 * (r.S + r.T) - r.M)) < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 4

private theorem fact131 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact132 {r : Register} (b0 : Yes r 1 true 0 4) :
    -2 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact133 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact134 {r : Register} (b0 : Frame r 1 true 0) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact135 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact136 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact137 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact138 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact139 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact140 {r : Register} (b0 : Frame r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact141 {r : Register} (b0 : No r 1 true 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact142 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact143 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact144 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact145 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact146 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) < 2 * r.S - r.M ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact147 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact148 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 5

private theorem fact149 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact150 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact152 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact153 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact154 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact155 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact156 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact157 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact158 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact159 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact160 {r : Register} (b0 : No r 1 true 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact161 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact162 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact163 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (r.M + r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact164 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact165 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact166 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 6

private theorem fact167 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact168 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact169 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact170 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - (2 * (r.S + r.T) - r.M)) < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 4

private theorem fact171 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact172 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact173 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 4 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact174 {r : Register} (b0 : Yes r 1 true 1 4) :
    -3 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 3 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact175 {r : Register} (b0 : Yes r 1 true 1 4) :
    -2 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact176 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact177 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact178 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact179 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact180 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact181 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact182 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact183 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact184 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact185 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) < 2 * r.S - r.M ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact186 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact187 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact188 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 5

private theorem fact189 {r : Register} (b0 : Yes r 1 true 1 3) :
    -2 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact190 {r : Register} (b0 : Yes r 1 true 1 4) :
    -1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact191 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact192 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact193 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact194 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact195 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact196 {r : Register} (b0 : No r 1 true 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact197 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact198 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact199 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact200 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.X - (r.M + r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact201 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact202 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact203 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 6

private theorem fact204 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact205 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact206 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact207 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact208 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - (r.M + r.T) + r.n < 0 ∨ 0 < r.n + r.d + (-1 + (r.M + r.M) - r.Y) := by
  normalize_fact b0 5

private theorem fact209 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact210 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.X - (r.M + r.T) + r.n ∨ r.n + r.d + (-1 + -r.Y) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact211 {r : Register} (b0 : Frame r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact212 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact213 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact214 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact215 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact216 {r : Register} (b0 : Frame r 1 true 2) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact217 {r : Register} (b0 : Frame r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact218 {r : Register} (b0 : Frame r 1 true 2) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact219 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact220 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + (r.d + -r.n)) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact221 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact222 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact223 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact224 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact225 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact226 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact227 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact228 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact229 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) < 2 * r.S - r.M ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact230 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact231 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact232 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact233 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact234 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact235 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact236 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact237 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact238 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact239 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact240 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 1 + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact241 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact242 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact243 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact244 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact245 {r : Register} (b0 : Frame r (-1) false 0) :
    2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ r.Y + 1 + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ 1 ∨ r.M ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact246 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + 2 * r.n ∨ r.X - (-r.T + -r.S + r.M) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact247 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + 2 * r.n) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact248 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact249 {r : Register} (b0 : Yes r (-1) false 0 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact250 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact251 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 1 + 2 * r.n < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact252 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 1 + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact253 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact254 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact255 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X - (-r.T + -r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) := by
  normalize_fact b0 6

private theorem fact256 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + -r.n) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact257 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact258 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact259 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact260 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact261 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact262 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X ≤ 4 + (-r.T + -r.S + r.M) := by
  normalize_fact b0 0

private theorem fact263 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact264 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - (2 * r.T + r.M) + 2 * r.n < 2 * r.S - r.M ∨ r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact265 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact266 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact267 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact268 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact269 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact270 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T - r.M + r.n < r.X - (-r.T + -r.S + r.M) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact271 {r : Register} (b0 : Yes r (-1) false 0 3) :
    0 < r.Y - (2 * r.T + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact272 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact273 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X - (-r.T + -r.S) < 4 + (r.S + r.T) + r.n ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact274 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X - (-r.T + -r.S) < 3 + (r.S + r.T) + r.n ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact275 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact276 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact277 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact278 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact279 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact280 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact281 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact282 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact283 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact284 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact285 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact286 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact287 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact288 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact289 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < -1 ∨ r.M - (r.S + r.T) < 1 - (r.X - (-r.T + -r.S + r.M) + r.d) := by
  normalize_fact b0 4

private theorem fact290 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ∨ r.X - (-r.T + -r.S + r.M) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact291 {r : Register} (b0 : Yes r (-1) false 1 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact292 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact293 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 2

private theorem fact294 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 3

private theorem fact295 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S) + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact296 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact297 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X ≤ 4 + (-r.T + -r.S + r.M) := by
  normalize_fact b0 0

private theorem fact298 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X - (-r.T + -r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) := by
  normalize_fact b0 6

private theorem fact299 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + -r.n) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact300 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y + 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact301 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X - (-r.T + -r.S) < 4 + (r.S + r.T) + r.n ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact302 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X - (-r.T + -r.S) < 3 + (r.S + r.T) + r.n ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact303 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact304 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact306 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact307 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact308 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) < 1 + (2 * r.S - r.M) ∨ r.M - r.T + 1 + (r.T - r.M) - r.X + r.T ≤ r.d := by
  normalize_fact b0 1 4

private theorem fact309 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact310 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact311 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact312 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact313 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T - r.M + r.n < r.X - (-r.T + -r.S + r.M) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact314 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -1 < r.Y - (2 * r.T + r.M) + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact315 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact316 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact317 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact318 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact319 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact320 {r : Register} (b0 : No r (-1) false 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact321 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact322 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.Y + 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact323 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact324 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact325 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact326 {r : Register} (b0 : No r (-1) false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < -1 ∨ r.M - (r.S + r.T) < 1 - (r.X - (-r.T + -r.S + r.M) + r.d) := by
  normalize_fact b0 4

private theorem fact327 {r : Register} (b0 : No r (-1) false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ∨ r.X - (-r.T + -r.S + r.M) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact328 {r : Register} (b0 : Yes r (-1) false 2 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact330 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + 1 + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 2

private theorem fact331 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + 1 + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 3

private theorem fact332 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + 1 + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S) + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact333 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact334 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact335 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact336 {r : Register} (b0 : Frame r (-1) false 2) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact337 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X ≤ 4 + (-r.T + -r.S + r.M) := by
  normalize_fact b0 0

private theorem fact338 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X - (-r.T + -r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) := by
  normalize_fact b0 6

private theorem fact339 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + -r.n) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact340 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact341 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact342 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact343 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact344 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact345 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact347 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact348 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) < 1 + (2 * r.S - r.M) ∨ r.M - r.T + 1 + (r.T - r.M) - r.X + r.T ≤ r.d := by
  normalize_fact b0 1 4

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact350 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact351 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T - r.M + r.n < r.X - (-r.T + -r.S + r.M) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact354 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact355 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact356 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact357 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact358 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact359 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact360 {r : Register} (b0 : No r (-1) true 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact361 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact362 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact363 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact364 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact365 {r : Register} (b0 : Frame r (-1) true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact366 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact367 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact368 {r : Register} (b0 : Frame r (-1) true 0) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact369 {r : Register} (b0 : Frame r (-1) true 0) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.Y + 1 < 2 * (r.S + r.T) ∨ r.X ≤ 1 + (-r.T + -r.S) ∨ r.M ≤ r.X - (-r.T + -r.S) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact370 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ r.X - (-r.T + -r.S + r.M) < 1 := by
  normalize_fact b0 5

private theorem fact371 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M)) := by
  normalize_fact b0 6

private theorem fact372 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact373 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact374 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact375 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact376 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact377 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 3

private theorem fact378 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact379 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact380 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact381 {r : Register} (b0 : Frame r (-1) true 0) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact382 {r : Register} (b0 : Frame r (-1) true 0) :
    0 < r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ∨ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 ∨ r.X - (1 - r.T - r.S + r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (1 - r.T - r.S + r.M) + r.d := by
  normalize_fact gap b0 0 0 0 0 0

private theorem fact383 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact384 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact385 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T - r.M < r.X - (-r.T + -r.S + r.M) + r.n ∨ r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact386 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact387 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact388 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact389 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact390 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact391 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact392 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact393 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact394 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact395 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y - (2 * r.T + r.M) < 3 + (2 * r.S - r.M) ∨ 3 * r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact396 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y - (2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact397 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y - (2 * r.T + r.M) < 2 * r.S - r.M ∨ r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact398 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact399 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact400 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact401 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact402 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact403 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact404 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact405 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact406 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact407 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact408 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact409 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact410 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact411 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact412 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact413 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact414 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact415 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact416 {r : Register} (b0 : Frame r (-1) true 1) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact417 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.Y + 1 < 2 * (r.S + r.T) ∨ r.X ≤ 1 + (-r.T + -r.S) ∨ r.M ≤ r.X - (-r.T + -r.S) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact418 {r : Register} (b0 : No r (-1) true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ r.X - (-r.T + -r.S + r.M) < 1 := by
  normalize_fact b0 5

private theorem fact419 {r : Register} (b0 : No r (-1) true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M)) := by
  normalize_fact b0 6

private theorem fact420 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact421 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact422 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact423 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 3

private theorem fact424 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact425 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact426 {r : Register} (b0 : Frame r (-1) true 1) :
    0 < r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ∨ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 ∨ r.X - (1 - r.T - r.S + r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (1 - r.T - r.S + r.M) + r.d := by
  normalize_fact gap b0 0 0 0 0 0

private theorem fact427 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact428 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact429 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact430 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 1

private theorem fact431 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T - r.M < r.X - (-r.T + -r.S + r.M) + r.n ∨ r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact432 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact433 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact434 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact435 {r : Register} (b0 : Yes r (-1) true 1 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact436 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y - (2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact437 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y - (2 * r.T + r.M) < 2 * r.S - r.M ∨ r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact438 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact439 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact440 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact441 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 < r.Y - (2 * r.T + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact442 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (-r.T + -r.S) + r.n < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact443 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact444 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact445 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact446 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact447 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact448 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact451 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact452 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact453 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact454 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact455 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.Y + 1 < 2 * (r.S + r.T) ∨ r.X ≤ 1 + (-r.T + -r.S) ∨ r.M ≤ r.X - (-r.T + -r.S) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact456 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact457 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ r.X - (-r.T + -r.S + r.M) < 1 := by
  normalize_fact b0 5

private theorem fact458 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M)) := by
  normalize_fact b0 6

private theorem fact459 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact460 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 3

private theorem fact461 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact462 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact463 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact464 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact465 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact466 {r : Register} (b0 : Frame r (-1) true 2) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact467 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - (-r.T + -r.S + r.M) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact468 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - (-r.T + -r.S + r.M) + r.n < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact469 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact470 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact471 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + (r.d + -r.n)) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + 2 * r.d) := by
  normalize_fact b0 4

private theorem fact472 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact474 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact475 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact476 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact477 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact478 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 2 0

private theorem fact479 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y - (2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact480 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y - (2 * r.T + r.M) < 2 * r.S - r.M ∨ r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact481 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact482 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact483 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T - r.M < r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) ∨ r.Y - (-1 + (r.M + r.M)) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 4

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 n
  have f5 := fact5 q; have f6 := fact6 q; have f7 := fact7 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) : False := by
  have f0 := fact8 h; have f1 := fact0 h; have f2 := fact9 h; have f3 := fact1 h; have f4 := fact2 h
  have f5 := fact10 n; have f6 := fact11 n; have f7 := fact5 q; have f8 := fact12 q
  have f9 := fact13 q; have f10 := fact7 p; have f11 := fact14 p; have f12 := fact15 p
  have f13 := fact16 p; have f14 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) : False := by
  have f0 := fact8 h; have f1 := fact18 h; have f2 := fact9 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact19 n; have f6 := fact5 q; have f7 := fact12 q
  have f8 := fact13 q; have f9 := fact14 p; have f10 := fact16 p; have f11 := fact20 p
  have f12 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact8 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact18 h
  have f4 := fact1 h; have f5 := fact22 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact23 h; have f9 := fact24 n; have f10 := fact25 n; have f11 := fact5 q
  have f12 := fact6 q; have f13 := fact12 q; have f14 := fact13 q; have f15 := fact7 p
  have f16 := fact15 p; have f17 := fact16 p; have f18 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact27 h
  have f4 := fact2 h; have f5 := fact28 q; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact27 h
  have f4 := fact2 h; have f5 := fact28 q; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact27 h
  have f4 := fact2 h; have f5 := fact28 q; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact27 h
  have f4 := fact2 h; have f5 := fact28 q; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact27 h
  have f4 := fact2 h; have f5 := fact29 q; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact27 h
  have f4 := fact2 h; have f5 := fact29 q; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact27 h
  have f4 := fact2 h; have f5 := fact29 q; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact3 h; have f1 := fact30 h; have f2 := fact24 n; have f3 := fact29 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 5 0) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact27 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 n; have f6 := fact31 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact18 h; have f3 := fact32 h
  have f4 := fact27 h; have f5 := fact1 h; have f6 := fact10 n; have f7 := fact33 q
  have f8 := fact34 q; have f9 := fact35 q; have f10 := fact16 p; have f11 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) : False := by
  have f0 := fact26 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact32 h
  have f4 := fact27 h; have f5 := fact1 h; have f6 := fact2 h; have f7 := fact19 n
  have f8 := fact31 q; have f9 := fact33 q; have f10 := fact34 q; have f11 := fact16 p
  have f12 := fact20 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact27 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact24 n; have f6 := fact31 q; have f7 := fact35 q
  have f8 := fact7 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 0) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 0 := by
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
    · exact cell_p00_2_0 h q p
    · exact cell_p00_2_1 h q p
    · exact cell_p00_2_2 h q p
    · exact cell_p00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q n
    · exact cell_p00_3_1 h q p n
    · exact cell_p00_3_2 h q p n
    · exact cell_p00_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 0) : False := by
  have f0 := fact36 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact42 h; have f7 := fact43 n
  have f8 := fact44 q; have f9 := fact45 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) : False := by
  have f0 := fact46 h; have f1 := fact47 h; have f2 := fact37 h; have f3 := fact38 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact39 h; have f7 := fact40 h
  have f8 := fact41 h; have f9 := fact42 h; have f10 := fact50 h; have f11 := fact51 h
  have f12 := fact52 n; have f13 := fact53 n; have f14 := fact54 n; have f15 := fact44 q
  have f16 := fact45 q; have f17 := fact55 q; have f18 := fact56 p; have f19 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) : False := by
  have f0 := fact46 h; have f1 := fact47 h; have f2 := fact37 h; have f3 := fact38 h
  have f4 := fact49 h; have f5 := fact39 h; have f6 := fact40 h; have f7 := fact41 h
  have f8 := fact42 h; have f9 := fact58 n; have f10 := fact44 q; have f11 := fact45 q
  have f12 := fact56 p; have f13 := fact57 p; have f14 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact39 h; have f6 := fact40 h; have f7 := fact41 h
  have f8 := fact42 h; have f9 := fact50 h; have f10 := fact60 n; have f11 := fact61 n
  have f12 := fact44 q; have f13 := fact45 q; have f14 := fact55 q; have f15 := fact62 p
  have f16 := fact56 p; have f17 := fact57 p; have f18 := fact63 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact39 h; have f6 := fact40 h; have f7 := fact64 q
  have f8 := fact57 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact39 h; have f6 := fact40 h; have f7 := fact64 q
  have f8 := fact57 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact39 h; have f6 := fact40 h; have f7 := fact64 q
  have f8 := fact57 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact39 h; have f6 := fact40 h; have f7 := fact64 q
  have f8 := fact57 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact39 h; have f5 := fact40 h; have f6 := fact65 q; have f7 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact39 h; have f5 := fact40 h; have f6 := fact65 q; have f7 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact39 h; have f5 := fact40 h; have f6 := fact65 q; have f7 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact48 h
  have f4 := fact39 h; have f5 := fact40 h; have f6 := fact65 q; have f7 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 5 0) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact40 h; have f5 := fact41 h; have f6 := fact43 n; have f7 := fact66 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact49 h
  have f4 := fact39 h; have f5 := fact40 h; have f6 := fact41 h; have f7 := fact53 n
  have f8 := fact66 q; have f9 := fact67 q; have f10 := fact68 q; have f11 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) : False := by
  have f0 := fact46 h; have f1 := fact47 h; have f2 := fact36 h; have f3 := fact37 h
  have f4 := fact38 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact39 h
  have f8 := fact40 h; have f9 := fact41 h; have f10 := fact69 h; have f11 := fact70 n
  have f12 := fact58 n; have f13 := fact66 q; have f14 := fact71 q; have f15 := fact67 q
  have f16 := fact72 q; have f17 := fact68 q; have f18 := fact57 p; have f19 := fact73 p
  have f20 := fact74 p; have f21 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) : False := by
  have f0 := fact46 h; have f1 := fact37 h; have f2 := fact38 h; have f3 := fact49 h
  have f4 := fact39 h; have f5 := fact40 h; have f6 := fact41 h; have f7 := fact60 n
  have f8 := fact66 q; have f9 := fact68 q; have f10 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 1) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q n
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
    · exact cell_p01_2_0 h q p
    · exact cell_p01_2_1 h q p
    · exact cell_p01_2_2 h q p
    · exact cell_p01_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q n
    · exact cell_p01_3_1 h q p n
    · exact cell_p01_3_2 h q p n
    · exact cell_p01_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) : False := by
  have f0 := fact75 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact79 n; have f5 := fact80 q; have f6 := fact81 q; have f7 := fact82 q
  have f8 := fact83 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) : False := by
  have f0 := fact84 h; have f1 := fact75 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact86 h; have f7 := fact87 h
  have f8 := fact88 h; have f9 := fact89 n; have f10 := fact90 n; have f11 := fact80 q
  have f12 := fact91 q; have f13 := fact81 q; have f14 := fact82 q; have f15 := fact92 p
  have f16 := fact83 p; have f17 := fact93 p; have f18 := fact94 p; have f19 := fact95 p
  have f20 := fact96 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  have f0 := fact84 h; have f1 := fact75 h; have f2 := fact76 h; have f3 := fact77 h
  have f4 := fact78 h; have f5 := fact86 h; have f6 := fact97 n; have f7 := fact80 q
  have f8 := fact91 q; have f9 := fact82 q; have f10 := fact94 p; have f11 := fact95 p
  have f12 := fact96 p; have f13 := fact98 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  have f0 := fact84 h; have f1 := fact75 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact86 h; have f7 := fact87 h
  have f8 := fact99 n; have f9 := fact80 q; have f10 := fact82 q; have f11 := fact92 p
  have f12 := fact94 p; have f13 := fact95 p; have f14 := fact96 p; have f15 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact103 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact103 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact103 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact103 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact104 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact104 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact104 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact85 h; have f3 := fact76 h
  have f4 := fact102 h; have f5 := fact104 q; have f6 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 5 0) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact76 h; have f3 := fact102 h
  have f4 := fact77 h; have f5 := fact79 n; have f6 := fact105 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) : False := by
  have f0 := fact84 h; have f1 := fact75 h; have f2 := fact101 h; have f3 := fact85 h
  have f4 := fact76 h; have f5 := fact102 h; have f6 := fact77 h; have f7 := fact78 h
  have f8 := fact89 n; have f9 := fact106 q; have f10 := fact107 q; have f11 := fact108 q
  have f12 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  have f0 := fact84 h; have f1 := fact75 h; have f2 := fact101 h; have f3 := fact109 h
  have f4 := fact76 h; have f5 := fact102 h; have f6 := fact77 h; have f7 := fact110 h
  have f8 := fact97 n; have f9 := fact105 q; have f10 := fact106 q; have f11 := fact96 p
  have f12 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  have f0 := fact75 h; have f1 := fact101 h; have f2 := fact76 h; have f3 := fact102 h
  have f4 := fact77 h; have f5 := fact111 n; have f6 := fact105 q; have f7 := fact108 q
  have f8 := fact83 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 2) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 2 := by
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
    · exact cell_p02_2_0 h q p
    · exact cell_p02_2_1 h q p
    · exact cell_p02_2_2 h q p
    · exact cell_p02_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q n
    · exact cell_p02_3_1 h q p n
    · exact cell_p02_3_2 h q p n
    · exact cell_p02_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact114 h; have f3 := fact115 h
  have f4 := fact116 h; have f5 := fact117 h; have f6 := fact118 n; have f7 := fact119 q
  have f8 := fact120 p; have f9 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) : False := by
  have f0 := fact113 h; have f1 := fact122 h; have f2 := fact115 h; have f3 := fact116 h
  have f4 := fact123 n; have f5 := fact124 n; have f6 := fact125 q; have f7 := fact126 q
  have f8 := fact127 p; have f9 := fact128 p; have f10 := fact120 p; have f11 := fact121 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) : False := by
  have f0 := fact113 h; have f1 := fact122 h; have f2 := fact115 h; have f3 := fact116 h
  have f4 := fact129 n; have f5 := fact130 n; have f6 := fact119 q; have f7 := fact125 q
  have f8 := fact126 q; have f9 := fact131 p; have f10 := fact127 p; have f11 := fact120 p
  have f12 := fact132 p; have f13 := fact121 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) : False := by
  have f0 := fact133 h; have f1 := fact113 h; have f2 := fact122 h; have f3 := fact115 h
  have f4 := fact134 h; have f5 := fact117 h; have f6 := fact135 n; have f7 := fact136 n
  have f8 := fact119 q; have f9 := fact125 q; have f10 := fact126 q; have f11 := fact128 p
  have f12 := fact121 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact112 h; have f1 := fact137 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact116 h; have f5 := fact138 q; have f6 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact112 h; have f1 := fact137 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact116 h; have f5 := fact138 q; have f6 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact112 h; have f1 := fact137 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact116 h; have f5 := fact138 q; have f6 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact112 h; have f1 := fact137 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact116 h; have f5 := fact138 q; have f6 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact112 h; have f1 := fact137 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact116 h; have f5 := fact139 q; have f6 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) : False := by
  have f0 := fact137 h; have f1 := fact113 h; have f2 := fact116 h; have f3 := fact140 h
  have f4 := fact141 n; have f5 := fact142 q; have f6 := fact143 q; have f7 := fact139 q
  have f8 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact112 h; have f1 := fact137 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact116 h; have f5 := fact139 q; have f6 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 5 3) : False := by
  have f0 := fact117 h; have f1 := fact144 h; have f2 := fact135 n; have f3 := fact139 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 5 0) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact114 h; have f3 := fact115 h
  have f4 := fact116 h; have f5 := fact118 n; have f6 := fact145 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) : False := by
  have f0 := fact137 h; have f1 := fact113 h; have f2 := fact122 h; have f3 := fact115 h
  have f4 := fact116 h; have f5 := fact123 n; have f6 := fact146 q; have f7 := fact147 q
  have f8 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) : False := by
  have f0 := fact112 h; have f1 := fact137 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact115 h; have f5 := fact116 h; have f6 := fact130 n; have f7 := fact148 n
  have f8 := fact145 q; have f9 := fact149 q; have f10 := fact150 q; have f11 := fact147 q
  have f12 := fact132 p; have f13 := fact151 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact114 h; have f3 := fact115 h
  have f4 := fact116 h; have f5 := fact135 n; have f6 := fact145 q; have f7 := fact147 q
  have f8 := fact152 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 0) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 0 := by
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
    · exact cell_p10_2_0 h q p
    · exact cell_p10_2_1 h q p n
    · exact cell_p10_2_2 h q p
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q n
    · exact cell_p10_3_1 h q p n
    · exact cell_p10_3_2 h q p n
    · exact cell_p10_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) : False := by
  have f0 := fact153 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact156 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact159 h; have f7 := fact160 n
  have f8 := fact161 q; have f9 := fact162 q; have f10 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact156 h; have f3 := fact157 h
  have f4 := fact158 h; have f5 := fact164 h; have f6 := fact165 n; have f7 := fact166 n
  have f8 := fact161 q; have f9 := fact162 q; have f10 := fact167 q; have f11 := fact168 p
  have f12 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) : False := by
  have f0 := fact153 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact156 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact164 h; have f7 := fact170 n
  have f8 := fact161 q; have f9 := fact171 q; have f10 := fact162 q; have f11 := fact167 q
  have f12 := fact172 p; have f13 := fact168 p; have f14 := fact173 p; have f15 := fact174 p
  have f16 := fact175 p; have f17 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) : False := by
  have f0 := fact153 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact156 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact159 h; have f7 := fact176 n
  have f8 := fact177 n; have f9 := fact161 q; have f10 := fact162 q; have f11 := fact167 q
  have f12 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact178 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact179 h
  have f4 := fact180 h; have f5 := fact156 h; have f6 := fact157 h; have f7 := fact181 q
  have f8 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact178 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact179 h
  have f4 := fact180 h; have f5 := fact156 h; have f6 := fact157 h; have f7 := fact181 q
  have f8 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact178 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact179 h
  have f4 := fact180 h; have f5 := fact156 h; have f6 := fact157 h; have f7 := fact181 q
  have f8 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact178 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact179 h
  have f4 := fact180 h; have f5 := fact156 h; have f6 := fact157 h; have f7 := fact181 q
  have f8 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact179 h; have f3 := fact180 h
  have f4 := fact156 h; have f5 := fact157 h; have f6 := fact183 q; have f7 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact179 h; have f3 := fact180 h
  have f4 := fact156 h; have f5 := fact157 h; have f6 := fact183 q; have f7 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact179 h; have f3 := fact180 h
  have f4 := fact156 h; have f5 := fact157 h; have f6 := fact183 q; have f7 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact179 h; have f3 := fact180 h
  have f4 := fact156 h; have f5 := fact157 h; have f6 := fact183 q; have f7 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 5 0) : False := by
  have f0 := fact178 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact156 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact160 n; have f7 := fact184 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) : False := by
  have f0 := fact154 h; have f1 := fact179 h; have f2 := fact180 h; have f3 := fact156 h
  have f4 := fact158 h; have f5 := fact165 n; have f6 := fact184 q; have f7 := fact185 q
  have f8 := fact186 q; have f9 := fact187 q; have f10 := fact182 p; have f11 := fact175 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) : False := by
  have f0 := fact154 h; have f1 := fact179 h; have f2 := fact180 h; have f3 := fact156 h
  have f4 := fact158 h; have f5 := fact164 h; have f6 := fact170 n; have f7 := fact188 n
  have f8 := fact189 q; have f9 := fact185 q; have f10 := fact186 q; have f11 := fact187 q
  have f12 := fact182 p; have f13 := fact175 p; have f14 := fact190 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) : False := by
  have f0 := fact178 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact180 h
  have f4 := fact156 h; have f5 := fact157 h; have f6 := fact158 h; have f7 := fact176 n
  have f8 := fact184 q; have f9 := fact187 q; have f10 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 1) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 1 := by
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
    · exact cell_p11_2_0 h q p
    · exact cell_p11_2_1 h q p
    · exact cell_p11_2_2 h q p
    · exact cell_p11_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q n
    · exact cell_p11_3_1 h q p n
    · exact cell_p11_3_2 h q p n
    · exact cell_p11_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) : False := by
  have f0 := fact192 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact195 h
  have f4 := fact196 n; have f5 := fact197 q; have f6 := fact198 q; have f7 := fact199 q
  have f8 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  have f0 := fact201 h; have f1 := fact192 h; have f2 := fact193 h; have f3 := fact194 h
  have f4 := fact202 n; have f5 := fact203 n; have f6 := fact198 q; have f7 := fact199 q
  have f8 := fact204 p; have f9 := fact205 p; have f10 := fact200 p; have f11 := fact206 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) : False := by
  have f0 := fact192 h; have f1 := fact207 h; have f2 := fact193 h; have f3 := fact194 h
  have f4 := fact195 h; have f5 := fact208 n; have f6 := fact197 q; have f7 := fact209 q
  have f8 := fact198 q; have f9 := fact199 q; have f10 := fact204 p; have f11 := fact200 p
  have f12 := fact210 p; have f13 := fact206 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) : False := by
  have f0 := fact211 h; have f1 := fact192 h; have f2 := fact212 h; have f3 := fact213 h
  have f4 := fact214 h; have f5 := fact215 h; have f6 := fact194 h; have f7 := fact216 h
  have f8 := fact195 h; have f9 := fact217 h; have f10 := fact218 h; have f11 := fact219 n
  have f12 := fact220 n; have f13 := fact197 q; have f14 := fact209 q; have f15 := fact198 q
  have f16 := fact199 q; have f17 := fact221 p; have f18 := fact205 p; have f19 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact222 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact222 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact222 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact222 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact223 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  have f0 := fact192 h; have f1 := fact213 h; have f2 := fact193 h; have f3 := fact217 h
  have f4 := fact224 n; have f5 := fact225 q; have f6 := fact226 q; have f7 := fact223 q
  have f8 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact223 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact223 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) : False := by
  have f0 := fact192 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact196 n
  have f4 := fact227 q; have f5 := fact228 q; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  have f0 := fact201 h; have f1 := fact192 h; have f2 := fact213 h; have f3 := fact193 h
  have f4 := fact194 h; have f5 := fact202 n; have f6 := fact229 q; have f7 := fact228 q
  have f8 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact230 h; have f3 := fact193 h
  have f4 := fact215 h; have f5 := fact194 h; have f6 := fact231 h; have f7 := fact208 n
  have f8 := fact227 q; have f9 := fact228 q; have f10 := fact232 p; have f11 := fact200 p
  have f12 := fact210 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) : False := by
  have f0 := fact192 h; have f1 := fact212 h; have f2 := fact193 h; have f3 := fact215 h
  have f4 := fact194 h; have f5 := fact219 n; have f6 := fact227 q; have f7 := fact228 q
  have f8 := fact232 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 2) (h4 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 2 := by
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
    · exact cell_p12_2_0 h q p
    · exact cell_p12_2_1 h q p n
    · exact cell_p12_2_2 h q p
    · exact cell_p12_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q p n
    · exact cell_p12_3_1 h q p n
    · exact cell_p12_3_2 h q p n
    · exact cell_p12_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 n; have f5 := fact238 q; have f6 := fact239 q; have f7 := fact240 p
  have f8 := fact241 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) : False := by
  have f0 := fact242 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact234 h
  have f4 := fact235 h; have f5 := fact236 h; have f6 := fact244 h; have f7 := fact245 h
  have f8 := fact246 n; have f9 := fact247 n; have f10 := fact238 q; have f11 := fact248 q
  have f12 := fact249 q; have f13 := fact250 p; have f14 := fact251 p; have f15 := fact252 p
  have f16 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) : False := by
  have f0 := fact242 h; have f1 := fact233 h; have f2 := fact254 h; have f3 := fact235 h
  have f4 := fact244 h; have f5 := fact255 n; have f6 := fact238 q; have f7 := fact249 q
  have f8 := fact251 p; have f9 := fact252 p; have f10 := fact253 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) : False := by
  have f0 := fact233 h; have f1 := fact254 h; have f2 := fact234 h; have f3 := fact235 h
  have f4 := fact256 n; have f5 := fact238 q; have f6 := fact248 q; have f7 := fact249 q
  have f8 := fact239 q; have f9 := fact240 p; have f10 := fact257 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact258 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact259 h
  have f4 := fact235 h; have f5 := fact260 q; have f6 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact258 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact259 h
  have f4 := fact235 h; have f5 := fact260 q; have f6 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact258 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact259 h
  have f4 := fact235 h; have f5 := fact260 q; have f6 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact258 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact259 h
  have f4 := fact235 h; have f5 := fact260 q; have f6 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact258 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact259 h
  have f4 := fact235 h; have f5 := fact261 q; have f6 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact258 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact259 h
  have f4 := fact235 h; have f5 := fact261 q; have f6 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 5 2) : False := by
  have f0 := fact236 h; have f1 := fact244 h; have f2 := fact262 n; have f3 := fact261 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact258 h; have f1 := fact243 h; have f2 := fact233 h; have f3 := fact259 h
  have f4 := fact235 h; have f5 := fact261 q; have f6 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 5 0) : False := by
  have f0 := fact258 h; have f1 := fact233 h; have f2 := fact259 h; have f3 := fact234 h
  have f4 := fact235 h; have f5 := fact237 n; have f6 := fact263 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) : False := by
  have f0 := fact258 h; have f1 := fact233 h; have f2 := fact259 h; have f3 := fact234 h
  have f4 := fact235 h; have f5 := fact246 n; have f6 := fact263 q; have f7 := fact264 q
  have f8 := fact265 q; have f9 := fact253 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) : False := by
  have f0 := fact258 h; have f1 := fact233 h; have f2 := fact259 h; have f3 := fact234 h
  have f4 := fact235 h; have f5 := fact262 n; have f6 := fact263 q; have f7 := fact265 q
  have f8 := fact240 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) : False := by
  have f0 := fact242 h; have f1 := fact266 h; have f2 := fact258 h; have f3 := fact243 h
  have f4 := fact267 h; have f5 := fact233 h; have f6 := fact254 h; have f7 := fact268 h
  have f8 := fact259 h; have f9 := fact234 h; have f10 := fact235 h; have f11 := fact269 h
  have f12 := fact256 n; have f13 := fact270 n; have f14 := fact263 q; have f15 := fact271 q
  have f16 := fact264 q; have f17 := fact265 q; have f18 := fact272 q; have f19 := fact253 p
  have f20 := fact273 p; have f21 := fact274 p; have f22 := fact257 p; have f23 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 0) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 0 := by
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
    · exact cell_m00_2_0 h q p
    · exact cell_m00_2_1 h q p
    · exact cell_m00_2_2 h q n
    · exact cell_m00_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q n
    · exact cell_m00_3_1 h q p n
    · exact cell_m00_3_2 h q p n
    · exact cell_m00_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 0) : False := by
  have f0 := fact276 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact281 h; have f6 := fact282 h; have f7 := fact283 n
  have f8 := fact284 q; have f9 := fact285 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) : False := by
  have f0 := fact286 h; have f1 := fact278 h; have f2 := fact287 h; have f3 := fact280 h
  have f4 := fact281 h; have f5 := fact288 h; have f6 := fact289 n; have f7 := fact290 n
  have f8 := fact284 q; have f9 := fact285 q; have f10 := fact291 q; have f11 := fact292 q
  have f12 := fact293 p; have f13 := fact294 p; have f14 := fact295 p; have f15 := fact296 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact287 h
  have f4 := fact279 h; have f5 := fact280 h; have f6 := fact281 h; have f7 := fact282 h
  have f8 := fact297 n; have f9 := fact298 n; have f10 := fact284 q; have f11 := fact291 q
  have f12 := fact292 q; have f13 := fact295 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) : False := by
  have f0 := fact286 h; have f1 := fact278 h; have f2 := fact287 h; have f3 := fact280 h
  have f4 := fact281 h; have f5 := fact288 h; have f6 := fact299 n; have f7 := fact284 q
  have f8 := fact285 q; have f9 := fact291 q; have f10 := fact292 q; have f11 := fact300 p
  have f12 := fact293 p; have f13 := fact294 p; have f14 := fact296 p; have f15 := fact301 p
  have f16 := fact302 p; have f17 := fact303 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact287 h; have f5 := fact279 h; have f6 := fact280 h; have f7 := fact305 q
  have f8 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact287 h; have f5 := fact279 h; have f6 := fact280 h; have f7 := fact305 q
  have f8 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact287 h; have f5 := fact279 h; have f6 := fact280 h; have f7 := fact305 q
  have f8 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact287 h; have f5 := fact279 h; have f6 := fact280 h; have f7 := fact305 q
  have f8 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact279 h; have f5 := fact280 h; have f6 := fact306 q; have f7 := fact296 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact279 h; have f5 := fact280 h; have f6 := fact306 q; have f7 := fact296 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact279 h; have f5 := fact280 h; have f6 := fact306 q; have f7 := fact296 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact304 h
  have f4 := fact279 h; have f5 := fact280 h; have f6 := fact306 q; have f7 := fact296 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 5 0) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact281 h; have f6 := fact283 n; have f7 := fact307 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) : False := by
  have f0 := fact286 h; have f1 := fact278 h; have f2 := fact304 h; have f3 := fact287 h
  have f4 := fact280 h; have f5 := fact281 h; have f6 := fact288 h; have f7 := fact289 n
  have f8 := fact307 q; have f9 := fact308 q; have f10 := fact309 q; have f11 := fact310 q
  have f12 := fact296 p; have f13 := fact303 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) : False := by
  have f0 := fact286 h; have f1 := fact277 h; have f2 := fact278 h; have f3 := fact287 h
  have f4 := fact279 h; have f5 := fact280 h; have f6 := fact281 h; have f7 := fact297 n
  have f8 := fact307 q; have f9 := fact309 q; have f10 := fact311 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) : False := by
  have f0 := fact312 h; have f1 := fact278 h; have f2 := fact304 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact281 h; have f6 := fact288 h; have f7 := fact299 n
  have f8 := fact313 n; have f9 := fact307 q; have f10 := fact314 q; have f11 := fact309 q
  have f12 := fact310 q; have f13 := fact311 p; have f14 := fact303 p; have f15 := fact315 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 1) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 5) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q n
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
    · exact cell_m01_2_0 h q p
    · exact cell_m01_2_1 h q p
    · exact cell_m01_2_2 h q p
    · exact cell_m01_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q n
    · exact cell_m01_3_1 h q p n
    · exact cell_m01_3_2 h q p n
    · exact cell_m01_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  have f0 := fact316 h; have f1 := fact317 h; have f2 := fact318 h; have f3 := fact319 h
  have f4 := fact320 n; have f5 := fact321 q; have f6 := fact322 p; have f7 := fact323 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) : False := by
  have f0 := fact316 h; have f1 := fact324 h; have f2 := fact317 h; have f3 := fact318 h
  have f4 := fact325 h; have f5 := fact326 n; have f6 := fact327 n; have f7 := fact328 q
  have f8 := fact329 q; have f9 := fact322 p; have f10 := fact323 p; have f11 := fact330 p
  have f12 := fact331 p; have f13 := fact332 p; have f14 := fact333 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) : False := by
  have f0 := fact334 h; have f1 := fact316 h; have f2 := fact335 h; have f3 := fact318 h
  have f4 := fact336 h; have f5 := fact319 h; have f6 := fact337 n; have f7 := fact338 n
  have f8 := fact328 q; have f9 := fact329 q; have f10 := fact332 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) : False := by
  have f0 := fact334 h; have f1 := fact316 h; have f2 := fact317 h; have f3 := fact318 h
  have f4 := fact339 n; have f5 := fact321 q; have f6 := fact340 q; have f7 := fact328 q
  have f8 := fact329 q; have f9 := fact341 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact345 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact345 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact345 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact345 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact346 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact346 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact346 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact346 q; have f6 := fact333 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 5 0) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact317 h; have f3 := fact344 h
  have f4 := fact318 h; have f5 := fact320 n; have f6 := fact347 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) : False := by
  have f0 := fact316 h; have f1 := fact343 h; have f2 := fact324 h; have f3 := fact317 h
  have f4 := fact318 h; have f5 := fact325 h; have f6 := fact326 n; have f7 := fact348 q
  have f8 := fact349 q; have f9 := fact350 q; have f10 := fact333 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact317 h; have f3 := fact344 h
  have f4 := fact318 h; have f5 := fact337 n; have f6 := fact347 q; have f7 := fact349 q
  have f8 := fact323 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) : False := by
  have f0 := fact316 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact317 h
  have f4 := fact344 h; have f5 := fact318 h; have f6 := fact339 n; have f7 := fact351 n
  have f8 := fact347 q; have f9 := fact352 q; have f10 := fact349 q; have f11 := fact350 q
  have f12 := fact341 p; have f13 := fact353 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 2) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 2 := by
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
    · exact cell_m02_2_0 h q p
    · exact cell_m02_2_1 h q p
    · exact cell_m02_2_2 h q p
    · exact cell_m02_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q n
    · exact cell_m02_3_1 h q p n
    · exact cell_m02_3_2 h q p n
    · exact cell_m02_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) : False := by
  have f0 := fact354 h; have f1 := fact355 h; have f2 := fact356 h; have f3 := fact357 h
  have f4 := fact358 h; have f5 := fact359 h; have f6 := fact360 n; have f7 := fact361 q
  have f8 := fact362 p; have f9 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) : False := by
  have f0 := fact364 h; have f1 := fact365 h; have f2 := fact355 h; have f3 := fact366 h
  have f4 := fact367 h; have f5 := fact357 h; have f6 := fact358 h; have f7 := fact359 h
  have f8 := fact368 h; have f9 := fact369 h; have f10 := fact370 n; have f11 := fact371 n
  have f12 := fact361 q; have f13 := fact372 q; have f14 := fact373 q; have f15 := fact374 q
  have f16 := fact375 p; have f17 := fact376 p; have f18 := fact377 p; have f19 := fact378 p
  have f20 := fact363 p; have f21 := fact379 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact380 h; have f1 := fact364 h; have f2 := fact355 h; have f3 := fact366 h
  have f4 := fact357 h; have f5 := fact381 h; have f6 := fact358 h; have f7 := fact359 h
  have f8 := fact382 h; have f9 := fact368 h; have f10 := fact383 n; have f11 := fact384 n
  have f12 := fact361 q; have f13 := fact373 q; have f14 := fact375 p; have f15 := fact378 p
  have f16 := fact362 p; have f17 := fact363 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact355 h; have f1 := fact366 h; have f2 := fact357 h; have f3 := fact358 h
  have f4 := fact359 h; have f5 := fact385 n; have f6 := fact361 q; have f7 := fact372 q
  have f8 := fact373 q; have f9 := fact374 q; have f10 := fact375 p; have f11 := fact377 p
  have f12 := fact363 p; have f13 := fact379 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact354 h; have f1 := fact364 h; have f2 := fact355 h; have f3 := fact356 h
  have f4 := fact358 h; have f5 := fact386 q; have f6 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact354 h; have f1 := fact364 h; have f2 := fact355 h; have f3 := fact356 h
  have f4 := fact358 h; have f5 := fact386 q; have f6 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact354 h; have f1 := fact364 h; have f2 := fact355 h; have f3 := fact356 h
  have f4 := fact358 h; have f5 := fact386 q; have f6 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact354 h; have f1 := fact364 h; have f2 := fact355 h; have f3 := fact356 h
  have f4 := fact358 h; have f5 := fact386 q; have f6 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact354 h; have f1 := fact364 h; have f2 := fact355 h; have f3 := fact356 h
  have f4 := fact358 h; have f5 := fact387 q; have f6 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) : False := by
  have f0 := fact364 h; have f1 := fact355 h; have f2 := fact358 h; have f3 := fact388 h
  have f4 := fact389 n; have f5 := fact390 q; have f6 := fact387 q; have f7 := fact391 q
  have f8 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact359 h; have f1 := fact392 h; have f2 := fact383 n; have f3 := fact387 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact354 h; have f1 := fact364 h; have f2 := fact355 h; have f3 := fact356 h
  have f4 := fact358 h; have f5 := fact387 q; have f6 := fact363 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 0) : False := by
  have f0 := fact354 h; have f1 := fact355 h; have f2 := fact356 h; have f3 := fact357 h
  have f4 := fact358 h; have f5 := fact360 n; have f6 := fact393 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) : False := by
  have f0 := fact364 h; have f1 := fact355 h; have f2 := fact366 h; have f3 := fact357 h
  have f4 := fact358 h; have f5 := fact359 h; have f6 := fact392 h; have f7 := fact370 n
  have f8 := fact393 q; have f9 := fact394 q; have f10 := fact395 q; have f11 := fact396 q
  have f12 := fact397 q; have f13 := fact398 q; have f14 := fact399 q; have f15 := fact362 p
  have f16 := fact400 p; have f17 := fact379 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact354 h; have f1 := fact355 h; have f2 := fact356 h; have f3 := fact357 h
  have f4 := fact358 h; have f5 := fact383 n; have f6 := fact393 q; have f7 := fact398 q
  have f8 := fact376 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact354 h; have f1 := fact355 h; have f2 := fact366 h; have f3 := fact356 h
  have f4 := fact357 h; have f5 := fact358 h; have f6 := fact359 h; have f7 := fact392 h
  have f8 := fact385 n; have f9 := fact393 q; have f10 := fact396 q; have f11 := fact398 q
  have f12 := fact399 q; have f13 := fact376 p; have f14 := fact362 p; have f15 := fact400 p
  have f16 := fact379 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 0) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 0 := by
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
    · exact cell_m10_2_0 h q p
    · exact cell_m10_2_1 h q p n
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q n
    · exact cell_m10_3_1 h q p n
    · exact cell_m10_3_2 h q p n
    · exact cell_m10_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) : False := by
  have f0 := fact401 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact404 h
  have f4 := fact405 h; have f5 := fact406 h; have f6 := fact407 h; have f7 := fact408 n
  have f8 := fact409 q; have f9 := fact410 q; have f10 := fact411 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) : False := by
  have f0 := fact412 h; have f1 := fact401 h; have f2 := fact402 h; have f3 := fact403 h
  have f4 := fact413 h; have f5 := fact414 h; have f6 := fact404 h; have f7 := fact405 h
  have f8 := fact406 h; have f9 := fact407 h; have f10 := fact415 h; have f11 := fact416 h
  have f12 := fact417 h; have f13 := fact418 n; have f14 := fact419 n; have f15 := fact409 q
  have f16 := fact420 q; have f17 := fact421 q; have f18 := fact410 q; have f19 := fact422 p
  have f20 := fact423 p; have f21 := fact424 p; have f22 := fact425 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact404 h; have f6 := fact405 h; have f7 := fact406 h
  have f8 := fact407 h; have f9 := fact415 h; have f10 := fact426 h; have f11 := fact416 h
  have f12 := fact427 n; have f13 := fact428 n; have f14 := fact409 q; have f15 := fact420 q
  have f16 := fact421 q; have f17 := fact410 q; have f18 := fact429 p; have f19 := fact430 p
  have f20 := fact424 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact404 h
  have f4 := fact405 h; have f5 := fact406 h; have f6 := fact407 h; have f7 := fact431 n
  have f8 := fact409 q; have f9 := fact421 q; have f10 := fact410 q; have f11 := fact422 p
  have f12 := fact425 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact404 h; have f6 := fact405 h; have f7 := fact432 q
  have f8 := fact433 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact404 h; have f6 := fact405 h; have f7 := fact432 q
  have f8 := fact433 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact404 h; have f6 := fact405 h; have f7 := fact432 q
  have f8 := fact433 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact404 h; have f6 := fact405 h; have f7 := fact432 q
  have f8 := fact433 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact402 h; have f1 := fact403 h; have f2 := fact413 h; have f3 := fact414 h
  have f4 := fact404 h; have f5 := fact405 h; have f6 := fact434 q; have f7 := fact433 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact402 h; have f1 := fact403 h; have f2 := fact413 h; have f3 := fact414 h
  have f4 := fact404 h; have f5 := fact405 h; have f6 := fact434 q; have f7 := fact433 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact402 h; have f1 := fact403 h; have f2 := fact413 h; have f3 := fact414 h
  have f4 := fact404 h; have f5 := fact405 h; have f6 := fact434 q; have f7 := fact433 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact402 h; have f1 := fact403 h; have f2 := fact413 h; have f3 := fact414 h
  have f4 := fact404 h; have f5 := fact405 h; have f6 := fact434 q; have f7 := fact433 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 5 0) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact404 h
  have f4 := fact405 h; have f5 := fact406 h; have f6 := fact408 n; have f7 := fact435 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) : False := by
  have f0 := fact401 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact404 h; have f6 := fact405 h; have f7 := fact406 h
  have f8 := fact418 n; have f9 := fact435 q; have f10 := fact436 q; have f11 := fact437 q
  have f12 := fact438 q; have f13 := fact439 q; have f14 := fact440 p; have f15 := fact425 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) : False := by
  have f0 := fact412 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact414 h
  have f4 := fact404 h; have f5 := fact405 h; have f6 := fact406 h; have f7 := fact427 n
  have f8 := fact435 q; have f9 := fact438 q; have f10 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) : False := by
  have f0 := fact401 h; have f1 := fact402 h; have f2 := fact403 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact404 h; have f6 := fact405 h; have f7 := fact406 h
  have f8 := fact431 n; have f9 := fact441 q; have f10 := fact436 q; have f11 := fact438 q
  have f12 := fact439 q; have f13 := fact442 p; have f14 := fact440 p; have f15 := fact425 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 1) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 1 := by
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
    · exact cell_m11_2_0 h q p
    · exact cell_m11_2_1 h q p
    · exact cell_m11_2_2 h q p
    · exact cell_m11_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q n
    · exact cell_m11_3_1 h q p n
    · exact cell_m11_3_2 h q p n
    · exact cell_m11_3_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact443 h; have f1 := fact444 h; have f2 := fact445 h; have f3 := fact446 h
  have f4 := fact447 n; have f5 := fact448 q; have f6 := fact449 q; have f7 := fact450 q
  have f8 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact452 h; have f1 := fact443 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact445 h; have f5 := fact446 h; have f6 := fact454 h; have f7 := fact455 h
  have f8 := fact456 n; have f9 := fact457 n; have f10 := fact458 n; have f11 := fact448 q
  have f12 := fact459 q; have f13 := fact449 q; have f14 := fact450 q; have f15 := fact460 p
  have f16 := fact461 p; have f17 := fact451 p; have f18 := fact462 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact464 h; have f3 := fact465 h
  have f4 := fact445 h; have f5 := fact466 h; have f6 := fact446 h; have f7 := fact467 n
  have f8 := fact468 n; have f9 := fact448 q; have f10 := fact449 q; have f11 := fact461 p
  have f12 := fact469 p; have f13 := fact451 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) : False := by
  have f0 := fact443 h; have f1 := fact470 h; have f2 := fact444 h; have f3 := fact445 h
  have f4 := fact471 n; have f5 := fact448 q; have f6 := fact459 q; have f7 := fact449 q
  have f8 := fact450 q; have f9 := fact460 p; have f10 := fact451 p; have f11 := fact462 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact472 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact472 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact472 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact472 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact473 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact443 h; have f1 := fact453 h; have f2 := fact444 h; have f3 := fact474 h
  have f4 := fact456 n; have f5 := fact475 q; have f6 := fact473 q; have f7 := fact476 q
  have f8 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact473 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact473 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact443 h; have f1 := fact444 h; have f2 := fact445 h; have f3 := fact447 n
  have f4 := fact477 q; have f5 := fact478 q; have f6 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact452 h; have f1 := fact443 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact445 h; have f5 := fact457 n; have f6 := fact477 q; have f7 := fact479 q
  have f8 := fact480 q; have f9 := fact478 q; have f10 := fact481 q; have f11 := fact482 p
  have f12 := fact462 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact444 h; have f3 := fact465 h
  have f4 := fact445 h; have f5 := fact467 n; have f6 := fact477 q; have f7 := fact478 q
  have f8 := fact482 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) : False := by
  have f0 := fact443 h; have f1 := fact463 h; have f2 := fact453 h; have f3 := fact444 h
  have f4 := fact465 h; have f5 := fact445 h; have f6 := fact471 n; have f7 := fact483 n
  have f8 := fact477 q; have f9 := fact478 q; have f10 := fact482 p; have f11 := fact451 p
  have f12 := fact462 p; have f13 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 2) (h4 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 2 := by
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
    · exact cell_m12_2_0 h q p
    · exact cell_m12_2_1 h q p n
    · exact cell_m12_2_2 h q p
    · exact cell_m12_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q p n
    · exact cell_m12_3_1 h q p n
    · exact cell_m12_3_2 h q p n
    · exact cell_m12_3_3 h q p n

/-- **The short L entry of sign `-` against the opposite copy** at a `1` exit, in register
coordinates. -/
theorem arith : Arith true false := by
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

end FLatticePaper.Tiles.LOppTestsMinus
