import FLatticePaper.Tiles.LOpp2Frame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `+` at a `2` exit: a piece and the opposite
full copy against a face of each of the two sub-copies (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LOpp2TestsPlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LOpp2Frame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r false prev (decide (orientation false prev ≠ 1)) true i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r false prev (decide (orientation false prev ≠ 1)) true i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 7, (shape r false prev (decide (orientation false prev ≠ 1)) true i.val).lattice r (orientation false prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 7) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) : ((shape r false prev (decide (orientation false prev ≠ 1)) true i.val).line r par sec j).valid := by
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
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact5 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact6 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact7 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact10 {r : Register} (b0 : Frame r 1 false 0) :
    r.M < 1 + (r.Y - 1 + 2 * r.n) ∨ r.Y - 1 + 2 * r.n - r.M < -1 ∨ r.X - r.T + (-r.d + -r.n) + r.T ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 0 1 (-1) 0 1

private theorem fact11 {r : Register} (b0 : Frame r 1 false 0) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact12 {r : Register} (b0 : Frame r 1 false 0) :
    r.S + r.T - r.M < 1 + (r.X - r.M + -r.n) ∨ r.X - r.M + -r.n - (r.S + r.T - r.M) < -1 ∨ r.Y - r.M + (r.d + r.n) - 1 + 2 * r.T ≤ 0 ∨ r.M ≤ r.Y - r.M + (r.d + r.n) - 1 + 2 * r.T := by
  normalize_fact gap b0 5 3 (-1) 0 0

private theorem fact13 {r : Register} (b0 : Frame r 1 false 0) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.X - r.M < r.S + r.T - r.M + r.n ∨ r.Y - r.M + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - r.M + (r.d + r.n) - 1 := by
  normalize_fact gap b0 5 3 0 0 0

private theorem fact14 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact15 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact16 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact17 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact18 {r : Register} (b0 : Yes r 1 false 0 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact19 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact20 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact22 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : No r 1 false 0 6 1) :
    r.M < r.Y - (2 * (r.S + r.T) - r.M) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact25 {r : Register} (b0 : No r 1 false 0 6 2) :
    r.X < r.M + 1 := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact27 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact28 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact29 {r : Register} (b0 : No r 1 false 0 6 3) :
    r.M + r.n < r.X - (r.M + 1) := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y - r.M + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact34 {r : Register} (b0 : Frame r 1 false 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact35 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : No r 1 false 0 6 0) :
    r.Y - (2 * (r.S + r.T) - r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact38 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact39 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact40 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact41 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact43 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact45 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact46 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact47 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact48 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - 2 * r.T + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact49 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact50 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact51 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M < 4 + r.X ∨ 4 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact52 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact53 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + 1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact54 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact55 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - r.M + 2 * r.n) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - r.M + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact56 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact57 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) - r.M < r.Y := by
  normalize_fact b0 6

private theorem fact58 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact59 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact60 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact61 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact62 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact63 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact64 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact65 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact66 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact67 {r : Register} (b0 : No r 1 false 1 6 0) :
    r.Y - (2 * (r.S + r.T) - r.M) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact69 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact70 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact73 {r : Register} (b0 : Yes r 1 false 1 4) :
    -2 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact75 {r : Register} (b0 : Yes r 1 false 1 4) :
    0 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact76 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact77 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact78 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact79 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : No r 1 false 1 6 1) :
    r.M < r.Y - (2 * (r.S + r.T) - r.M) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact82 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact83 {r : Register} (b0 : No r 1 false 1 6 2) :
    r.X < r.M + 1 := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : No r 1 false 1 6 3) :
    r.M + r.n < r.X - (r.M + 1) := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact86 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact88 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact90 {r : Register} (b0 : Yes r 1 false 1 4) :
    -3 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact91 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact92 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact94 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact95 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact96 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact97 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact98 {r : Register} (b0 : Yes r 1 false 1 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact99 {r : Register} (b0 : Yes r 1 false 1 3) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact100 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact101 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact102 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact103 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact104 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d < 1 := by
  normalize_fact b0 5

private theorem fact105 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact106 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) - r.M < r.Y := by
  normalize_fact b0 6

private theorem fact107 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact108 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact109 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact110 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact111 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact112 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact113 {r : Register} (b0 : No r 1 false 2 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact114 {r : Register} (b0 : No r 1 false 2 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact115 {r : Register} (b0 : No r 1 false 2 6 0) :
    r.Y - (2 * (r.S + r.T) - r.M) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact117 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact118 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact119 {r : Register} (b0 : Yes r 1 false 2 4) :
    -3 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact120 {r : Register} (b0 : Yes r 1 false 2 4) :
    -2 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact121 {r : Register} (b0 : Yes r 1 false 2 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact122 {r : Register} (b0 : Yes r 1 false 2 4) :
    0 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact123 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact124 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : No r 1 false 2 6 1) :
    r.M < r.Y - (2 * (r.S + r.T) - r.M) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact126 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact127 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact128 {r : Register} (b0 : No r 1 false 2 6 2) :
    r.X < r.M + 1 := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact130 {r : Register} (b0 : No r 1 false 2 6 3) :
    r.M + r.n < r.X - (r.M + 1) := by
  normalize_fact b0 0

private theorem fact131 {r : Register} (b0 : Frame r 1 false 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact132 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact133 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact134 {r : Register} (b0 : No r 1 false 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact135 {r : Register} (b0 : Frame r 1 false 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact136 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact137 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact138 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact139 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact140 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact141 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact142 {r : Register} (b0 : Frame r 1 false 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact143 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact144 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T - r.M + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact145 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact146 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact147 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact148 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact149 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact150 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact151 {r : Register} (b0 : Yes r 1 false 2 3) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact152 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact153 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact154 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact155 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) - r.M < r.Y := by
  normalize_fact b0 6

private theorem fact156 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact157 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact158 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact159 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact160 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact161 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact162 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact163 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact164 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact165 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact166 {r : Register} (b0 : Frame r 1 true 0) :
    r.S < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact167 {r : Register} (b0 : Frame r 1 true 0) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact168 {r : Register} (b0 : Frame r 1 true 0) :
    r.S + r.T - r.M < 1 + (r.X - r.M + r.n) ∨ r.X - r.M + r.n - (r.S + r.T - r.M) < -1 ∨ r.Y - r.M + (-r.d - r.n) - 1 + 2 * r.T ≤ 0 ∨ r.M ≤ r.Y - r.M + (-r.d - r.n) - 1 + 2 * r.T := by
  normalize_fact gap b0 5 3 (-1) 0 0

private theorem fact169 {r : Register} (b0 : No r 1 true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact170 {r : Register} (b0 : No r 1 true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact171 {r : Register} (b0 : No r 1 true 0 6 0) :
    r.Y - (2 * (r.S + r.T) - r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact172 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact173 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact174 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact175 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact176 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact177 {r : Register} (b0 : Yes r 1 true 0 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact178 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 4) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact180 {r : Register} (b0 : No r 1 true 0 6 1) :
    r.M < r.Y - (2 * (r.S + r.T) - r.M) := by
  normalize_fact b0 0

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact182 {r : Register} (b0 : No r 1 true 0 6 2) :
    r.X - (r.M + 1) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact183 {r : Register} (b0 : Yes r 1 true 0 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact184 {r : Register} (b0 : Frame r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact185 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact186 {r : Register} (b0 : No r 1 true 0 6 3) :
    r.M < r.X - (r.M + 1) + r.n := by
  normalize_fact b0 0

private theorem fact187 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact188 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - r.M + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact189 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact190 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact191 {r : Register} (b0 : No r 1 true 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact192 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact193 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 6

private theorem fact194 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact195 {r : Register} (b0 : Frame r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact196 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact197 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T - r.M - (r.X - r.M + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < 1 - (r.Y - r.M + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact198 {r : Register} (b0 : Yes r 1 true 0 4) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact199 {r : Register} (b0 : Frame r 1 true 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact200 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact201 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact202 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact203 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact204 {r : Register} (b0 : Frame r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact205 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact206 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact207 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact208 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact209 {r : Register} (b0 : Yes r 1 true 0 3) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact210 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact211 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact212 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact213 {r : Register} (b0 : Yes r 1 true 0 4) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact214 {r : Register} (b0 : Yes r 1 true 0 4) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact215 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact216 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact217 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact218 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.X - (r.M + 1) + (r.d + -r.n) ∨ r.X - (r.M + 1) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - r.M) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - r.M) + 2 * r.d := by
  normalize_fact gap b0 6 2 0 0 0

private theorem fact219 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - r.M + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 7

private theorem fact220 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact221 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact222 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact223 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact224 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact225 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact226 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact227 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact228 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact229 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact230 {r : Register} (b0 : Frame r 1 true 1) :
    r.S < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact231 {r : Register} (b0 : Frame r 1 true 1) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact232 {r : Register} (b0 : Frame r 1 true 1) :
    r.S + r.T - r.M < 1 + (r.X - r.M + r.n) ∨ r.X - r.M + r.n - (r.S + r.T - r.M) < -1 ∨ r.Y - r.M + (-r.d - r.n) - 1 + 2 * r.T ≤ 0 ∨ r.M ≤ r.Y - r.M + (-r.d - r.n) - 1 + 2 * r.T := by
  normalize_fact gap b0 5 3 (-1) 0 0

private theorem fact233 {r : Register} (b0 : No r 1 true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact234 {r : Register} (b0 : No r 1 true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact235 {r : Register} (b0 : No r 1 true 1 6 0) :
    r.Y - (2 * (r.S + r.T) - r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact236 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact237 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact238 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact239 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact240 {r : Register} (b0 : Yes r 1 true 1 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact241 {r : Register} (b0 : Yes r 1 true 1 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact242 {r : Register} (b0 : Yes r 1 true 1 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact243 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact244 {r : Register} (b0 : Yes r 1 true 1 4) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact245 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact246 {r : Register} (b0 : No r 1 true 1 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact247 {r : Register} (b0 : No r 1 true 1 6 1) :
    r.M < r.Y - (2 * (r.S + r.T) - r.M) := by
  normalize_fact b0 0

private theorem fact248 {r : Register} (b0 : No r 1 true 1 6 2) :
    r.X - (r.M + 1) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact249 {r : Register} (b0 : No r 1 true 1 6 3) :
    r.M < r.X - (r.M + 1) + r.n := by
  normalize_fact b0 0

private theorem fact250 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - r.M + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact251 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact252 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 6

private theorem fact253 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact254 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact255 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T - r.M - (r.X - r.M + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < 1 - (r.Y - r.M + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact256 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact257 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact258 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact259 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact260 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact261 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact262 {r : Register} (b0 : Yes r 1 true 1 3) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact263 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact264 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact265 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact266 {r : Register} (b0 : Yes r 1 true 1 4) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact267 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact268 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.Y < 1 ∨ r.S + r.T - r.M < 1 - (r.X - r.M) := by
  normalize_fact b0 6

private theorem fact269 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact270 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.X - (r.M + 1) + (r.d + -r.n) ∨ r.X - (r.M + 1) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - r.M) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - r.M) + 2 * r.d := by
  normalize_fact gap b0 6 2 0 0 0

private theorem fact271 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - r.M + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 7

private theorem fact272 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact273 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact274 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact275 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact276 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact277 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact278 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact279 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact280 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact281 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact282 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact283 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact284 {r : Register} (b0 : Frame r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact285 {r : Register} (b0 : Frame r 1 true 2) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 1 ∨ r.X - r.M + r.d - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - r.M + r.d - r.T := by
  normalize_fact gap b0 5 0 1 (-1) 1

private theorem fact286 {r : Register} (b0 : Frame r 1 true 2) :
    r.S + r.T - r.M < 1 + (r.X - r.M + (r.d + -r.n)) ∨ r.X - r.M + (r.d + -r.n) - (r.S + r.T - r.M) < -1 ∨ r.Y - r.M + 2 * r.d - 1 + 2 * r.T ≤ 0 ∨ r.M ≤ r.Y - r.M + 2 * r.d - 1 + 2 * r.T := by
  normalize_fact gap b0 5 3 (-1) 0 0

private theorem fact287 {r : Register} (b0 : Frame r 1 true 2) :
    r.S + r.T - r.M < r.X - r.M + (r.d + -r.n) ∨ r.X - r.M + (r.d + -r.n) < r.S + r.T - r.M ∨ r.Y - r.M + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y - r.M + 2 * r.d - 1 := by
  normalize_fact gap b0 5 3 0 0 0

private theorem fact288 {r : Register} (b0 : No r 1 true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T - r.M < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact289 {r : Register} (b0 : No r 1 true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact290 {r : Register} (b0 : No r 1 true 2 6 0) :
    r.Y - (2 * (r.S + r.T) - r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact291 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact292 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact293 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact294 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - r.T + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact295 {r : Register} (b0 : Yes r 1 true 2 4) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact296 {r : Register} (b0 : Yes r 1 true 2 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact297 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact298 {r : Register} (b0 : Yes r 1 true 2 4) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact299 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact300 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact301 {r : Register} (b0 : No r 1 true 2 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact302 {r : Register} (b0 : No r 1 true 2 6 1) :
    r.M < r.Y - (2 * (r.S + r.T) - r.M) := by
  normalize_fact b0 0

private theorem fact303 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - r.M + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact304 {r : Register} (b0 : No r 1 true 2 6 2) :
    r.X - (r.M + 1) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact305 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact306 {r : Register} (b0 : No r 1 true 2 6 3) :
    r.M < r.X - (r.M + 1) + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact307 {r : Register} (b0 : Frame r 1 true 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact308 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact309 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - r.M + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact310 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - r.M + r.n < 0 ∨ 0 < r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact311 {r : Register} (b0 : Frame r 1 true 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact312 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact313 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T - r.M < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact314 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact315 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact316 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact317 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact318 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact319 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact320 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact321 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact322 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact323 {r : Register} (b0 : Yes r 1 true 2 3) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact324 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact325 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact326 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact327 {r : Register} (b0 : Yes r 1 true 2 4) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact328 {r : Register} (b0 : Yes r 1 true 2 4) :
    -2 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact329 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact330 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.Y < 1 ∨ r.S + r.T - r.M < 1 - (r.X - r.M) := by
  normalize_fact b0 6

private theorem fact331 {r : Register} (b0 : Yes r 1 true 2 4) :
    0 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact332 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact333 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y - (r.M + 1) < 2 * r.S - r.M ∨ r.X ≤ r.T := by
  normalize_fact b0 1 5

private theorem fact334 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - r.M + r.n < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact335 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact336 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact337 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact338 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact339 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact340 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact341 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact342 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact343 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact344 {r : Register} (b0 : No r (-1) false 0 6 0) :
    r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact345 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact347 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact348 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact350 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact351 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact354 {r : Register} (b0 : No r (-1) false 0 6 1) :
    r.M < r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact355 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact356 {r : Register} (b0 : No r (-1) false 0 6 2) :
    r.S + r.X + 1 < r.S + r.T - r.M := by
  normalize_fact b0 0

private theorem fact357 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact358 {r : Register} (b0 : No r (-1) false 0 6 3) :
    r.M + r.n < r.X - (-r.S + (r.S + r.T - r.M + -1)) := by
  normalize_fact b0 0

private theorem fact359 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact360 {r : Register} (b0 : Frame r (-1) false 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact361 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact362 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact363 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact364 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact365 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact366 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact367 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact368 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact369 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M < r.S + r.X ∨ r.S + r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact370 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X ≤ 4 + (-r.S + r.M) := by
  normalize_fact b0 0

private theorem fact371 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X - (-r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact372 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact373 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact374 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact375 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact376 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact377 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact378 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y - r.M + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact379 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact380 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact381 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact382 {r : Register} (b0 : Yes r (-1) false 0 3) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact383 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact384 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X + r.S < 4 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact385 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X + r.S < 3 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact386 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X + r.S < 2 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact387 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X + r.S < 1 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact388 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - (-2 + r.M + 1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact389 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact390 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - r.M + 2 * r.n) < 1 ∨ r.S + r.T - r.M < r.X - (-r.S + r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact391 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M + r.n < r.X - (-r.S + (r.S + r.T - r.M + -1)) ∨ r.X - (-r.S + (r.S + r.T - r.M + -1)) < r.M + r.n ∨ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d + r.n) := by
  normalize_fact gap b0 6 3 0 0 0

private theorem fact392 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact393 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact394 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact395 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact396 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact397 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact398 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact399 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact400 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact401 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact402 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact403 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M < r.S + r.X ∨ r.S + r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact404 {r : Register} (b0 : Frame r (-1) false 1) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 0 0

private theorem fact405 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 5

private theorem fact406 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 6

private theorem fact407 {r : Register} (b0 : No r (-1) false 1 6 0) :
    r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact408 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact409 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact410 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact411 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact412 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact413 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact414 {r : Register} (b0 : No r (-1) false 1 6 1) :
    r.M < r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact415 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact416 {r : Register} (b0 : No r (-1) false 1 6 2) :
    r.S + r.X + 1 < r.S + r.T - r.M := by
  normalize_fact b0 0

private theorem fact417 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact418 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -2 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact419 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact420 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact421 {r : Register} (b0 : No r (-1) false 1 6 3) :
    r.M + r.n < r.X - (-r.S + (r.S + r.T - r.M + -1)) := by
  normalize_fact b0 0

private theorem fact422 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact423 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact424 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact425 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact426 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < r.M ∨ r.X - (-r.S + r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (-r.S + r.M) + r.d := by
  normalize_fact gap b0 0 1 0 0 0

private theorem fact427 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X ≤ 4 + (-r.S + r.M) := by
  normalize_fact b0 0

private theorem fact428 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X - (-r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact429 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact430 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact431 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact432 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact433 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact434 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact435 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact436 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact437 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact438 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact439 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact440 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - r.M + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - (-r.S + r.M) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact441 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact442 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X + r.S < 1 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact443 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M + r.n < r.X - (-r.S + (r.S + r.T - r.M + -1)) ∨ r.X - (-r.S + (r.S + r.T - r.M + -1)) < r.M + r.n ∨ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d + r.n) := by
  normalize_fact gap b0 6 3 0 0 0

private theorem fact444 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact445 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) < 1 + (2 * r.S - r.M) ∨ r.T ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 1 4

private theorem fact446 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X + r.S < 2 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact447 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact448 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact449 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact450 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact451 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact452 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact453 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact454 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact455 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M < r.S + r.X ∨ r.S + r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact456 {r : Register} (b0 : Frame r (-1) false 2) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 0 0

private theorem fact457 {r : Register} (b0 : No r (-1) false 2 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 5

private theorem fact458 {r : Register} (b0 : No r (-1) false 2 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.n + r.d + (-r.S + r.M - r.X) := by
  normalize_fact b0 6

private theorem fact459 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact460 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact461 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact462 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact463 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact464 {r : Register} (b0 : No r (-1) false 2 6 1) :
    r.M < r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact465 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact466 {r : Register} (b0 : No r (-1) false 2 6 2) :
    r.S + r.X + 1 < r.S + r.T - r.M := by
  normalize_fact b0 0

private theorem fact467 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact468 {r : Register} (b0 : No r (-1) false 2 6 3) :
    r.M + r.n < r.X - (-r.S + (r.S + r.T - r.M + -1)) := by
  normalize_fact b0 0

private theorem fact469 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact470 {r : Register} (b0 : No r (-1) false 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact471 {r : Register} (b0 : No r (-1) false 2 6 0) :
    r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact472 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact473 {r : Register} (b0 : Frame r (-1) false 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact474 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X ≤ 4 + (-r.S + r.M) := by
  normalize_fact b0 0

private theorem fact475 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X - (-r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact476 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact477 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -3 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact478 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -2 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact479 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact480 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact481 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact482 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact483 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact484 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact485 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact486 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact487 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact488 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact489 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact490 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact491 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact492 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X + r.S < 1 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact493 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M + r.n < r.X - (-r.S + (r.S + r.T - r.M + -1)) ∨ r.X - (-r.S + (r.S + r.T - r.M + -1)) < r.M + r.n ∨ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d + r.n) := by
  normalize_fact gap b0 6 3 0 0 0

private theorem fact494 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact495 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact496 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact497 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact498 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact499 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact500 {r : Register} (b0 : No r (-1) true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact501 {r : Register} (b0 : No r (-1) true 0 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact502 {r : Register} (b0 : No r (-1) true 0 6 0) :
    r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact503 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact504 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact505 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact506 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact509 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact510 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact511 {r : Register} (b0 : No r (-1) true 0 6 1) :
    r.M < r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) := by
  normalize_fact b0 0

private theorem fact512 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact513 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact514 {r : Register} (b0 : No r (-1) true 0 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact515 {r : Register} (b0 : No r (-1) true 0 6 2) :
    r.X - (-r.S + (r.S + r.T - r.M + -1)) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact516 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact517 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact518 {r : Register} (b0 : No r (-1) true 0 6 3) :
    r.M < r.X - (-r.S + (r.S + r.T - r.M + -1)) + r.n := by
  normalize_fact b0 0

private theorem fact519 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact520 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact521 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact522 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact523 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact524 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact525 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact526 {r : Register} (b0 : Frame r (-1) true 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact527 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact528 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact529 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact530 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact531 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T - r.M < r.X - (-r.S + r.M) + r.n ∨ 0 < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X + r.S + r.n < 1 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact533 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact534 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact535 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact536 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact537 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact538 {r : Register} (b0 : Frame r (-1) true 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact539 {r : Register} (b0 : Frame r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact540 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact541 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact542 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact543 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact544 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact545 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact546 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact547 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact548 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact549 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact550 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact551 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact552 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact553 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact554 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact555 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact556 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact557 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact558 {r : Register} (b0 : No r (-1) true 1 6 0) :
    r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact559 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact560 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact561 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact562 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact563 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact564 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact565 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact566 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact567 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact568 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact569 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact570 {r : Register} (b0 : No r (-1) true 1 6 1) :
    r.M < r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) := by
  normalize_fact b0 0

private theorem fact571 {r : Register} (b0 : No r (-1) true 1 6 2) :
    r.X - (-r.S + (r.S + r.T - r.M + -1)) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact572 {r : Register} (b0 : No r (-1) true 1 6 3) :
    r.M < r.X - (-r.S + (r.S + r.T - r.M + -1)) + r.n := by
  normalize_fact b0 0

private theorem fact573 {r : Register} (b0 : No r (-1) true 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact574 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact575 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact576 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact577 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - (-r.S + r.M) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact578 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact579 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T - r.M < r.X - (-r.S + r.M) + r.n ∨ 0 < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact580 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact581 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X + r.S + r.n < 1 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact582 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact583 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact584 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X + r.S + r.n < 3 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact585 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X + r.S + r.n < 2 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact586 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact587 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact588 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact589 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact590 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact591 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact592 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact593 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact594 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact595 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact596 {r : Register} (b0 : Frame r (-1) true 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact597 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact598 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact599 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y - (-2 + r.M + 1) < 1 + (2 * r.S - r.M) ∨ r.T ≤ r.T - r.M + r.X := by
  normalize_fact b0 1 4

private theorem fact600 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact601 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact602 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact603 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact604 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (r.M - (r.S + r.T)) < -r.S + r.M - r.X := by
  normalize_fact b0 4

private theorem fact605 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d < -r.S + r.M - r.X := by
  normalize_fact b0 5

private theorem fact606 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (-r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact607 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact608 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact609 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact610 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.X + r.S + r.n := by
  normalize_fact b0 2 0

private theorem fact611 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X + r.S + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact612 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact613 {r : Register} (b0 : No r (-1) true 2 6 1) :
    r.M < r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) := by
  normalize_fact b0 0

private theorem fact614 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact615 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact616 {r : Register} (b0 : No r (-1) true 2 6 2) :
    r.X - (-r.S + (r.S + r.T - r.M + -1)) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact617 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact618 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact619 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact620 {r : Register} (b0 : No r (-1) true 2 6 3) :
    r.M < r.X - (-r.S + (r.S + r.T - r.M + -1)) + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact621 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X + r.S + (r.d + -r.n) < r.S + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact622 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y + r.M := by
  normalize_fact b0 0

private theorem fact623 {r : Register} (b0 : No r (-1) true 2 6 0) :
    r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact624 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact625 {r : Register} (b0 : Frame r (-1) true 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact626 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact627 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact628 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact629 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.X - (-r.S + r.M) + r.n ∨ r.X - (-r.S + r.M) + r.n < 0 ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact630 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - (-r.S + r.M) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact631 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - (-r.S + r.M) + r.n < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.n + r.d + (r.M - r.Y) := by
  normalize_fact b0 6

private theorem fact632 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - r.M + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact633 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.S + r.M) + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact634 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact635 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - r.M + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact636 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact637 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact638 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact639 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact640 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact641 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact642 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact643 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact644 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact645 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact646 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact647 {r : Register} (b0 : Frame r (-1) true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact648 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M < r.X - (-r.S + (r.S + r.T - r.M + -1)) + (r.d + -r.n) ∨ r.X - (-r.S + (r.S + r.T - r.M + -1)) + (r.d + -r.n) < r.M ∨ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M + (-1 + (2 * (r.S + r.T) - r.M - r.M))) + 2 * r.d := by
  normalize_fact gap b0 6 3 0 0 0

private theorem fact649 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.S + r.M) + (r.d + -r.n)) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - r.M + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact650 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem cell_p00_0_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h; have f9 := fact9 h
  have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h; have f13 := fact13 h
  have f14 := fact14 n; have f15 := fact15 n; have f16 := fact16 q; have f17 := fact17 q
  have f18 := fact18 p; have f19 := fact19 p; have f20 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact22 n
  have f4 := fact23 m; have f5 := fact16 q; have f6 := fact24 q; have f7 := fact17 q
  have f8 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact8 h; have f4 := fact9 h
  have f5 := fact14 n; have f6 := fact25 m; have f7 := fact17 q; have f8 := fact18 p
  have f9 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact26 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact7 h; have f6 := fact8 h; have f7 := fact27 h
  have f8 := fact28 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact13 h
  have f12 := fact14 n; have f13 := fact15 n; have f14 := fact29 m; have f15 := fact30 q
  have f16 := fact16 q; have f17 := fact17 q; have f18 := fact31 p; have f19 := fact32 p
  have f20 := fact18 p; have f21 := fact33 p; have f22 := fact19 p; have f23 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_10 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact6 h; have f3 := fact34 h
  have f4 := fact9 h; have f5 := fact35 n; have f6 := fact36 m; have f7 := fact16 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_11 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact21 h; have f1 := fact37 h; have f2 := fact1 h; have f3 := fact6 h
  have f4 := fact8 h; have f5 := fact28 h; have f6 := fact23 m; have f7 := fact16 q
  have f8 := fact24 q; have f9 := fact17 q; have f10 := fact19 p; have f11 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_12 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact34 h
  have f4 := fact9 h; have f5 := fact35 n; have f6 := fact16 q; have f7 := fact17 q
  have f8 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_13 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact27 h; have f1 := fact35 n; have f2 := fact29 m; have f3 := fact16 q
  have f4 := fact17 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_20 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact8 h
  have f4 := fact28 h; have f5 := fact38 n; have f6 := fact36 m; have f7 := fact30 q
  have f8 := fact16 q; have f9 := fact24 q; have f10 := fact17 q; have f11 := fact31 p
  have f12 := fact39 p; have f13 := fact40 p; have f14 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_22 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact8 h; have f6 := fact28 h; have f7 := fact38 n
  have f8 := fact30 q; have f9 := fact16 q; have f10 := fact24 q; have f11 := fact17 q
  have f12 := fact31 p; have f13 := fact39 p; have f14 := fact40 p; have f15 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_23 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact26 h; have f1 := fact27 h; have f2 := fact41 n; have f3 := fact29 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_30 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact2 h; have f1 := fact26 h; have f2 := fact4 h; have f3 := fact8 h
  have f4 := fact42 n; have f5 := fact17 q; have f6 := fact18 p; have f7 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_32 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact43 n; have f5 := fact25 m; have f6 := fact16 q; have f7 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact44 q; have f6 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact9 h; have f1 := fact27 h; have f2 := fact23 m; have f3 := fact44 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact29 m; have f6 := fact45 q; have f7 := fact46 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_10 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact7 h
  have f4 := fact35 n; have f5 := fact36 m; have f6 := fact46 q; have f7 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_13 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact35 n; have f6 := fact29 m; have f7 := fact46 q; have f8 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_23 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact26 h; have f1 := fact27 h; have f2 := fact41 n; have f3 := fact29 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_30 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact43 n; have f6 := fact36 m; have f7 := fact45 q; have f8 := fact46 q
  have f9 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_33 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact43 n; have f6 := fact29 m; have f7 := fact46 q; have f8 := fact31 p
  have f9 := fact33 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact8 h
  have f5 := fact47 q; have f6 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact27 h; have f1 := fact23 m; have f2 := fact48 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_10 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact35 n
  have f4 := fact36 m; have f5 := fact47 q; have f6 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_23 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact26 h; have f1 := fact27 h; have f2 := fact41 n; have f3 := fact29 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact6 h; have f6 := fact8 h; have f7 := fact9 h
  have f8 := fact14 n; have f9 := fact36 m; have f10 := fact49 q; have f11 := fact50 q
  have f12 := fact18 p; have f13 := fact33 p; have f14 := fact19 p; have f15 := fact51 p
  have f16 := fact52 p; have f17 := fact39 p; have f18 := fact40 p; have f19 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact8 h
  have f5 := fact23 m; have f6 := fact53 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact9 h
  have f9 := fact28 h; have f10 := fact14 n; have f11 := fact25 m; have f12 := fact54 q
  have f13 := fact53 q; have f14 := fact49 q; have f15 := fact50 q; have f16 := fact18 p
  have f17 := fact33 p; have f18 := fact19 p; have f19 := fact39 p; have f20 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact27 h; have f1 := fact29 m; have f2 := fact50 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_10 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact6 h
  have f4 := fact9 h; have f5 := fact35 n; have f6 := fact55 n; have f7 := fact36 m
  have f8 := fact31 p; have f9 := fact56 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_12 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact6 h
  have f4 := fact9 h; have f5 := fact35 n; have f6 := fact25 m; have f7 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_20 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact6 h; have f6 := fact8 h; have f7 := fact41 n
  have f8 := fact38 n; have f9 := fact57 n; have f10 := fact36 m; have f11 := fact49 q
  have f12 := fact50 q; have f13 := fact18 p; have f14 := fact33 p; have f15 := fact19 p
  have f16 := fact51 p; have f17 := fact52 p; have f18 := fact39 p; have f19 := fact40 p
  have f20 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_22 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact38 n; have f7 := fact25 m; have f8 := fact58 q
  have f9 := fact53 q; have f10 := fact40 p; have f11 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_30 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact34 h
  have f4 := fact9 h; have f5 := fact43 n; have f6 := fact50 q; have f7 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 0) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 0 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_0_00 h q p n
    · exact cell_p00_0_01 h q p n m
    · exact cell_p00_0_02 h q p n m
    · exact cell_p00_0_03 h q p n m
    · exact cell_p00_0_10 h q n m
    · exact cell_p00_0_11 h q p m
    · exact cell_p00_0_12 h q p n
    · exact cell_p00_0_13 h q n m
    · exact cell_p00_0_20 h q p n m
    · exact cell_p00_0_11 h q p m
    · exact cell_p00_0_22 h q p n
    · exact cell_p00_0_23 h n m
    · exact cell_p00_0_30 h q p n
    · exact cell_p00_0_11 h q p m
    · exact cell_p00_0_32 h q p n m
    · exact cell_p00_0_30 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_03 h q m
    · exact cell_p00_1_10 h q p n m
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_13 h q p n m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_23 h n m
    · exact cell_p00_1_30 h q p n m
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_10 h q p n m
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_23 h n m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_3_00 h q p n m
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_02 h q p n m
    · exact cell_p00_3_03 h q m
    · exact cell_p00_3_10 h p n m
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_12 h p n m
    · exact cell_p00_3_03 h q m
    · exact cell_p00_3_20 h q p n m
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_22 h q p n m
    · exact cell_p00_3_03 h q m
    · exact cell_p00_3_30 h q p n
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_30 h q p n
    · exact cell_p00_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact59 h; have f1 := fact60 h; have f2 := fact61 h; have f3 := fact62 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact65 n; have f7 := fact66 n
  have f8 := fact67 m; have f9 := fact68 q; have f10 := fact69 q; have f11 := fact70 q
  have f12 := fact71 q; have f13 := fact72 p; have f14 := fact73 p; have f15 := fact74 p
  have f16 := fact75 p; have f17 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_01 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact62 h; have f5 := fact63 h; have f6 := fact64 h; have f7 := fact79 n
  have f8 := fact80 m; have f9 := fact70 q; have f10 := fact71 q; have f11 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact59 h; have f1 := fact81 h; have f2 := fact78 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact63 h; have f6 := fact64 h; have f7 := fact82 h
  have f8 := fact65 n; have f9 := fact83 m; have f10 := fact69 q; have f11 := fact70 q
  have f12 := fact71 q; have f13 := fact73 p; have f14 := fact74 p; have f15 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact60 h; have f1 := fact61 h; have f2 := fact64 h; have f3 := fact66 n
  have f4 := fact84 m; have f5 := fact69 q; have f6 := fact70 q; have f7 := fact71 q
  have f8 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_10 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 1) : False := by
  have f0 := fact81 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact85 h; have f7 := fact86 n
  have f8 := fact69 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_11 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact80 m; have f7 := fact69 q
  have f8 := fact70 q; have f9 := fact71 q; have f10 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_13 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact60 h; have f1 := fact61 h; have f2 := fact64 h; have f3 := fact87 h
  have f4 := fact86 n; have f5 := fact84 m; have f6 := fact68 q; have f7 := fact69 q
  have f8 := fact70 q; have f9 := fact71 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_20 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact59 h; have f1 := fact60 h; have f2 := fact61 h; have f3 := fact63 h
  have f4 := fact64 h; have f5 := fact88 n; have f6 := fact89 n; have f7 := fact67 m
  have f8 := fact68 q; have f9 := fact69 q; have f10 := fact70 q; have f11 := fact90 p
  have f12 := fact76 p; have f13 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_22 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) : False := by
  have f0 := fact77 h; have f1 := fact59 h; have f2 := fact81 h; have f3 := fact78 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact63 h; have f7 := fact64 h
  have f8 := fact82 h; have f9 := fact89 n; have f10 := fact69 q; have f11 := fact70 q
  have f12 := fact71 q; have f13 := fact74 p; have f14 := fact76 p; have f15 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_23 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact88 n; have f7 := fact84 m
  have f8 := fact70 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_30 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact62 h; have f5 := fact63 h; have f6 := fact64 h; have f7 := fact85 h
  have f8 := fact92 n; have f9 := fact93 n; have f10 := fact69 q; have f11 := fact71 q
  have f12 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_32 {r : Register} (h : Frame r 1 false 1) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact85 h; have f7 := fact92 n
  have f8 := fact83 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_33 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact60 h; have f1 := fact61 h; have f2 := fact64 h; have f3 := fact93 n
  have f4 := fact84 m; have f5 := fact69 q; have f6 := fact70 q; have f7 := fact71 q
  have f8 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact63 h
  have f4 := fact64 h; have f5 := fact82 h; have f6 := fact94 q; have f7 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact62 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact82 h; have f7 := fact84 m
  have f8 := fact95 q; have f9 := fact96 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact97 q; have f7 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact78 h; have f1 := fact60 h; have f2 := fact61 h; have f3 := fact63 h
  have f4 := fact64 h; have f5 := fact84 m; have f6 := fact98 q; have f7 := fact97 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact59 h; have f1 := fact81 h; have f2 := fact78 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact63 h; have f6 := fact64 h; have f7 := fact65 n
  have f8 := fact67 m; have f9 := fact99 q; have f10 := fact100 q; have f11 := fact101 q
  have f12 := fact102 p; have f13 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_01 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact81 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact80 m; have f7 := fact103 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact77 h; have f1 := fact59 h; have f2 := fact81 h; have f3 := fact78 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact63 h; have f7 := fact64 h
  have f8 := fact65 n; have f9 := fact83 m; have f10 := fact99 q; have f11 := fact103 q
  have f12 := fact100 q; have f13 := fact101 q; have f14 := fact102 p; have f15 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact78 h; have f1 := fact60 h; have f2 := fact61 h; have f3 := fact63 h
  have f4 := fact64 h; have f5 := fact84 m; have f6 := fact100 q; have f7 := fact101 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_10 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact81 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact85 h; have f7 := fact86 n
  have f8 := fact104 n; have f9 := fact67 m; have f10 := fact101 q; have f11 := fact105 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_12 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact78 h; have f1 := fact60 h; have f2 := fact61 h; have f3 := fact62 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact85 h; have f7 := fact86 n
  have f8 := fact83 m; have f9 := fact105 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_20 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact81 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact89 n; have f7 := fact106 n
  have f8 := fact67 m; have f9 := fact99 q; have f10 := fact100 q; have f11 := fact101 q
  have f12 := fact102 p; have f13 := fact91 p; have f14 := fact105 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_22 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact81 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact82 h; have f7 := fact85 h
  have f8 := fact89 n; have f9 := fact83 m; have f10 := fact107 q; have f11 := fact91 p
  have f12 := fact105 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_30 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 5 3) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact85 h; have f7 := fact92 n
  have f8 := fact101 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_32 {r : Register} (h : Frame r 1 false 1) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact77 h; have f1 := fact78 h; have f2 := fact60 h; have f3 := fact61 h
  have f4 := fact63 h; have f5 := fact64 h; have f6 := fact85 h; have f7 := fact92 n
  have f8 := fact83 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 1) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 1 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_0_00 h q p n m
    · exact cell_p01_0_01 h q p n m
    · exact cell_p01_0_02 h q p n m
    · exact cell_p01_0_03 h q p n m
    · exact cell_p01_0_10 h q n
    · exact cell_p01_0_11 h q p m
    · exact cell_p01_0_10 h q n
    · exact cell_p01_0_13 h q n m
    · exact cell_p01_0_20 h q p n m
    · exact cell_p01_0_11 h q p m
    · exact cell_p01_0_22 h q p n
    · exact cell_p01_0_23 h q n m
    · exact cell_p01_0_30 h q p n
    · exact cell_p01_0_11 h q p m
    · exact cell_p01_0_32 h n m
    · exact cell_p01_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_3_00 h q p n m
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_02 h q p n m
    · exact cell_p01_3_03 h q m
    · exact cell_p01_3_10 h q p n m
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_12 h p n m
    · exact cell_p01_3_03 h q m
    · exact cell_p01_3_20 h q p n m
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_22 h q p n m
    · exact cell_p01_3_03 h q m
    · exact cell_p01_3_30 h q n
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_32 h n m
    · exact cell_p01_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact111 h
  have f4 := fact112 h; have f5 := fact113 n; have f6 := fact114 n; have f7 := fact115 m
  have f8 := fact116 q; have f9 := fact117 q; have f10 := fact118 p; have f11 := fact119 p
  have f12 := fact120 p; have f13 := fact121 p; have f14 := fact122 p; have f15 := fact123 p
  have f16 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact111 h; have f3 := fact125 m
  have f4 := fact126 q; have f5 := fact116 q; have f6 := fact117 q; have f7 := fact118 p
  have f8 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact111 h
  have f4 := fact127 h; have f5 := fact112 h; have f6 := fact113 n; have f7 := fact128 m
  have f8 := fact126 q; have f9 := fact116 q; have f10 := fact117 q; have f11 := fact118 p
  have f12 := fact129 p; have f13 := fact120 p; have f14 := fact121 p; have f15 := fact123 p
  have f16 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact109 h; have f1 := fact110 h; have f2 := fact111 h; have f3 := fact112 h
  have f4 := fact114 n; have f5 := fact130 m; have f6 := fact116 q; have f7 := fact117 q
  have f8 := fact122 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact131 h; have f2 := fact132 h; have f3 := fact111 h
  have f4 := fact133 h; have f5 := fact134 n; have f6 := fact115 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_12 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact109 h; have f3 := fact135 h
  have f4 := fact136 h; have f5 := fact134 n; have f6 := fact126 q; have f7 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_13 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact137 h; have f1 := fact134 n; have f2 := fact130 m; have f3 := fact126 q
  have f4 := fact117 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_20 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  have f0 := fact138 h; have f1 := fact108 h; have f2 := fact109 h; have f3 := fact111 h
  have f4 := fact139 n; have f5 := fact126 q; have f6 := fact116 q; have f7 := fact117 q
  have f8 := fact118 p; have f9 := fact123 p; have f10 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_23 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact138 h; have f1 := fact137 h; have f2 := fact141 n; have f3 := fact130 m
  have f4 := fact126 q; have f5 := fact118 p; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_30 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  have f0 := fact138 h; have f1 := fact142 h; have f2 := fact132 h; have f3 := fact109 h
  have f4 := fact133 h; have f5 := fact136 h; have f6 := fact143 n; have f7 := fact144 n
  have f8 := fact117 q; have f9 := fact122 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_32 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact109 h; have f3 := fact135 h
  have f4 := fact136 h; have f5 := fact143 n; have f6 := fact128 m; have f7 := fact126 q
  have f8 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_33 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact138 h; have f1 := fact109 h; have f2 := fact144 n; have f3 := fact130 m
  have f4 := fact116 q; have f5 := fact117 q; have f6 := fact122 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact111 h; have f3 := fact133 h
  have f4 := fact127 h; have f5 := fact145 q; have f6 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact125 m; have f3 := fact145 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact111 h; have f3 := fact133 h
  have f4 := fact127 h; have f5 := fact130 m; have f6 := fact146 q; have f7 := fact147 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact131 h; have f2 := fact132 h; have f3 := fact111 h
  have f4 := fact133 h; have f5 := fact134 n; have f6 := fact115 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_13 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact111 h; have f3 := fact133 h
  have f4 := fact127 h; have f5 := fact134 n; have f6 := fact130 m; have f7 := fact147 q
  have f8 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_23 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact148 h; have f1 := fact137 h; have f2 := fact141 n; have f3 := fact130 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_30 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact111 h; have f3 := fact133 h
  have f4 := fact127 h; have f5 := fact143 n; have f6 := fact115 m; have f7 := fact146 q
  have f8 := fact147 q; have f9 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_33 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact111 h; have f3 := fact133 h
  have f4 := fact127 h; have f5 := fact143 n; have f6 := fact130 m; have f7 := fact147 q
  have f8 := fact118 p; have f9 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact109 h; have f3 := fact111 h
  have f4 := fact133 h; have f5 := fact149 q; have f6 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact137 h; have f1 := fact125 m; have f2 := fact150 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact131 h; have f2 := fact132 h; have f3 := fact111 h
  have f4 := fact133 h; have f5 := fact134 n; have f6 := fact115 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_23 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact148 h; have f1 := fact137 h; have f2 := fact141 n; have f3 := fact130 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 5 0) : False := by
  have f0 := fact138 h; have f1 := fact110 h; have f2 := fact148 h; have f3 := fact111 h
  have f4 := fact112 h; have f5 := fact113 n; have f6 := fact151 q; have f7 := fact152 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact109 h; have f3 := fact111 h
  have f4 := fact133 h; have f5 := fact125 m; have f6 := fact153 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact138 h; have f1 := fact110 h; have f2 := fact148 h; have f3 := fact111 h
  have f4 := fact112 h; have f5 := fact113 n; have f6 := fact128 m; have f7 := fact151 q
  have f8 := fact152 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact137 h; have f1 := fact130 m; have f2 := fact152 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact131 h; have f2 := fact132 h; have f3 := fact111 h
  have f4 := fact133 h; have f5 := fact134 n; have f6 := fact115 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_12 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact138 h; have f1 := fact132 h; have f2 := fact109 h; have f3 := fact133 h
  have f4 := fact136 h; have f5 := fact134 n; have f6 := fact128 m; have f7 := fact154 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_20 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact111 h; have f3 := fact139 n
  have f4 := fact155 n; have f5 := fact115 m; have f6 := fact156 q; have f7 := fact153 q
  have f8 := fact157 q; have f9 := fact152 q; have f10 := fact123 p; have f11 := fact140 p
  have f12 := fact154 p; have f13 := fact158 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_22 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact109 h; have f3 := fact111 h
  have f4 := fact133 h; have f5 := fact127 h; have f6 := fact139 n; have f7 := fact128 m
  have f8 := fact156 q; have f9 := fact153 q; have f10 := fact140 p; have f11 := fact154 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_30 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  have f0 := fact108 h; have f1 := fact132 h; have f2 := fact109 h; have f3 := fact135 h
  have f4 := fact136 h; have f5 := fact143 n; have f6 := fact152 q; have f7 := fact124 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 2) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 2 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_0_00 h q p n m
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_02 h q p n m
    · exact cell_p02_0_03 h q p n m
    · exact cell_p02_0_10 h n m
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_12 h q p n
    · exact cell_p02_0_13 h q n m
    · exact cell_p02_0_20 h q p n
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_20 h q p n
    · exact cell_p02_0_23 h q p n m
    · exact cell_p02_0_30 h q p n
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_32 h q p n m
    · exact cell_p02_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_03 h q m
    · exact cell_p02_1_10 h n m
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_13 h q p n m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_23 h n m
    · exact cell_p02_1_30 h q p n m
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_10 h n m
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_23 h n m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_3_00 h q n
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_02 h q n m
    · exact cell_p02_3_03 h q m
    · exact cell_p02_3_10 h n m
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_12 h p n m
    · exact cell_p02_3_03 h q m
    · exact cell_p02_3_20 h q p n m
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_22 h q p n m
    · exact cell_p02_3_03 h q m
    · exact cell_p02_3_30 h q p n
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_30 h q p n
    · exact cell_p02_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact164 h; have f6 := fact165 h; have f7 := fact166 h
  have f8 := fact167 h; have f9 := fact168 h; have f10 := fact169 n; have f11 := fact170 n
  have f12 := fact171 m; have f13 := fact172 q; have f14 := fact173 q; have f15 := fact174 p
  have f16 := fact175 p; have f17 := fact176 p; have f18 := fact177 p; have f19 := fact178 p
  have f20 := fact179 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact163 h; have f3 := fact180 m
  have f4 := fact172 q; have f5 := fact181 q; have f6 := fact173 q; have f7 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact163 h; have f3 := fact182 m
  have f4 := fact172 q; have f5 := fact181 q; have f6 := fact173 q; have f7 := fact174 p
  have f8 := fact183 p; have f9 := fact176 p; have f10 := fact178 p; have f11 := fact179 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact159 h; have f1 := fact184 h; have f2 := fact160 h; have f3 := fact185 h
  have f4 := fact162 h; have f5 := fact163 h; have f6 := fact166 h; have f7 := fact167 h
  have f8 := fact169 n; have f9 := fact170 n; have f10 := fact186 m; have f11 := fact187 q
  have f12 := fact172 q; have f13 := fact173 q; have f14 := fact174 p; have f15 := fact177 p
  have f16 := fact188 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact189 h; have f1 := fact190 h; have f2 := fact163 h; have f3 := fact191 n
  have f4 := fact171 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_12 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 1) : False := by
  have f0 := fact192 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact190 h
  have f4 := fact163 h; have f5 := fact164 h; have f6 := fact191 n; have f7 := fact172 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_13 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact165 h; have f1 := fact191 n; have f2 := fact186 m; have f3 := fact172 q
  have f4 := fact173 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_20 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact163 h
  have f4 := fact164 h; have f5 := fact165 h; have f6 := fact193 n; have f7 := fact171 m
  have f8 := fact172 q; have f9 := fact174 p; have f10 := fact175 p; have f11 := fact176 p
  have f12 := fact178 p; have f13 := fact179 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact189 h; have f1 := fact159 h; have f2 := fact185 h; have f3 := fact162 h
  have f4 := fact194 n; have f5 := fact186 m; have f6 := fact187 q; have f7 := fact172 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_30 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact189 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact161 h
  have f4 := fact190 h; have f5 := fact162 h; have f6 := fact163 h; have f7 := fact164 h
  have f8 := fact165 h; have f9 := fact195 h; have f10 := fact166 h; have f11 := fact196 n
  have f12 := fact197 n; have f13 := fact171 m; have f14 := fact187 q; have f15 := fact172 q
  have f16 := fact173 q; have f17 := fact174 p; have f18 := fact198 p; have f19 := fact183 p
  have f20 := fact176 p; have f21 := fact177 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_32 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact192 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact199 h
  have f4 := fact164 h; have f5 := fact196 n; have f6 := fact182 m; have f7 := fact172 q
  have f8 := fact174 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_33 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact166 h; have f6 := fact197 n; have f7 := fact186 m
  have f8 := fact187 q; have f9 := fact172 q; have f10 := fact173 q; have f11 := fact174 p
  have f12 := fact177 p; have f13 := fact188 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact192 h; have f1 := fact160 h; have f2 := fact190 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact200 q; have f6 := fact174 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact164 h; have f1 := fact165 h; have f2 := fact180 m; have f3 := fact200 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact192 h; have f1 := fact160 h; have f2 := fact190 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact186 m; have f6 := fact201 q; have f7 := fact202 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact189 h; have f1 := fact190 h; have f2 := fact163 h; have f3 := fact191 n
  have f4 := fact171 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_13 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact192 h; have f1 := fact160 h; have f2 := fact190 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact191 n; have f6 := fact186 m; have f7 := fact202 q
  have f8 := fact203 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact189 h; have f1 := fact159 h; have f2 := fact204 h; have f3 := fact190 h
  have f4 := fact162 h; have f5 := fact163 h; have f6 := fact195 h; have f7 := fact194 n
  have f8 := fact186 m; have f9 := fact201 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_30 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact192 h; have f1 := fact160 h; have f2 := fact190 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact196 n; have f6 := fact171 m; have f7 := fact201 q
  have f8 := fact202 q; have f9 := fact174 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact192 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact190 h
  have f4 := fact163 h; have f5 := fact205 q; have f6 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact165 h; have f1 := fact180 m; have f2 := fact206 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact189 h; have f1 := fact190 h; have f2 := fact163 h; have f3 := fact191 n
  have f4 := fact171 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact189 h; have f1 := fact159 h; have f2 := fact185 h; have f3 := fact162 h
  have f4 := fact194 n; have f5 := fact186 m; have f6 := fact207 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact164 h; have f6 := fact165 h; have f7 := fact169 n
  have f8 := fact171 m; have f9 := fact208 q; have f10 := fact209 q; have f11 := fact210 q
  have f12 := fact211 q; have f13 := fact177 p; have f14 := fact203 p; have f15 := fact178 p
  have f16 := fact212 p; have f17 := fact213 p; have f18 := fact214 p; have f19 := fact215 p
  have f20 := fact179 p; have f21 := fact188 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact204 h; have f3 := fact163 h
  have f4 := fact180 m; have f5 := fact216 q; have f6 := fact211 q; have f7 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact195 h; have f6 := fact182 m; have f7 := fact209 q
  have f8 := fact216 q; have f9 := fact210 q; have f10 := fact211 q; have f11 := fact174 p
  have f12 := fact178 p; have f13 := fact215 p; have f14 := fact179 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact165 h; have f1 := fact186 m; have f2 := fact211 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact189 h; have f1 := fact190 h; have f2 := fact163 h; have f3 := fact191 n
  have f4 := fact171 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_12 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact163 h; have f3 := fact182 m
  have f4 := fact217 q; have f5 := fact216 q; have f6 := fact210 q; have f7 := fact211 q
  have f8 := fact174 p; have f9 := fact178 p; have f10 := fact215 p; have f11 := fact179 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_20 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 h
  have f4 := fact163 h; have f5 := fact164 h; have f6 := fact165 h; have f7 := fact218 h
  have f8 := fact193 n; have f9 := fact219 n; have f10 := fact171 m; have f11 := fact208 q
  have f12 := fact209 q; have f13 := fact210 q; have f14 := fact211 q; have f15 := fact203 p
  have f16 := fact178 p; have f17 := fact212 p; have f18 := fact213 p; have f19 := fact214 p
  have f20 := fact215 p; have f21 := fact179 p; have f22 := fact188 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_22 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact192 h; have f1 := fact160 h; have f2 := fact190 h; have f3 := fact163 h
  have f4 := fact182 m; have f5 := fact217 q; have f6 := fact179 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_30 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 5 3) : False := by
  have f0 := fact192 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact190 h
  have f4 := fact163 h; have f5 := fact164 h; have f6 := fact196 n; have f7 := fact211 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_32 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact192 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact199 h
  have f4 := fact164 h; have f5 := fact196 n; have f6 := fact182 m; have f7 := fact211 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 0) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 0 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_0_00 h q p n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_02 h q p m
    · exact cell_p10_0_03 h q p n m
    · exact cell_p10_0_10 h n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_12 h q n
    · exact cell_p10_0_13 h q n m
    · exact cell_p10_0_20 h q p n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_02 h q p m
    · exact cell_p10_0_23 h q n m
    · exact cell_p10_0_30 h q p n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_32 h q p n m
    · exact cell_p10_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_03 h q m
    · exact cell_p10_1_10 h n m
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_13 h q p n m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_23 h q n m
    · exact cell_p10_1_30 h q p n m
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_10 h n m
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_23 h q n m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_3_00 h q p n m
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_02 h q p m
    · exact cell_p10_3_03 h q m
    · exact cell_p10_3_10 h n m
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_12 h q p m
    · exact cell_p10_3_03 h q m
    · exact cell_p10_3_20 h q p n m
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_22 h q p m
    · exact cell_p10_3_03 h q m
    · exact cell_p10_3_30 h q n
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_32 h q n m
    · exact cell_p10_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact224 h; have f5 := fact225 h; have f6 := fact226 h; have f7 := fact227 h
  have f8 := fact228 h; have f9 := fact229 h; have f10 := fact230 h; have f11 := fact231 h
  have f12 := fact232 h; have f13 := fact233 n; have f14 := fact234 n; have f15 := fact235 m
  have f16 := fact236 q; have f17 := fact237 q; have f18 := fact238 q; have f19 := fact239 q
  have f20 := fact240 p; have f21 := fact241 p; have f22 := fact242 p; have f23 := fact243 p
  have f24 := fact244 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_01 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact224 h; have f5 := fact225 h; have f6 := fact226 h; have f7 := fact246 n
  have f8 := fact247 m; have f9 := fact238 q; have f10 := fact239 q; have f11 := fact243 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact248 m; have f7 := fact238 q
  have f8 := fact239 q; have f9 := fact241 p; have f10 := fact243 p; have f11 := fact244 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact221 h; have f1 := fact223 h; have f2 := fact225 h; have f3 := fact227 h
  have f4 := fact230 h; have f5 := fact231 h; have f6 := fact233 n; have f7 := fact234 n
  have f8 := fact249 m; have f9 := fact236 q; have f10 := fact237 q; have f11 := fact238 q
  have f12 := fact239 q; have f13 := fact242 p; have f14 := fact250 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_10 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 1) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact228 h; have f7 := fact251 n
  have f8 := fact237 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_11 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact247 m; have f7 := fact237 q
  have f8 := fact238 q; have f9 := fact239 q; have f10 := fact243 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_13 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 1) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact221 h; have f1 := fact223 h; have f2 := fact225 h; have f3 := fact229 h
  have f4 := fact251 n; have f5 := fact249 m; have f6 := fact236 q; have f7 := fact237 q
  have f8 := fact238 q; have f9 := fact239 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_20 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact228 h; have f7 := fact229 h
  have f8 := fact252 n; have f9 := fact235 m; have f10 := fact236 q; have f11 := fact237 q
  have f12 := fact238 q; have f13 := fact240 p; have f14 := fact241 p; have f15 := fact243 p
  have f16 := fact244 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_23 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact253 n; have f7 := fact249 m
  have f8 := fact238 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_30 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact224 h; have f5 := fact225 h; have f6 := fact226 h; have f7 := fact227 h
  have f8 := fact228 h; have f9 := fact229 h; have f10 := fact230 h; have f11 := fact254 n
  have f12 := fact255 n; have f13 := fact235 m; have f14 := fact237 q; have f15 := fact239 q
  have f16 := fact242 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_32 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact228 h; have f7 := fact254 n
  have f8 := fact248 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_33 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact221 h; have f1 := fact223 h; have f2 := fact224 h; have f3 := fact225 h
  have f4 := fact227 h; have f5 := fact229 h; have f6 := fact230 h; have f7 := fact255 n
  have f8 := fact249 m; have f9 := fact236 q; have f10 := fact237 q; have f11 := fact238 q
  have f12 := fact239 q; have f13 := fact242 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact225 h
  have f4 := fact226 h; have f5 := fact227 h; have f6 := fact229 h; have f7 := fact256 q
  have f8 := fact257 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact224 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact227 h; have f7 := fact249 m
  have f8 := fact258 q; have f9 := fact259 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact260 q; have f7 := fact243 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact223 h; have f3 := fact225 h
  have f4 := fact226 h; have f5 := fact249 m; have f6 := fact261 q; have f7 := fact260 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact224 h; have f5 := fact225 h; have f6 := fact226 h; have f7 := fact227 h
  have f8 := fact228 h; have f9 := fact229 h; have f10 := fact233 n; have f11 := fact262 q
  have f12 := fact263 q; have f13 := fact264 q; have f14 := fact242 p; have f15 := fact265 p
  have f16 := fact266 p; have f17 := fact244 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_01 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact247 m; have f7 := fact267 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact224 h; have f5 := fact225 h; have f6 := fact226 h; have f7 := fact227 h
  have f8 := fact229 h; have f9 := fact248 m; have f10 := fact262 q; have f11 := fact263 q
  have f12 := fact264 q; have f13 := fact265 p; have f14 := fact266 p; have f15 := fact244 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact223 h; have f3 := fact225 h
  have f4 := fact226 h; have f5 := fact249 m; have f6 := fact263 q; have f7 := fact264 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_10 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact228 h; have f7 := fact268 n
  have f8 := fact235 m; have f9 := fact269 q; have f10 := fact264 q; have f11 := fact257 p
  have f12 := fact244 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_12 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact225 h
  have f4 := fact226 h; have f5 := fact248 m; have f6 := fact269 q; have f7 := fact244 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_20 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact245 h; have f1 := fact220 h; have f2 := fact221 h; have f3 := fact222 h
  have f4 := fact223 h; have f5 := fact224 h; have f6 := fact225 h; have f7 := fact226 h
  have f8 := fact227 h; have f9 := fact228 h; have f10 := fact229 h; have f11 := fact270 h
  have f12 := fact252 n; have f13 := fact271 n; have f14 := fact235 m; have f15 := fact269 q
  have f16 := fact262 q; have f17 := fact267 q; have f18 := fact263 q; have f19 := fact264 q
  have f20 := fact265 p; have f21 := fact272 p; have f22 := fact266 p; have f23 := fact244 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_30 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 5 3) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact228 h; have f7 := fact254 n
  have f8 := fact264 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_32 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact245 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact228 h; have f7 := fact254 n
  have f8 := fact248 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 1) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 1 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_0_00 h q p n m
    · exact cell_p11_0_01 h q p n m
    · exact cell_p11_0_02 h q p m
    · exact cell_p11_0_03 h q p n m
    · exact cell_p11_0_10 h q n
    · exact cell_p11_0_11 h q p m
    · exact cell_p11_0_10 h q n
    · exact cell_p11_0_13 h q n m
    · exact cell_p11_0_20 h q p n m
    · exact cell_p11_0_11 h q p m
    · exact cell_p11_0_02 h q p m
    · exact cell_p11_0_23 h q n m
    · exact cell_p11_0_30 h q p n m
    · exact cell_p11_0_11 h q p m
    · exact cell_p11_0_32 h n m
    · exact cell_p11_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_3_00 h q p n
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_02 h q p m
    · exact cell_p11_3_03 h q m
    · exact cell_p11_3_10 h q p n m
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_12 h q p m
    · exact cell_p11_3_03 h q m
    · exact cell_p11_3_20 h q p n m
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_12 h q p m
    · exact cell_p11_3_03 h q m
    · exact cell_p11_3_30 h q n
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_32 h n m
    · exact cell_p11_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact275 h; have f3 := fact276 h
  have f4 := fact277 h; have f5 := fact278 h; have f6 := fact279 h; have f7 := fact280 h
  have f8 := fact281 h; have f9 := fact282 h; have f10 := fact283 h; have f11 := fact284 h
  have f12 := fact285 h; have f13 := fact286 h; have f14 := fact287 h; have f15 := fact288 n
  have f16 := fact289 n; have f17 := fact290 m; have f18 := fact291 q; have f19 := fact292 q
  have f20 := fact293 q; have f21 := fact294 q; have f22 := fact295 p; have f23 := fact296 p
  have f24 := fact297 p; have f25 := fact298 p; have f26 := fact299 p; have f27 := fact300 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact274 h; have f1 := fact276 h; have f2 := fact278 h; have f3 := fact301 n
  have f4 := fact302 m; have f5 := fact293 q; have f6 := fact294 q; have f7 := fact299 p
  have f8 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact276 h; have f3 := fact278 h
  have f4 := fact282 h; have f5 := fact301 n; have f6 := fact288 n; have f7 := fact304 m
  have f8 := fact291 q; have f9 := fact292 q; have f10 := fact293 q; have f11 := fact294 q
  have f12 := fact305 p; have f13 := fact296 p; have f14 := fact298 p; have f15 := fact299 p
  have f16 := fact300 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact275 h; have f1 := fact276 h; have f2 := fact279 h; have f3 := fact280 h
  have f4 := fact284 h; have f5 := fact285 h; have f6 := fact287 h; have f7 := fact288 n
  have f8 := fact289 n; have f9 := fact306 m; have f10 := fact291 q; have f11 := fact292 q
  have f12 := fact293 q; have f13 := fact294 q; have f14 := fact298 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_10 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact307 h
  have f4 := fact282 h; have f5 := fact308 n; have f6 := fact290 m; have f7 := fact292 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_11 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact274 h; have f1 := fact276 h; have f2 := fact278 h; have f3 := fact308 n
  have f4 := fact302 m; have f5 := fact292 q; have f6 := fact293 q; have f7 := fact294 q
  have f8 := fact299 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_12 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact307 h
  have f4 := fact282 h; have f5 := fact308 n; have f6 := fact292 q; have f7 := fact294 q
  have f8 := fact299 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_13 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact275 h; have f1 := fact276 h; have f2 := fact279 h; have f3 := fact284 h
  have f4 := fact308 n; have f5 := fact306 m; have f6 := fact291 q; have f7 := fact292 q
  have f8 := fact293 q; have f9 := fact294 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_20 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact275 h; have f1 := fact276 h; have f2 := fact277 h; have f3 := fact279 h
  have f4 := fact281 h; have f5 := fact283 h; have f6 := fact284 h; have f7 := fact309 n
  have f8 := fact310 n; have f9 := fact290 m; have f10 := fact291 q; have f11 := fact292 q
  have f12 := fact293 q; have f13 := fact294 q; have f14 := fact295 p; have f15 := fact296 p
  have f16 := fact297 p; have f17 := fact299 p; have f18 := fact300 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_21 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact274 h; have f1 := fact276 h; have f2 := fact278 h; have f3 := fact302 m
  have f4 := fact292 q; have f5 := fact293 q; have f6 := fact294 q; have f7 := fact299 p
  have f8 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_22 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact277 h
  have f4 := fact278 h; have f5 := fact279 h; have f6 := fact281 h; have f7 := fact310 n
  have f8 := fact291 q; have f9 := fact292 q; have f10 := fact293 q; have f11 := fact294 q
  have f12 := fact305 p; have f13 := fact297 p; have f14 := fact299 p; have f15 := fact300 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_23 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact309 n; have f6 := fact306 m; have f7 := fact293 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_30 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact274 h; have f1 := fact311 h; have f2 := fact275 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact283 h; have f6 := fact284 h; have f7 := fact312 n
  have f8 := fact313 n; have f9 := fact290 m; have f10 := fact291 q; have f11 := fact292 q
  have f12 := fact294 q; have f13 := fact295 p; have f14 := fact296 p; have f15 := fact297 p
  have f16 := fact298 p; have f17 := fact299 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_32 {r : Register} (h : Frame r 1 true 2) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact279 h
  have f4 := fact307 h; have f5 := fact282 h; have f6 := fact312 n; have f7 := fact304 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_33 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact275 h; have f1 := fact279 h; have f2 := fact313 n; have f3 := fact306 m
  have f4 := fact291 q; have f5 := fact292 q; have f6 := fact294 q; have f7 := fact298 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact278 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact314 q; have f6 := fact315 q; have f7 := fact299 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact282 h; have f1 := fact283 h; have f2 := fact302 m; have f3 := fact316 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact278 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact306 m; have f6 := fact314 q; have f7 := fact315 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_10 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact278 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact308 n; have f6 := fact315 q; have f7 := fact317 p
  have f8 := fact299 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_13 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact278 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact308 n; have f6 := fact306 m; have f7 := fact315 q
  have f8 := fact317 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_33 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact318 h; have f1 := fact307 h; have f2 := fact319 h; have f3 := fact280 h
  have f4 := fact316 q; have f5 := fact305 p; have f6 := fact312 n; have f7 := fact306 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact320 q; have f6 := fact299 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact283 h; have f1 := fact302 m; have f2 := fact321 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact276 h; have f3 := fact278 h
  have f4 := fact280 h; have f5 := fact282 h; have f6 := fact288 n; have f7 := fact290 m
  have f8 := fact322 q; have f9 := fact323 q; have f10 := fact324 q; have f11 := fact325 q
  have f12 := fact298 p; have f13 := fact299 p; have f14 := fact326 p; have f15 := fact327 p
  have f16 := fact328 p; have f17 := fact300 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact274 h; have f1 := fact276 h; have f2 := fact278 h; have f3 := fact302 m
  have f4 := fact329 q; have f5 := fact325 q; have f6 := fact299 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact276 h; have f3 := fact278 h
  have f4 := fact280 h; have f5 := fact282 h; have f6 := fact284 h; have f7 := fact288 n
  have f8 := fact304 m; have f9 := fact323 q; have f10 := fact329 q; have f11 := fact324 q
  have f12 := fact325 q; have f13 := fact298 p; have f14 := fact299 p; have f15 := fact326 p
  have f16 := fact327 p; have f17 := fact328 p; have f18 := fact300 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact283 h; have f1 := fact306 m; have f2 := fact325 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_10 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact276 h; have f3 := fact278 h
  have f4 := fact282 h; have f5 := fact308 n; have f6 := fact330 n; have f7 := fact290 m
  have f8 := fact324 q; have f9 := fact325 q; have f10 := fact305 p; have f11 := fact299 p
  have f12 := fact326 p; have f13 := fact300 p; have f14 := fact331 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_12 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact276 h; have f3 := fact278 h
  have f4 := fact280 h; have f5 := fact282 h; have f6 := fact308 n; have f7 := fact304 m
  have f8 := fact332 q; have f9 := fact333 q; have f10 := fact324 q; have f11 := fact325 q
  have f12 := fact305 p; have f13 := fact299 p; have f14 := fact326 p; have f15 := fact327 p
  have f16 := fact328 p; have f17 := fact300 p; have f18 := fact331 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_20 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact274 h; have f1 := fact276 h; have f2 := fact319 h; have f3 := fact278 h
  have f4 := fact280 h; have f5 := fact281 h; have f6 := fact310 n; have f7 := fact334 n
  have f8 := fact290 m; have f9 := fact322 q; have f10 := fact323 q; have f11 := fact324 q
  have f12 := fact325 q; have f13 := fact299 p; have f14 := fact326 p; have f15 := fact327 p
  have f16 := fact328 p; have f17 := fact300 p; have f18 := fact331 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_22 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact273 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact282 h; have f6 := fact310 n; have f7 := fact304 m
  have f8 := fact332 q; have f9 := fact300 p; have f10 := fact331 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_30 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact307 h
  have f4 := fact282 h; have f5 := fact312 n; have f6 := fact325 q; have f7 := fact299 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 2) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 2 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_0_00 h q p n m
    · exact cell_p12_0_01 h q p n m
    · exact cell_p12_0_02 h q p n m
    · exact cell_p12_0_03 h q p n m
    · exact cell_p12_0_10 h q n m
    · exact cell_p12_0_11 h q p n m
    · exact cell_p12_0_12 h q p n
    · exact cell_p12_0_13 h q n m
    · exact cell_p12_0_20 h q p n m
    · exact cell_p12_0_21 h q p m
    · exact cell_p12_0_22 h q p n
    · exact cell_p12_0_23 h q n m
    · exact cell_p12_0_30 h q p n m
    · exact cell_p12_0_21 h q p m
    · exact cell_p12_0_32 h n m
    · exact cell_p12_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_03 h q m
    · exact cell_p12_1_10 h q p n
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_10 h q p n
    · exact cell_p12_1_13 h q p n m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_03 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_3_00 h q p n m
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_02 h q p n m
    · exact cell_p12_3_03 h q m
    · exact cell_p12_3_10 h q p n m
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_12 h q p n m
    · exact cell_p12_3_03 h q m
    · exact cell_p12_3_20 h q p n m
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_22 h q p n m
    · exact cell_p12_3_03 h q m
    · exact cell_p12_3_30 h q p n
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_30 h q p n
    · exact cell_p12_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact337 h; have f3 := fact338 h
  have f4 := fact339 h; have f5 := fact340 h; have f6 := fact341 n; have f7 := fact342 n
  have f8 := fact343 n; have f9 := fact344 m; have f10 := fact345 q; have f11 := fact346 q
  have f12 := fact347 q; have f13 := fact348 q; have f14 := fact349 p; have f15 := fact350 p
  have f16 := fact351 p; have f17 := fact352 p; have f18 := fact353 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact338 h; have f3 := fact341 n
  have f4 := fact354 m; have f5 := fact346 q; have f6 := fact347 q; have f7 := fact348 q
  have f8 := fact353 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact336 h; have f1 := fact355 h; have f2 := fact338 h; have f3 := fact339 h
  have f4 := fact343 n; have f5 := fact356 m; have f6 := fact347 q; have f7 := fact348 q
  have f8 := fact352 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_03 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact339 h; have f1 := fact337 h; have f2 := fact349 p; have f3 := fact357 p
  have f4 := fact358 m; have f5 := fact347 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact359 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact362 n; have f6 := fact344 m; have f7 := fact346 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_11 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact335 h; have f1 := fact363 h; have f2 := fact336 h; have f3 := fact359 h
  have f4 := fact339 h; have f5 := fact340 h; have f6 := fact354 m; have f7 := fact346 q
  have f8 := fact347 q; have f9 := fact348 q; have f10 := fact364 p; have f11 := fact353 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_12 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact365 h; have f1 := fact362 n; have f2 := fact356 m; have f3 := fact346 q
  have f4 := fact347 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_13 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) : False := by
  have f0 := fact366 h; have f1 := fact336 h; have f2 := fact337 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact362 n; have f6 := fact346 q; have f7 := fact347 q
  have f8 := fact353 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_20 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact337 h; have f3 := fact367 h
  have f4 := fact338 h; have f5 := fact368 h; have f6 := fact339 h; have f7 := fact361 h
  have f8 := fact340 h; have f9 := fact369 h; have f10 := fact370 n; have f11 := fact371 n
  have f12 := fact344 m; have f13 := fact345 q; have f14 := fact346 q; have f15 := fact347 q
  have f16 := fact348 q; have f17 := fact349 p; have f18 := fact350 p; have f19 := fact351 p
  have f20 := fact352 p; have f21 := fact364 p; have f22 := fact353 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_22 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact336 h; have f1 := fact337 h; have f2 := fact367 h; have f3 := fact368 h
  have f4 := fact339 h; have f5 := fact369 h; have f6 := fact371 n; have f7 := fact356 m
  have f8 := fact346 q; have f9 := fact347 q; have f10 := fact348 q; have f11 := fact349 p
  have f12 := fact352 p; have f13 := fact364 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_23 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact336 h; have f1 := fact337 h; have f2 := fact339 h; have f3 := fact361 h
  have f4 := fact370 n; have f5 := fact358 m; have f6 := fact346 q; have f7 := fact349 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_30 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact367 h; have f3 := fact338 h
  have f4 := fact359 h; have f5 := fact339 h; have f6 := fact361 h; have f7 := fact340 h
  have f8 := fact372 n; have f9 := fact344 m; have f10 := fact345 q; have f11 := fact346 q
  have f12 := fact348 q; have f13 := fact373 p; have f14 := fact350 p; have f15 := fact351 p
  have f16 := fact364 p; have f17 := fact353 p; have f18 := fact357 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_32 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact367 h; have f1 := fact365 h; have f2 := fact374 n; have f3 := fact356 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact366 h; have f1 := fact337 h; have f2 := fact359 h; have f3 := fact368 h
  have f4 := fact339 h; have f5 := fact375 q; have f6 := fact349 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact361 h; have f1 := fact365 h; have f2 := fact354 m; have f3 := fact375 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact366 h; have f1 := fact337 h; have f2 := fact359 h; have f3 := fact368 h
  have f4 := fact339 h; have f5 := fact356 m; have f6 := fact376 q; have f7 := fact377 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact335 h; have f1 := fact338 h; have f2 := fact368 h; have f3 := fact362 n
  have f4 := fact344 m; have f5 := fact375 q; have f6 := fact349 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_12 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact366 h; have f1 := fact337 h; have f2 := fact359 h; have f3 := fact368 h
  have f4 := fact339 h; have f5 := fact362 n; have f6 := fact356 m; have f7 := fact376 q
  have f8 := fact378 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_20 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact366 h; have f1 := fact337 h; have f2 := fact359 h; have f3 := fact368 h
  have f4 := fact339 h; have f5 := fact370 n; have f6 := fact344 m; have f7 := fact376 q
  have f8 := fact377 q; have f9 := fact349 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_22 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact366 h; have f1 := fact337 h; have f2 := fact359 h; have f3 := fact368 h
  have f4 := fact339 h; have f5 := fact370 n; have f6 := fact356 m; have f7 := fact376 q
  have f8 := fact349 p; have f9 := fact378 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_32 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact367 h; have f1 := fact365 h; have f2 := fact374 n; have f3 := fact356 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact366 h; have f1 := fact336 h; have f2 := fact337 h; have f3 := fact359 h
  have f4 := fact339 h; have f5 := fact379 q; have f6 := fact353 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact365 h; have f1 := fact354 m; have f2 := fact380 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact338 h; have f3 := fact362 n
  have f4 := fact344 m; have f5 := fact379 q; have f6 := fact353 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_32 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact367 h; have f1 := fact365 h; have f2 := fact374 n; have f3 := fact356 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact381 h; have f1 := fact366 h; have f2 := fact367 h; have f3 := fact359 h
  have f4 := fact365 h; have f5 := fact342 n; have f6 := fact344 m; have f7 := fact382 q
  have f8 := fact383 q; have f9 := fact364 p; have f10 := fact353 p; have f11 := fact384 p
  have f12 := fact385 p; have f13 := fact386 p; have f14 := fact387 p; have f15 := fact357 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact366 h; have f1 := fact336 h; have f2 := fact337 h; have f3 := fact359 h
  have f4 := fact339 h; have f5 := fact354 m; have f6 := fact388 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact365 h; have f1 := fact356 m; have f2 := fact383 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_03 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact381 h; have f1 := fact335 h; have f2 := fact336 h; have f3 := fact337 h
  have f4 := fact367 h; have f5 := fact338 h; have f6 := fact339 h; have f7 := fact358 m
  have f8 := fact382 q; have f9 := fact388 q; have f10 := fact383 q; have f11 := fact389 q
  have f12 := fact349 p; have f13 := fact378 p; have f14 := fact364 p; have f15 := fact386 p
  have f16 := fact387 p; have f17 := fact357 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact363 h; have f1 := fact366 h; have f2 := fact355 h; have f3 := fact338 h
  have f4 := fact359 h; have f5 := fact339 h; have f6 := fact362 n; have f7 := fact390 n
  have f8 := fact344 m; have f9 := fact383 q; have f10 := fact349 p; have f11 := fact357 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_13 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact337 h; have f1 := fact339 h; have f2 := fact358 m; have f3 := fact349 p
  have f4 := fact357 p; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_20 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) : False := by
  have f0 := fact366 h; have f1 := fact336 h; have f2 := fact337 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact370 n; have f6 := fact383 q; have f7 := fact353 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_30 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact381 h; have f1 := fact366 h; have f2 := fact336 h; have f3 := fact367 h
  have f4 := fact359 h; have f5 := fact361 h; have f6 := fact365 h; have f7 := fact391 h
  have f8 := fact372 n; have f9 := fact392 n; have f10 := fact344 m; have f11 := fact382 q
  have f12 := fact388 q; have f13 := fact383 q; have f14 := fact349 p; have f15 := fact364 p
  have f16 := fact353 p; have f17 := fact384 p; have f18 := fact385 p; have f19 := fact386 p
  have f20 := fact387 p; have f21 := fact357 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_33 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact381 h; have f1 := fact366 h; have f2 := fact336 h; have f3 := fact337 h
  have f4 := fact367 h; have f5 := fact359 h; have f6 := fact368 h; have f7 := fact339 h
  have f8 := fact358 m; have f9 := fact393 q; have f10 := fact382 q; have f11 := fact388 q
  have f12 := fact383 q; have f13 := fact387 p; have f14 := fact357 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 0) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 0 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_0_00 h q p n m
    · exact cell_m00_0_01 h q p n m
    · exact cell_m00_0_02 h q p n m
    · exact cell_m00_0_03 h q p m
    · exact cell_m00_0_10 h q n m
    · exact cell_m00_0_11 h q p m
    · exact cell_m00_0_12 h q n m
    · exact cell_m00_0_13 h q p n
    · exact cell_m00_0_20 h q p n m
    · exact cell_m00_0_11 h q p m
    · exact cell_m00_0_22 h q p n m
    · exact cell_m00_0_23 h q p n m
    · exact cell_m00_0_30 h q p n m
    · exact cell_m00_0_11 h q p m
    · exact cell_m00_0_32 h n m
    · exact cell_m00_0_03 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_02 h q m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_10 h q p n m
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_12 h q p n m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_20 h q p n m
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_22 h q p n m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_32 h n m
    · exact cell_m00_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_10 h q p n m
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_32 h n m
    · exact cell_m00_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_3_00 h q p n m
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_03 h q p m
    · exact cell_m00_3_10 h q p n m
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_13 h p m
    · exact cell_m00_3_20 h q p n
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_20 h q p n
    · exact cell_m00_3_30 h q p n m
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_33 h q p m

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact401 h
  have f8 := fact402 h; have f9 := fact403 h; have f10 := fact404 h; have f11 := fact405 n
  have f12 := fact406 n; have f13 := fact407 m; have f14 := fact408 q; have f15 := fact409 q
  have f16 := fact410 p; have f17 := fact411 p; have f18 := fact412 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_01 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact413 n
  have f8 := fact414 m; have f9 := fact409 q; have f10 := fact415 q; have f11 := fact412 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact394 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact400 h
  have f4 := fact401 h; have f5 := fact403 h; have f6 := fact404 h; have f7 := fact405 n
  have f8 := fact406 n; have f9 := fact416 m; have f10 := fact417 q; have f11 := fact408 q
  have f12 := fact409 q; have f13 := fact418 p; have f14 := fact411 p; have f15 := fact419 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_03 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact394 h; have f1 := fact420 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact421 m
  have f8 := fact411 p; have f9 := fact412 p; have f10 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_10 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 1) : False := by
  have f0 := fact423 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact402 h; have f7 := fact424 n
  have f8 := fact408 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_11 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact414 m; have f7 := fact408 q
  have f8 := fact409 q; have f9 := fact415 q; have f10 := fact412 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_12 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact396 h; have f1 := fact397 h; have f2 := fact400 h; have f3 := fact425 h
  have f4 := fact424 n; have f5 := fact416 m; have f6 := fact417 q; have f7 := fact408 q
  have f8 := fact409 q; have f9 := fact415 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_20 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact394 h; have f1 := fact423 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact401 h
  have f8 := fact402 h; have f9 := fact425 h; have f10 := fact426 h; have f11 := fact403 h
  have f12 := fact427 n; have f13 := fact428 n; have f14 := fact407 m; have f15 := fact417 q
  have f16 := fact408 q; have f17 := fact409 q; have f18 := fact418 p; have f19 := fact411 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_22 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact394 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact400 h
  have f4 := fact401 h; have f5 := fact425 h; have f6 := fact426 h; have f7 := fact403 h
  have f8 := fact428 n; have f9 := fact416 m; have f10 := fact417 q; have f11 := fact408 q
  have f12 := fact409 q; have f13 := fact415 q; have f14 := fact418 p; have f15 := fact411 p
  have f16 := fact412 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_23 {r : Register} (h : Frame r (-1) false 1) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact402 h; have f7 := fact427 n
  have f8 := fact421 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_30 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact394 h; have f1 := fact420 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact402 h; have f9 := fact425 h; have f10 := fact429 n; have f11 := fact407 m
  have f12 := fact417 q; have f13 := fact408 q; have f14 := fact410 p; have f15 := fact430 p
  have f16 := fact411 p; have f17 := fact412 p; have f18 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_32 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact431 n; have f7 := fact416 m
  have f8 := fact415 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact399 h
  have f4 := fact400 h; have f5 := fact401 h; have f6 := fact432 q; have f7 := fact410 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact398 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact401 h; have f7 := fact416 m
  have f8 := fact433 q; have f9 := fact434 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact435 q; have f7 := fact412 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact395 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact399 h
  have f4 := fact400 h; have f5 := fact416 m; have f6 := fact435 q; have f7 := fact436 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) : False := by
  have f0 := fact394 h; have f1 := fact420 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact402 h; have f9 := fact405 n; have f10 := fact437 q; have f11 := fact411 p
  have f12 := fact412 p; have f13 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_01 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact423 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact414 m; have f7 := fact438 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact395 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact399 h
  have f4 := fact400 h; have f5 := fact416 m; have f6 := fact437 q; have f7 := fact439 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_03 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact394 h; have f1 := fact420 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact398 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact421 m
  have f8 := fact411 p; have f9 := fact412 p; have f10 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_10 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact394 h; have f1 := fact423 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact402 h
  have f8 := fact424 n; have f9 := fact440 n; have f10 := fact407 m; have f11 := fact441 q
  have f12 := fact438 q; have f13 := fact437 q; have f14 := fact439 q; have f15 := fact410 p
  have f16 := fact442 p; have f17 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_13 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact420 h; have f1 := fact423 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact399 h; have f6 := fact400 h; have f7 := fact402 h
  have f8 := fact424 n; have f9 := fact421 m; have f10 := fact438 q; have f11 := fact437 q
  have f12 := fact439 q; have f13 := fact410 p; have f14 := fact442 p; have f15 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_20 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 5 2) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact402 h; have f7 := fact427 n
  have f8 := fact437 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_23 {r : Register} (h : Frame r (-1) false 1) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact394 h; have f1 := fact395 h; have f2 := fact396 h; have f3 := fact397 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact402 h; have f7 := fact427 n
  have f8 := fact421 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_30 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact394 h; have f1 := fact420 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact402 h; have f9 := fact443 h; have f10 := fact429 n; have f11 := fact444 n
  have f12 := fact407 m; have f13 := fact437 q; have f14 := fact439 q; have f15 := fact411 p
  have f16 := fact412 p; have f17 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_33 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact394 h; have f1 := fact423 h; have f2 := fact395 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact398 h; have f6 := fact399 h; have f7 := fact400 h
  have f8 := fact401 h; have f9 := fact421 m; have f10 := fact445 q; have f11 := fact437 q
  have f12 := fact439 q; have f13 := fact411 p; have f14 := fact412 p; have f15 := fact446 p
  have f16 := fact442 p; have f17 := fact422 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 1) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 1 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_0_00 h q p n m
    · exact cell_m01_0_01 h q p n m
    · exact cell_m01_0_02 h q p n m
    · exact cell_m01_0_03 h p m
    · exact cell_m01_0_10 h q n
    · exact cell_m01_0_11 h q p m
    · exact cell_m01_0_12 h q n m
    · exact cell_m01_0_10 h q n
    · exact cell_m01_0_20 h q p n m
    · exact cell_m01_0_11 h q p m
    · exact cell_m01_0_22 h q p n m
    · exact cell_m01_0_23 h n m
    · exact cell_m01_0_30 h q p n m
    · exact cell_m01_0_11 h q p m
    · exact cell_m01_0_32 h q n m
    · exact cell_m01_0_03 h p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_3_00 h q p n
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_03 h p m
    · exact cell_m01_3_10 h q p n m
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_13 h q p n m
    · exact cell_m01_3_20 h q n
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_23 h n m
    · exact cell_m01_3_30 h q p n m
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_33 h q p m

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact449 h; have f3 := fact450 h
  have f4 := fact451 h; have f5 := fact452 h; have f6 := fact453 h; have f7 := fact454 h
  have f8 := fact455 h; have f9 := fact456 h; have f10 := fact457 n; have f11 := fact458 n
  have f12 := fact459 q; have f13 := fact460 q; have f14 := fact461 p; have f15 := fact462 p
  have f16 := fact463 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact448 h; have f1 := fact450 h; have f2 := fact451 h; have f3 := fact464 m
  have f4 := fact459 q; have f5 := fact460 q; have f6 := fact465 q; have f7 := fact461 p
  have f8 := fact463 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact450 h; have f3 := fact451 h
  have f4 := fact453 h; have f5 := fact455 h; have f6 := fact456 h; have f7 := fact457 n
  have f8 := fact458 n; have f9 := fact466 m; have f10 := fact467 q; have f11 := fact459 q
  have f12 := fact460 q; have f13 := fact461 p; have f14 := fact462 p; have f15 := fact463 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_03 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact449 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact468 m; have f6 := fact462 p; have f7 := fact463 p
  have f8 := fact469 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact470 n; have f5 := fact471 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_12 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact472 h; have f1 := fact470 n; have f2 := fact466 m; have f3 := fact459 q
  have f4 := fact460 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_13 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact450 h; have f3 := fact473 h
  have f4 := fact454 h; have f5 := fact470 n; have f6 := fact459 q; have f7 := fact461 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_20 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact450 h; have f3 := fact451 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact472 h; have f7 := fact455 h
  have f8 := fact474 n; have f9 := fact475 n; have f10 := fact471 m; have f11 := fact467 q
  have f12 := fact459 q; have f13 := fact460 q; have f14 := fact476 p; have f15 := fact477 p
  have f16 := fact478 p; have f17 := fact462 p; have f18 := fact479 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_22 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact450 h; have f3 := fact451 h
  have f4 := fact453 h; have f5 := fact455 h; have f6 := fact475 n; have f7 := fact466 m
  have f8 := fact467 q; have f9 := fact459 q; have f10 := fact460 q; have f11 := fact465 q
  have f12 := fact462 p; have f13 := fact479 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_23 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact450 h; have f3 := fact473 h
  have f4 := fact454 h; have f5 := fact474 n; have f6 := fact468 m; have f7 := fact459 q
  have f8 := fact461 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_30 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact449 h; have f3 := fact450 h
  have f4 := fact451 h; have f5 := fact452 h; have f6 := fact454 h; have f7 := fact472 h
  have f8 := fact480 n; have f9 := fact471 m; have f10 := fact459 q; have f11 := fact461 p
  have f12 := fact476 p; have f13 := fact462 p; have f14 := fact479 p; have f15 := fact463 p
  have f16 := fact469 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_32 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact447 h; have f1 := fact472 h; have f2 := fact481 n; have f3 := fact466 m
  have f4 := fact459 q; have f5 := fact461 p; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact453 h; have f5 := fact482 q; have f6 := fact461 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact454 h; have f1 := fact472 h; have f2 := fact464 m; have f3 := fact482 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact453 h; have f5 := fact466 m; have f6 := fact483 q; have f7 := fact484 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact470 n; have f5 := fact471 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_12 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact453 h; have f5 := fact470 n; have f6 := fact466 m; have f7 := fact483 q
  have f8 := fact485 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_20 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact453 h; have f5 := fact474 n; have f6 := fact471 m; have f7 := fact483 q
  have f8 := fact484 q; have f9 := fact461 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_22 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact453 h; have f5 := fact474 n; have f6 := fact466 m; have f7 := fact483 q
  have f8 := fact461 p; have f9 := fact485 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_32 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact486 h; have f1 := fact472 h; have f2 := fact481 n; have f3 := fact466 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact450 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact487 q; have f6 := fact463 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact472 h; have f1 := fact464 m; have f2 := fact488 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact470 n; have f5 := fact471 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_32 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact486 h; have f1 := fact472 h; have f2 := fact481 n; have f3 := fact466 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact449 h; have f3 := fact450 h
  have f4 := fact451 h; have f5 := fact452 h; have f6 := fact454 h; have f7 := fact457 n
  have f8 := fact489 q; have f9 := fact462 p; have f10 := fact463 p; have f11 := fact469 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact450 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact464 m; have f6 := fact490 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact472 h; have f1 := fact466 m; have f2 := fact489 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_03 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact449 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact468 m; have f6 := fact462 p; have f7 := fact463 p
  have f8 := fact469 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact451 h; have f3 := fact452 h
  have f4 := fact470 n; have f5 := fact471 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_13 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact450 h; have f3 := fact451 h
  have f4 := fact454 h; have f5 := fact470 n; have f6 := fact468 m; have f7 := fact490 q
  have f8 := fact489 q; have f9 := fact491 q; have f10 := fact461 p; have f11 := fact485 p
  have f12 := fact492 p; have f13 := fact469 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_20 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) : False := by
  have f0 := fact448 h; have f1 := fact449 h; have f2 := fact450 h; have f3 := fact473 h
  have f4 := fact454 h; have f5 := fact474 n; have f6 := fact489 q; have f7 := fact463 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_30 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact449 h; have f3 := fact450 h
  have f4 := fact451 h; have f5 := fact452 h; have f6 := fact454 h; have f7 := fact493 h
  have f8 := fact480 n; have f9 := fact494 n; have f10 := fact471 m; have f11 := fact490 q
  have f12 := fact489 q; have f13 := fact462 p; have f14 := fact463 p; have f15 := fact469 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_33 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact448 h; have f1 := fact495 h; have f2 := fact451 h; have f3 := fact496 h
  have f4 := fact468 m; have f5 := fact462 p; have f6 := fact463 p; have f7 := fact469 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 2) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 2 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_0_00 h q p n
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_02 h q p n m
    · exact cell_m02_0_03 h p m
    · exact cell_m02_0_10 h n m
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_12 h q n m
    · exact cell_m02_0_13 h q p n
    · exact cell_m02_0_20 h q p n m
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_22 h q p n m
    · exact cell_m02_0_23 h q p n m
    · exact cell_m02_0_30 h q p n m
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_32 h q p n m
    · exact cell_m02_0_03 h p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_02 h q m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_10 h n m
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_12 h q p n m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_20 h q p n m
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_22 h q p n m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_32 h n m
    · exact cell_m02_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_10 h n m
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_32 h n m
    · exact cell_m02_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_3_00 h q p n
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_03 h p m
    · exact cell_m02_3_10 h n m
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_13 h q p n m
    · exact cell_m02_3_20 h q p n
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_20 h q p n
    · exact cell_m02_3_30 h q p n m
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_33 h p m

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact497 h; have f1 := fact498 h; have f2 := fact499 h; have f3 := fact500 n
  have f4 := fact501 n; have f5 := fact502 m; have f6 := fact503 q; have f7 := fact504 q
  have f8 := fact505 p; have f9 := fact506 p; have f10 := fact507 p; have f11 := fact508 p
  have f12 := fact509 p; have f13 := fact510 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact497 h; have f1 := fact498 h; have f2 := fact499 h; have f3 := fact511 m
  have f4 := fact512 q; have f5 := fact503 q; have f6 := fact504 q; have f7 := fact510 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact497 h; have f1 := fact513 h; have f2 := fact514 n; have f3 := fact501 n
  have f4 := fact515 m; have f5 := fact516 q; have f6 := fact512 q; have f7 := fact503 q
  have f8 := fact504 q; have f9 := fact508 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_03 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact517 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact499 h
  have f4 := fact500 n; have f5 := fact518 m; have f6 := fact503 q; have f7 := fact504 q
  have f8 := fact507 p; have f9 := fact510 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact519 h; have f1 := fact520 h; have f2 := fact521 n; have f3 := fact502 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_12 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact522 h; have f1 := fact521 n; have f2 := fact515 m; have f3 := fact512 q
  have f4 := fact503 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_13 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 1) : False := by
  have f0 := fact523 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact524 h
  have f4 := fact499 h; have f5 := fact525 h; have f6 := fact521 n; have f7 := fact512 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_20 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact523 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact513 h
  have f4 := fact526 h; have f5 := fact525 h; have f6 := fact527 n; have f7 := fact528 n
  have f8 := fact512 q; have f9 := fact503 q; have f10 := fact508 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_22 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact497 h; have f1 := fact513 h; have f2 := fact527 n; have f3 := fact528 n
  have f4 := fact515 m; have f5 := fact516 q; have f6 := fact512 q; have f7 := fact503 q
  have f8 := fact504 q; have f9 := fact508 p; have f10 := fact529 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_23 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact523 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact526 h
  have f4 := fact525 h; have f5 := fact527 n; have f6 := fact518 m; have f7 := fact512 q
  have f8 := fact530 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_30 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact497 h; have f1 := fact498 h; have f2 := fact513 h; have f3 := fact499 h
  have f4 := fact531 n; have f5 := fact502 m; have f6 := fact512 q; have f7 := fact503 q
  have f8 := fact504 q; have f9 := fact530 p; have f10 := fact505 p; have f11 := fact506 p
  have f12 := fact507 p; have f13 := fact509 p; have f14 := fact510 p; have f15 := fact532 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact519 h; have f1 := fact497 h; have f2 := fact520 h; have f3 := fact533 h
  have f4 := fact534 n; have f5 := fact515 m; have f6 := fact516 q; have f7 := fact512 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_33 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact497 h; have f1 := fact498 h; have f2 := fact513 h; have f3 := fact499 h
  have f4 := fact531 n; have f5 := fact512 q; have f6 := fact503 q; have f7 := fact504 q
  have f8 := fact530 p; have f9 := fact507 p; have f10 := fact510 p; have f11 := fact532 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact523 h; have f1 := fact498 h; have f2 := fact524 h; have f3 := fact533 h
  have f4 := fact499 h; have f5 := fact535 q; have f6 := fact530 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact525 h; have f1 := fact522 h; have f2 := fact511 m; have f3 := fact535 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact523 h; have f1 := fact498 h; have f2 := fact524 h; have f3 := fact533 h
  have f4 := fact499 h; have f5 := fact515 m; have f6 := fact536 q; have f7 := fact537 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact519 h; have f1 := fact520 h; have f2 := fact521 n; have f3 := fact502 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_12 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact523 h; have f1 := fact498 h; have f2 := fact524 h; have f3 := fact533 h
  have f4 := fact499 h; have f5 := fact521 n; have f6 := fact515 m; have f7 := fact536 q
  have f8 := fact529 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_20 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact523 h; have f1 := fact498 h; have f2 := fact524 h; have f3 := fact533 h
  have f4 := fact499 h; have f5 := fact527 n; have f6 := fact502 m; have f7 := fact536 q
  have f8 := fact537 q; have f9 := fact530 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact519 h; have f1 := fact538 h; have f2 := fact497 h; have f3 := fact539 h
  have f4 := fact524 h; have f5 := fact533 h; have f6 := fact499 h; have f7 := fact534 n
  have f8 := fact515 m; have f9 := fact537 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact523 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact524 h
  have f4 := fact499 h; have f5 := fact540 q; have f6 := fact510 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact522 h; have f1 := fact511 m; have f2 := fact541 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact519 h; have f1 := fact520 h; have f2 := fact521 n; have f3 := fact502 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact519 h; have f1 := fact497 h; have f2 := fact520 h; have f3 := fact533 h
  have f4 := fact534 n; have f5 := fact515 m; have f6 := fact542 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 0) : False := by
  have f0 := fact498 h; have f1 := fact513 h; have f2 := fact499 h; have f3 := fact500 n
  have f4 := fact543 q; have f5 := fact544 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact497 h; have f1 := fact498 h; have f2 := fact499 h; have f3 := fact511 m
  have f4 := fact545 q; have f5 := fact544 q; have f6 := fact510 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact522 h; have f1 := fact515 m; have f2 := fact544 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_03 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact517 h; have f1 := fact498 h; have f2 := fact499 h; have f3 := fact500 n
  have f4 := fact518 m; have f5 := fact543 q; have f6 := fact544 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact519 h; have f1 := fact520 h; have f2 := fact521 n; have f3 := fact502 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_13 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact497 h; have f1 := fact498 h; have f2 := fact513 h; have f3 := fact499 h
  have f4 := fact525 h; have f5 := fact521 n; have f6 := fact518 m; have f7 := fact545 q
  have f8 := fact544 q; have f9 := fact546 q; have f10 := fact530 p; have f11 := fact510 p
  have f12 := fact532 p; have f13 := fact547 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_20 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact523 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact524 h
  have f4 := fact499 h; have f5 := fact525 h; have f6 := fact527 n; have f7 := fact544 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_23 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact523 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact526 h
  have f4 := fact525 h; have f5 := fact527 n; have f6 := fact518 m; have f7 := fact544 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_30 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact497 h; have f1 := fact498 h; have f2 := fact499 h; have f3 := fact531 n
  have f4 := fact548 n; have f5 := fact502 m; have f6 := fact545 q; have f7 := fact544 q
  have f8 := fact546 q; have f9 := fact530 p; have f10 := fact510 p; have f11 := fact532 p
  have f12 := fact547 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_33 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact523 h; have f1 := fact497 h; have f2 := fact513 h; have f3 := fact524 h
  have f4 := fact533 h; have f5 := fact525 h; have f6 := fact531 n; have f7 := fact518 m
  have f8 := fact549 q; have f9 := fact532 p; have f10 := fact547 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 0) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 0 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_0_00 h q p n m
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_02 h q p n m
    · exact cell_m10_0_03 h q p n m
    · exact cell_m10_0_10 h n m
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_12 h q n m
    · exact cell_m10_0_13 h q n
    · exact cell_m10_0_20 h q p n
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_22 h q p n m
    · exact cell_m10_0_23 h q p n m
    · exact cell_m10_0_30 h q p n m
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_32 h q n m
    · exact cell_m10_0_33 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_02 h q m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_10 h n m
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_12 h q p n m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_20 h q p n m
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_02 h q m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_32 h q n m
    · exact cell_m10_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_10 h n m
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_32 h q n m
    · exact cell_m10_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_3_00 h q n
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_03 h q n m
    · exact cell_m10_3_10 h n m
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_13 h q p n m
    · exact cell_m10_3_20 h q n
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_23 h q n m
    · exact cell_m10_3_30 h q p n m
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_33 h q p n m

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact556 n; have f7 := fact557 n
  have f8 := fact558 m; have f9 := fact559 q; have f10 := fact560 q; have f11 := fact561 q
  have f12 := fact562 q; have f13 := fact563 p; have f14 := fact564 p; have f15 := fact565 p
  have f16 := fact566 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_01 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact568 h; have f5 := fact554 h; have f6 := fact555 h; have f7 := fact569 n
  have f8 := fact570 m; have f9 := fact561 q; have f10 := fact562 q; have f11 := fact566 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact551 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact569 n
  have f4 := fact557 n; have f5 := fact571 m; have f6 := fact559 q; have f7 := fact560 q
  have f8 := fact561 q; have f9 := fact562 q; have f10 := fact565 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact568 h; have f5 := fact554 h; have f6 := fact555 h; have f7 := fact556 n
  have f8 := fact572 m; have f9 := fact561 q; have f10 := fact562 q; have f11 := fact564 p
  have f12 := fact566 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact568 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact573 n; have f7 := fact558 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_11 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact570 m; have f7 := fact560 q
  have f8 := fact561 q; have f9 := fact562 q; have f10 := fact566 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_12 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact551 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact574 h
  have f4 := fact573 n; have f5 := fact571 m; have f6 := fact559 q; have f7 := fact560 q
  have f8 := fact561 q; have f9 := fact562 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_13 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 1) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact575 h; have f7 := fact573 n
  have f8 := fact560 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_20 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact575 h; have f7 := fact576 n
  have f8 := fact577 n; have f9 := fact560 q; have f10 := fact561 q; have f11 := fact565 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_22 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact551 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact576 n
  have f4 := fact577 n; have f5 := fact571 m; have f6 := fact559 q; have f7 := fact560 q
  have f8 := fact561 q; have f9 := fact562 q; have f10 := fact565 p; have f11 := fact578 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_23 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact575 h; have f7 := fact576 n
  have f8 := fact572 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_30 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact579 n; have f7 := fact558 m
  have f8 := fact559 q; have f9 := fact560 q; have f10 := fact561 q; have f11 := fact562 q
  have f12 := fact580 p; have f13 := fact566 p; have f14 := fact581 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_32 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact582 n; have f7 := fact571 m
  have f8 := fact562 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_33 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) : False := by
  have f0 := fact567 h; have f1 := fact550 h; have f2 := fact551 h; have f3 := fact552 h
  have f4 := fact553 h; have f5 := fact568 h; have f6 := fact554 h; have f7 := fact555 h
  have f8 := fact579 n; have f9 := fact559 q; have f10 := fact560 q; have f11 := fact561 q
  have f12 := fact562 q; have f13 := fact583 p; have f14 := fact564 p; have f15 := fact566 p
  have f16 := fact584 p; have f17 := fact585 p; have f18 := fact581 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact586 h; have f6 := fact574 h; have f7 := fact587 q
  have f8 := fact583 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact568 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact586 h; have f7 := fact571 m
  have f8 := fact588 q; have f9 := fact589 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact568 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact573 n; have f7 := fact558 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact590 q; have f7 := fact566 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact551 h; have f1 := fact552 h; have f2 := fact553 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact571 m; have f6 := fact590 q; have f7 := fact591 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact568 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact573 n; have f7 := fact558 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact556 n; have f7 := fact558 m
  have f8 := fact592 q; have f9 := fact593 q; have f10 := fact594 q; have f11 := fact578 p
  have f12 := fact581 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_01 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact570 m; have f7 := fact595 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact551 h; have f1 := fact552 h; have f2 := fact553 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact571 m; have f6 := fact593 q; have f7 := fact594 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact596 h; have f1 := fact550 h; have f2 := fact551 h; have f3 := fact552 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact556 n; have f7 := fact572 m
  have f8 := fact592 q; have f9 := fact593 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact568 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact573 n; have f7 := fact558 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_13 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact568 h; have f5 := fact554 h; have f6 := fact555 h; have f7 := fact575 h
  have f8 := fact573 n; have f9 := fact572 m; have f10 := fact595 q; have f11 := fact593 q
  have f12 := fact594 q; have f13 := fact583 p; have f14 := fact581 p; have f15 := fact597 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_20 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 5 2) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact575 h; have f7 := fact576 n
  have f8 := fact593 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_23 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact567 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact575 h; have f7 := fact576 n
  have f8 := fact572 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_30 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact579 n; have f7 := fact598 n
  have f8 := fact558 m; have f9 := fact592 q; have f10 := fact593 q; have f11 := fact594 q
  have f12 := fact578 p; have f13 := fact581 p; have f14 := fact597 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_33 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact550 h; have f1 := fact551 h; have f2 := fact552 h; have f3 := fact553 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact579 n; have f7 := fact572 m
  have f8 := fact592 q; have f9 := fact599 q; have f10 := fact593 q; have f11 := fact594 q
  have f12 := fact578 p; have f13 := fact581 p; have f14 := fact597 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 1) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 1 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_0_00 h q p n m
    · exact cell_m11_0_01 h q p n m
    · exact cell_m11_0_02 h q p n m
    · exact cell_m11_0_03 h q p n m
    · exact cell_m11_0_10 h n m
    · exact cell_m11_0_11 h q p m
    · exact cell_m11_0_12 h q n m
    · exact cell_m11_0_13 h q n
    · exact cell_m11_0_20 h q p n
    · exact cell_m11_0_11 h q p m
    · exact cell_m11_0_22 h q p n m
    · exact cell_m11_0_23 h n m
    · exact cell_m11_0_30 h q p n m
    · exact cell_m11_0_11 h q p m
    · exact cell_m11_0_32 h q n m
    · exact cell_m11_0_33 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_10 h n m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_10 h n m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_3_00 h q p n m
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_03 h q n m
    · exact cell_m11_3_10 h n m
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_13 h q p n m
    · exact cell_m11_3_20 h q n
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_23 h n m
    · exact cell_m11_3_30 h q p n m
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_33 h q p n m

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact604 n; have f5 := fact605 n; have f6 := fact606 q; have f7 := fact607 q
  have f8 := fact608 p; have f9 := fact609 p; have f10 := fact610 p; have f11 := fact611 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact601 h; have f1 := fact602 h; have f2 := fact603 h; have f3 := fact612 n
  have f4 := fact613 m; have f5 := fact606 q; have f6 := fact607 q; have f7 := fact610 p
  have f8 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact614 h; have f1 := fact602 h; have f2 := fact615 h; have f3 := fact605 n
  have f4 := fact616 m; have f5 := fact617 q; have f6 := fact618 q; have f7 := fact606 q
  have f8 := fact607 q; have f9 := fact609 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_03 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact601 h; have f1 := fact602 h; have f2 := fact619 h; have f3 := fact603 h
  have f4 := fact620 m; have f5 := fact618 q; have f6 := fact606 q; have f7 := fact607 q
  have f8 := fact608 p; have f9 := fact610 p; have f10 := fact611 p; have f11 := fact621 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact601 h; have f1 := fact603 h; have f2 := fact622 n; have f3 := fact623 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_11 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact601 h; have f1 := fact602 h; have f2 := fact603 h; have f3 := fact622 n
  have f4 := fact613 m; have f5 := fact618 q; have f6 := fact606 q; have f7 := fact607 q
  have f8 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_12 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact614 h; have f1 := fact602 h; have f2 := fact615 h; have f3 := fact624 h
  have f4 := fact622 n; have f5 := fact616 m; have f6 := fact617 q; have f7 := fact618 q
  have f8 := fact606 q; have f9 := fact607 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_13 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact602 h; have f3 := fact625 h
  have f4 := fact626 h; have f5 := fact622 n; have f6 := fact618 q; have f7 := fact606 q
  have f8 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_20 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact627 h; have f1 := fact601 h; have f2 := fact614 h; have f3 := fact602 h
  have f4 := fact615 h; have f5 := fact628 h; have f6 := fact625 h; have f7 := fact626 h
  have f8 := fact624 h; have f9 := fact629 h; have f10 := fact630 n; have f11 := fact631 n
  have f12 := fact623 m; have f13 := fact618 q; have f14 := fact606 q; have f15 := fact609 p
  have f16 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_21 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact601 h; have f1 := fact602 h; have f2 := fact603 h; have f3 := fact613 m
  have f4 := fact618 q; have f5 := fact606 q; have f6 := fact607 q; have f7 := fact610 p
  have f8 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_22 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact627 h; have f1 := fact614 h; have f2 := fact602 h; have f3 := fact615 h
  have f4 := fact628 h; have f5 := fact624 h; have f6 := fact629 h; have f7 := fact631 n
  have f8 := fact616 m; have f9 := fact617 q; have f10 := fact618 q; have f11 := fact606 q
  have f12 := fact607 q; have f13 := fact609 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_23 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact602 h; have f3 := fact615 h
  have f4 := fact625 h; have f5 := fact626 h; have f6 := fact630 n; have f7 := fact620 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_30 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact601 h; have f1 := fact602 h; have f2 := fact619 h; have f3 := fact603 h
  have f4 := fact626 h; have f5 := fact632 n; have f6 := fact623 m; have f7 := fact618 q
  have f8 := fact606 q; have f9 := fact607 q; have f10 := fact608 p; have f11 := fact610 p
  have f12 := fact611 p; have f13 := fact621 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_32 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact615 h; have f5 := fact633 n; have f6 := fact616 m; have f7 := fact607 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact603 h; have f3 := fact615 h
  have f4 := fact628 h; have f5 := fact634 q; have f6 := fact635 q; have f7 := fact611 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact626 h; have f1 := fact636 h; have f2 := fact613 m; have f3 := fact637 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact603 h; have f3 := fact615 h
  have f4 := fact628 h; have f5 := fact616 m; have f6 := fact634 q; have f7 := fact635 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact601 h; have f1 := fact603 h; have f2 := fact622 n; have f3 := fact623 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_12 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact603 h; have f3 := fact615 h
  have f4 := fact628 h; have f5 := fact622 n; have f6 := fact616 m; have f7 := fact634 q
  have f8 := fact638 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_13 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact603 h; have f3 := fact615 h
  have f4 := fact628 h; have f5 := fact622 n; have f6 := fact634 q; have f7 := fact638 p
  have f8 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_22 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact603 h; have f3 := fact615 h
  have f4 := fact628 h; have f5 := fact630 n; have f6 := fact616 m; have f7 := fact634 q
  have f8 := fact639 p; have f9 := fact638 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact615 h; have f5 := fact640 q; have f6 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact636 h; have f1 := fact613 m; have f2 := fact641 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact601 h; have f1 := fact603 h; have f2 := fact622 n; have f3 := fact623 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact600 h; have f1 := fact604 n; have f2 := fact642 q; have f3 := fact643 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact601 h; have f1 := fact602 h; have f2 := fact603 h; have f3 := fact613 m
  have f4 := fact644 q; have f5 := fact643 q; have f6 := fact611 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact636 h; have f1 := fact616 m; have f2 := fact643 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_03 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact645 h; have f1 := fact603 h; have f2 := fact646 h; have f3 := fact620 m
  have f4 := fact643 q; have f5 := fact639 p; have f6 := fact611 p; have f7 := fact621 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact601 h; have f1 := fact603 h; have f2 := fact622 n; have f3 := fact623 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_20 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact602 h; have f3 := fact625 h
  have f4 := fact626 h; have f5 := fact630 n; have f6 := fact643 q; have f7 := fact611 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_30 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact600 h; have f1 := fact602 h; have f2 := fact645 h; have f3 := fact603 h
  have f4 := fact647 h; have f5 := fact646 h; have f6 := fact626 h; have f7 := fact648 h
  have f8 := fact632 n; have f9 := fact649 n; have f10 := fact623 m; have f11 := fact644 q
  have f12 := fact643 q; have f13 := fact639 p; have f14 := fact611 p; have f15 := fact621 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_33 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact601 h; have f1 := fact614 h; have f2 := fact603 h; have f3 := fact615 h
  have f4 := fact620 m; have f5 := fact650 q; have f6 := fact621 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 2) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 2 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_0_00 h q p n
    · exact cell_m12_0_01 h q p n m
    · exact cell_m12_0_02 h q p n m
    · exact cell_m12_0_03 h q p m
    · exact cell_m12_0_10 h n m
    · exact cell_m12_0_11 h q p n m
    · exact cell_m12_0_12 h q n m
    · exact cell_m12_0_13 h q p n
    · exact cell_m12_0_20 h q p n m
    · exact cell_m12_0_21 h q p m
    · exact cell_m12_0_22 h q p n m
    · exact cell_m12_0_23 h n m
    · exact cell_m12_0_30 h q p n m
    · exact cell_m12_0_21 h q p m
    · exact cell_m12_0_32 h q n m
    · exact cell_m12_0_03 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_02 h q m
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_10 h n m
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_12 h q p n m
    · exact cell_m12_1_13 h q p n
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_22 h q p n m
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_02 h q m
    · exact cell_m12_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_10 h n m
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_3_00 h q n
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_03 h q p m
    · exact cell_m12_3_10 h n m
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_03 h q p m
    · exact cell_m12_3_20 h q p n
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_20 h q p n
    · exact cell_m12_3_30 h q p n m
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_33 h q p m

/-- **The short L entry of sign `+` against the opposite copy** at a `2` exit, in register
coordinates. -/
theorem arith : Arith false true := by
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

/-- The bridge does not meet the opposite full copy in a regular
register frame. -/
theorem bridge_arith : BridgeArith false true := by
  intro r prev par sec h sign m lat hb ho
  have F : Frame r prev par sec := ⟨h, m, lat⟩
  have q : Yes r prev par sec 1 := Shape.inside_bounds _ _ _ _ (valid F sign 1) hb
  have p : Yes r prev par sec 4 := Shape.inside_bounds _ _ _ _ (valid F sign 4) ho
  rcases sign with rfl | rfl <;> cases par <;> fin_cases sec
  · exact cell_p00_1_00 F q p
  · exact cell_p01_1_00 F q p
  · exact cell_p02_1_00 F q p
  · exact cell_p10_1_00 F q p
  · exact cell_p11_1_00 F q p
  · exact cell_p12_1_00 F q p
  · exact cell_m00_1_00 F q p
  · exact cell_m01_1_00 F q p
  · exact cell_m02_1_00 F q p
  · exact cell_m10_1_00 F q p
  · exact cell_m11_1_00 F q p
  · exact cell_m12_1_00 F q p

end FLatticePaper.Tiles.LOpp2TestsPlus
