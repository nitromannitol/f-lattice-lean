import FLatticePaper.Tiles.LSlotFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `+` at a `2` exit against the faces of
the Q slot it replaces (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LSlotTestsTwoPlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LSlotFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r false prev (decide (orientation false prev ≠ 1)) true i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape r false prev (decide (orientation false prev ≠ 1)) true 4).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 5, (shape r false prev (decide (orientation false prev ≠ 1)) true i.val).lattice r (orientation false prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 5) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 5) (j : Fin 4) : ((shape r false prev (decide (orientation false prev ≠ 1)) true i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  have s := h.regular.run
  have m := h.regular.scale
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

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
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact5 {r : Register} (b0 : Frame r 1 false 0) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact6 {r : Register} (b0 : Frame r 1 false 0) :
    r.S + r.T + r.n < r.X ∨ r.X < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact7 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact8 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact9 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact10 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact11 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact12 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact13 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact14 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact15 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact16 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact17 {r : Register} (b0 : No r 1 false 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact21 {r : Register} (b0 : Yes r 1 false 0 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact22 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact23 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact24 {r : Register} (b0 : Yes r 1 false 0 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact26 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact27 {r : Register} (b0 : No r 1 false 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact28 {r : Register} (b0 : No r 1 false 0 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact30 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n < 2 * r.T ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact32 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact34 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact35 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact37 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - 2 * r.T + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact38 {r : Register} (b0 : Yes r 1 false 0 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact39 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact40 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - 2 * r.T + 2 * r.n < 1 + (2 * r.S - r.M) ∨ r.X - 1 + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 1 4

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact45 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + 1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact46 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact47 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact48 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact49 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact50 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact51 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact52 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact53 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact54 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact55 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact56 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact58 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact59 {r : Register} (b0 : No r 1 false 1 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact61 {r : Register} (b0 : Frame r 1 false 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact62 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact63 {r : Register} (b0 : Frame r 1 false 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact64 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact65 {r : Register} (b0 : Frame r 1 false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact66 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact68 {r : Register} (b0 : Yes r 1 false 1 1) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact69 {r : Register} (b0 : Yes r 1 false 1 1) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact70 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact73 {r : Register} (b0 : No r 1 false 1 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact74 {r : Register} (b0 : No r 1 false 1 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact75 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact76 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact77 {r : Register} (b0 : Yes r 1 false 1 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact78 {r : Register} (b0 : Yes r 1 false 1 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact79 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact80 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact82 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact83 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact87 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact88 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact89 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact90 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact91 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact92 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact93 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact94 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact95 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact96 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact97 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact98 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact99 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact100 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact101 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact103 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact104 {r : Register} (b0 : No r 1 false 2 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact106 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact107 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact108 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact109 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact111 {r : Register} (b0 : Yes r 1 false 2 1) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact112 {r : Register} (b0 : Yes r 1 false 2 1) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact113 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact114 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact115 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact116 {r : Register} (b0 : No r 1 false 2 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact117 {r : Register} (b0 : No r 1 false 2 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact118 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact119 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact120 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact121 {r : Register} (b0 : Yes r 1 false 2 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact122 {r : Register} (b0 : Yes r 1 false 2 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact123 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact124 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact126 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact130 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact131 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact132 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 * r.S - r.M ∨ r.X - 1 + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact133 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact134 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact135 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact136 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact137 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact138 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact139 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact140 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact141 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact142 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact143 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact144 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact146 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact147 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact148 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact149 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact150 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact151 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact152 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact153 {r : Register} (b0 : No r 1 true 0 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact154 {r : Register} (b0 : Frame r 1 true 0) :
    r.S + r.T < r.X + r.n ∨ r.X + r.n < r.S + r.T ∨ r.M + (r.Y + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact155 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact156 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T - (r.X + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact157 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact158 {r : Register} (b0 : Frame r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact159 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact160 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact161 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact162 {r : Register} (b0 : Yes r 1 true 0 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact163 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact164 {r : Register} (b0 : Yes r 1 true 0 1) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact165 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact166 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact167 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact168 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact169 {r : Register} (b0 : No r 1 true 0 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact170 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y < 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact171 {r : Register} (b0 : Frame r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact172 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact173 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact174 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact175 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact176 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact177 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact178 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact182 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact183 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact184 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact185 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact186 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact187 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact188 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact189 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact190 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact191 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact192 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact193 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact194 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact195 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact196 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact197 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact198 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact199 {r : Register} (b0 : No r 1 true 1 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact200 {r : Register} (b0 : Frame r 1 true 1) :
    r.S + r.T < r.X + r.n ∨ r.X + r.n < r.S + r.T ∨ r.M + (r.Y + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact201 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact202 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T - (r.X + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact203 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact204 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact205 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact206 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact207 {r : Register} (b0 : Yes r 1 true 1 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact208 {r : Register} (b0 : Yes r 1 true 1 1) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact209 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact210 {r : Register} (b0 : Frame r 1 true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact211 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact212 {r : Register} (b0 : No r 1 true 1 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact213 {r : Register} (b0 : Yes r 1 true 1 1) :
    -3 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -(3 * r.T) := by
  normalize_fact b0 0 2

private theorem fact214 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact215 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact216 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact217 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact218 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact219 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact220 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact221 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact222 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact223 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact224 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y - 2 * r.T < 1 + (2 * r.S - r.M) ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact225 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact226 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact227 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact228 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact229 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact230 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact231 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact232 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact233 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact234 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact235 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact236 {r : Register} (b0 : Frame r 1 true 2) :
    r.S + r.T < r.X + (r.d + -r.n) ∨ r.X + (r.d + -r.n) < r.S + r.T ∨ r.Y + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y + 2 * r.d - 1 := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact237 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact238 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact239 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact240 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact241 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact242 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - r.T + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact243 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact244 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact245 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact246 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact247 {r : Register} (b0 : No r 1 true 2 2) :
    r.X + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact248 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact249 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact250 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact251 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact252 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact253 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact254 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact255 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact256 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact257 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact258 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact259 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact260 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact261 {r : Register} (b0 : Frame r 1 true 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact262 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact263 {r : Register} (b0 : No r 1 true 2 2) :
    r.X + r.n < 0 ∨ 0 < r.Y + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact264 {r : Register} (b0 : No r 1 true 2 2) :
    r.X + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact265 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y < 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact266 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact267 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T ≤ 4 + (r.X + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact268 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact269 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact270 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact271 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact272 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact273 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y - 2 * r.T < 1 + (2 * r.S - r.M) ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact274 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact275 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact276 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact277 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact278 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact279 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact280 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact281 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact282 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact283 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact284 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact285 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact286 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact287 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact288 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact289 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact290 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact291 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact292 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact293 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M - r.S < r.X ∨ r.X < r.M - r.S ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact294 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X < r.M - r.S ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact295 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X - (r.M - r.S) < 1 ∨ 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact296 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact297 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact298 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact299 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact300 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact301 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact302 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact303 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact304 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M < r.X ∨ 0 ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact306 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact307 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact308 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact309 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact310 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact311 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact312 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n < 4 + 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact313 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact314 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact315 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact316 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact317 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact318 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact319 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact320 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact321 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - (-2 + r.M + 1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact322 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact323 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact324 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact325 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact326 {r : Register} (b0 : Frame r (-1) false 1) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X - (r.M - r.S) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 (-1) 0

private theorem fact327 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 5

private theorem fact328 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 6

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact330 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact331 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact332 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact333 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact334 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact335 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact336 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact337 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact338 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M - r.S < r.X ∨ r.X < r.M - r.S ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact339 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X < r.M - r.S ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact340 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X - (r.M - r.S) < 1 ∨ 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact341 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact342 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact343 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact344 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact345 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (r.M - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact347 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact348 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact350 {r : Register} (b0 : Frame r (-1) false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact351 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact352 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact354 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact355 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact356 {r : Register} (b0 : Yes r (-1) false 1 1) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact357 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact358 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact359 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact360 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact361 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact362 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact363 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact364 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact365 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact366 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact367 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact368 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact369 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact370 {r : Register} (b0 : Frame r (-1) false 2) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X - (r.M - r.S) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 (-1) 0

private theorem fact371 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 5

private theorem fact372 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 6

private theorem fact373 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact374 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact375 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact376 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact377 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact378 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact379 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact380 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact381 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact382 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M - r.S < r.X ∨ r.X < r.M - r.S ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact383 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X < r.M - r.S ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact384 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X - (r.M - r.S) < 1 ∨ 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact385 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact386 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact387 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact388 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (r.M - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact389 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M < r.X ∨ 0 ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact390 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact391 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact392 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact393 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact394 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact395 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact396 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact397 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact398 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) < 4 + 2 * r.T ∨ r.X - r.M + r.d + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact399 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact400 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact401 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact402 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact403 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact404 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact405 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact406 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact407 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact408 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact409 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact410 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact411 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact412 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact413 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact414 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact415 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact416 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact417 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact418 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact419 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact420 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact421 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact422 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact423 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact424 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact425 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact426 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact427 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact428 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact429 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact430 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact431 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact432 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact433 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact434 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact435 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact436 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T < r.X - (r.M - r.S) + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact437 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact438 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y < 4 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact439 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact440 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact441 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact442 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact443 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact444 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact445 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact446 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y - (-2 + 2 * r.T) < 1 + (2 * r.S - r.M) ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact447 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact448 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact451 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact452 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact453 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact454 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact455 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact456 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact457 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact458 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact459 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact460 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact461 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact462 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact463 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact464 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact465 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact466 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact467 {r : Register} (b0 : Frame r (-1) true 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact468 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact469 {r : Register} (b0 : Frame r (-1) true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact470 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact471 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact472 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact474 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact475 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact476 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact477 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact478 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact479 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact480 {r : Register} (b0 : Frame r (-1) true 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact481 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T < r.X - (r.M - r.S) + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact482 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact483 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y < 2 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact485 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact486 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact487 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact488 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact489 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact490 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact491 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact492 {r : Register} (b0 : Yes r (-1) true 1 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact493 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact494 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact495 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact496 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact497 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact498 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact499 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact500 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (-r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact501 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact502 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact503 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact504 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact505 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact506 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact509 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact510 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.X - (r.M - r.S) + r.n ∨ r.X - (r.M - r.S) + r.n < 0 ∨ r.Y + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact511 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M - r.S) + r.n < 0 ∨ r.Y < r.n + r.d := by
  normalize_fact b0 5

private theorem fact512 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M - r.S) + r.n < 1 ∨ 2 * (r.S + r.T) + r.Y < r.n + r.d := by
  normalize_fact b0 6

private theorem fact513 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact514 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact515 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact516 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact517 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact518 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact519 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact520 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.X - r.M + r.n ∨ r.n + r.d ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact521 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - r.M + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact522 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact523 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M - r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact524 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact525 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact526 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact527 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact528 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y < 4 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact529 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - r.M + (r.d + -r.n) < r.T ∨ r.Y + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact530 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact531 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact533 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact534 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact535 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact536 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact537 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n; have f8 := fact8 n; have f9 := fact9 q
  have f10 := fact10 q; have f11 := fact11 q; have f12 := fact12 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact13 h; have f5 := fact14 n; have f6 := fact10 q; have f7 := fact11 q
  have f8 := fact12 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact17 n; have f6 := fact11 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 3) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact18 n; have f3 := fact9 q
  have f4 := fact12 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact4 h; have f5 := fact16 h; have f6 := fact13 h; have f7 := fact20 h
  have f8 := fact7 n; have f9 := fact21 q; have f10 := fact22 q; have f11 := fact23 q
  have f12 := fact24 q; have f13 := fact25 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 1) : False := by
  have f0 := fact13 h; have f1 := fact20 h; have f2 := fact14 n; have f3 := fact22 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact15 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact16 h; have f7 := fact13 h
  have f8 := fact20 h; have f9 := fact17 n; have f10 := fact27 n; have f11 := fact28 n
  have f12 := fact21 q; have f13 := fact22 q; have f14 := fact29 q; have f15 := fact30 q
  have f16 := fact23 q; have f17 := fact24 q; have f18 := fact31 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact16 h; have f5 := fact13 h; have f6 := fact32 n; have f7 := fact33 q
  have f8 := fact22 q; have f9 := fact34 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact35 n; have f6 := fact36 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 1) : False := by
  have f0 := fact1 h; have f1 := fact26 h; have f2 := fact3 h; have f3 := fact16 h
  have f4 := fact14 n; have f5 := fact37 q; have f6 := fact38 q; have f7 := fact39 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact20 h; have f6 := fact40 h; have f7 := fact28 n; have f8 := fact41 q
  have f9 := fact38 q; have f10 := fact39 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact13 h; have f5 := fact32 n; have f6 := fact39 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 0) : False := by
  have f0 := fact1 h; have f1 := fact26 h; have f2 := fact3 h; have f3 := fact16 h
  have f4 := fact35 n; have f5 := fact42 q; have f6 := fact43 q; have f7 := fact44 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact14 n; have f6 := fact45 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact17 n; have f6 := fact43 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact13 h; have f5 := fact32 n; have f6 := fact44 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q n
    · exact cell_p00_0_1 h q n
    · exact cell_p00_0_2 h q n
    · exact cell_p00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q n
    · exact cell_p00_1_1 h q n
    · exact cell_p00_1_2 h q n
    · exact cell_p00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q n
    · exact cell_p00_2_1 h q n
    · exact cell_p00_2_2 h q n
    · exact cell_p00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q n
    · exact cell_p00_3_1 h q n
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 0) : False := by
  have f0 := fact46 h; have f1 := fact47 h; have f2 := fact48 h; have f3 := fact49 h
  have f4 := fact50 n; have f5 := fact51 q; have f6 := fact52 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact55 h; have f7 := fact56 n
  have f8 := fact57 q; have f9 := fact58 q; have f10 := fact52 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 2) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact59 n; have f7 := fact58 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 3) : False := by
  have f0 := fact46 h; have f1 := fact47 h; have f2 := fact48 h; have f3 := fact49 h
  have f4 := fact60 n; have f5 := fact51 q; have f6 := fact52 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  have f0 := fact61 h; have f1 := fact62 h; have f2 := fact53 h; have f3 := fact46 h
  have f4 := fact47 h; have f5 := fact54 h; have f6 := fact63 h; have f7 := fact64 h
  have f8 := fact48 h; have f9 := fact49 h; have f10 := fact55 h; have f11 := fact65 h
  have f12 := fact66 n; have f13 := fact67 n; have f14 := fact50 n; have f15 := fact68 q
  have f16 := fact69 q; have f17 := fact70 q; have f18 := fact71 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 1) : False := by
  have f0 := fact55 h; have f1 := fact65 h; have f2 := fact56 n; have f3 := fact72 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  have f0 := fact61 h; have f1 := fact62 h; have f2 := fact46 h; have f3 := fact47 h
  have f4 := fact54 h; have f5 := fact64 h; have f6 := fact48 h; have f7 := fact49 h
  have f8 := fact55 h; have f9 := fact65 h; have f10 := fact59 n; have f11 := fact73 n
  have f12 := fact74 n; have f13 := fact68 q; have f14 := fact75 q; have f15 := fact76 q
  have f16 := fact70 q; have f17 := fact77 q; have f18 := fact78 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  have f0 := fact62 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact64 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact79 h; have f7 := fact55 h
  have f8 := fact80 n; have f9 := fact81 q; have f10 := fact72 q; have f11 := fact82 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 0) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact66 n; have f7 := fact83 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 1) : False := by
  have f0 := fact62 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact64 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact56 n
  have f8 := fact84 q; have f9 := fact85 q; have f10 := fact86 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact74 n; have f7 := fact84 q
  have f8 := fact85 q; have f9 := fact86 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 3) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact55 h; have f7 := fact80 n
  have f8 := fact86 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 0) : False := by
  have f0 := fact62 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact64 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact66 n
  have f8 := fact87 q; have f9 := fact88 q; have f10 := fact89 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 1) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact56 n; have f7 := fact90 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 2) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact59 n; have f7 := fact88 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 3) : False := by
  have f0 := fact53 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact54 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact55 h; have f7 := fact80 n
  have f8 := fact89 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q n
    · exact cell_p01_0_1 h q n
    · exact cell_p01_0_2 h q n
    · exact cell_p01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q n
    · exact cell_p01_1_1 h q n
    · exact cell_p01_1_2 h q n
    · exact cell_p01_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q n
    · exact cell_p01_2_1 h q n
    · exact cell_p01_2_2 h q n
    · exact cell_p01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q n
    · exact cell_p01_3_1 h q n
    · exact cell_p01_3_2 h q n
    · exact cell_p01_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 0) : False := by
  have f0 := fact91 h; have f1 := fact92 h; have f2 := fact93 h; have f3 := fact94 n
  have f4 := fact95 q; have f5 := fact96 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 1) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact93 h
  have f4 := fact100 h; have f5 := fact101 n; have f6 := fact102 q; have f7 := fact103 q
  have f8 := fact96 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 2) : False := by
  have f0 := fact98 h; have f1 := fact99 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact93 h; have f5 := fact104 n; have f6 := fact103 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 3) : False := by
  have f0 := fact105 h; have f1 := fact92 h; have f2 := fact106 n; have f3 := fact95 q
  have f4 := fact96 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 0) : False := by
  have f0 := fact97 h; have f1 := fact105 h; have f2 := fact98 h; have f3 := fact99 h
  have f4 := fact107 h; have f5 := fact92 h; have f6 := fact93 h; have f7 := fact100 h
  have f8 := fact108 h; have f9 := fact109 n; have f10 := fact110 n; have f11 := fact94 n
  have f12 := fact111 q; have f13 := fact112 q; have f14 := fact113 q; have f15 := fact114 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 1) : False := by
  have f0 := fact100 h; have f1 := fact108 h; have f2 := fact101 n; have f3 := fact115 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  have f0 := fact97 h; have f1 := fact105 h; have f2 := fact98 h; have f3 := fact99 h
  have f4 := fact92 h; have f5 := fact93 h; have f6 := fact100 h; have f7 := fact108 h
  have f8 := fact104 n; have f9 := fact116 n; have f10 := fact117 n; have f11 := fact111 q
  have f12 := fact115 q; have f13 := fact118 q; have f14 := fact119 q; have f15 := fact120 q
  have f16 := fact113 q; have f17 := fact121 q; have f18 := fact122 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  have f0 := fact105 h; have f1 := fact98 h; have f2 := fact92 h; have f3 := fact93 h
  have f4 := fact123 h; have f5 := fact100 h; have f6 := fact124 n; have f7 := fact125 q
  have f8 := fact115 q; have f9 := fact126 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 0) : False := by
  have f0 := fact98 h; have f1 := fact99 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact93 h; have f5 := fact109 n; have f6 := fact127 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 1) : False := by
  have f0 := fact99 h; have f1 := fact91 h; have f2 := fact92 h; have f3 := fact93 h
  have f4 := fact101 n; have f5 := fact128 q; have f6 := fact129 q; have f7 := fact130 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  have f0 := fact97 h; have f1 := fact91 h; have f2 := fact92 h; have f3 := fact131 h
  have f4 := fact108 h; have f5 := fact117 n; have f6 := fact132 q; have f7 := fact129 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 3) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact93 h
  have f4 := fact100 h; have f5 := fact124 n; have f6 := fact130 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 0) : False := by
  have f0 := fact99 h; have f1 := fact91 h; have f2 := fact92 h; have f3 := fact93 h
  have f4 := fact109 n; have f5 := fact133 q; have f6 := fact134 q; have f7 := fact135 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 1) : False := by
  have f0 := fact98 h; have f1 := fact99 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact93 h; have f5 := fact101 n; have f6 := fact136 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 2) : False := by
  have f0 := fact98 h; have f1 := fact99 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact93 h; have f5 := fact104 n; have f6 := fact134 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 3) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact93 h
  have f4 := fact100 h; have f5 := fact124 n; have f6 := fact135 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q n
    · exact cell_p02_0_1 h q n
    · exact cell_p02_0_2 h q n
    · exact cell_p02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q n
    · exact cell_p02_1_1 h q n
    · exact cell_p02_1_2 h q n
    · exact cell_p02_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q n
    · exact cell_p02_2_1 h q n
    · exact cell_p02_2_2 h q n
    · exact cell_p02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q n
    · exact cell_p02_3_1 h q n
    · exact cell_p02_3_2 h q n
    · exact cell_p02_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 0) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact141 h; have f5 := fact142 n; have f6 := fact143 n; have f7 := fact144 q
  have f8 := fact145 q; have f9 := fact146 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact148 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact151 n; have f6 := fact152 q; have f7 := fact145 q
  have f8 := fact146 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 2) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact149 h
  have f4 := fact140 h; have f5 := fact153 n; have f6 := fact145 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 3) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact154 h; have f5 := fact155 n; have f6 := fact156 n; have f7 := fact144 q
  have f8 := fact145 q; have f9 := fact146 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  have f0 := fact157 h; have f1 := fact147 h; have f2 := fact137 h; have f3 := fact158 h
  have f4 := fact138 h; have f5 := fact148 h; have f6 := fact159 h; have f7 := fact149 h
  have f8 := fact139 h; have f9 := fact140 h; have f10 := fact150 h; have f11 := fact160 n
  have f12 := fact142 n; have f13 := fact161 q; have f14 := fact162 q; have f15 := fact163 q
  have f16 := fact164 q; have f17 := fact165 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 1) : False := by
  have f0 := fact150 h; have f1 := fact166 h; have f2 := fact151 n; have f3 := fact167 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  have f0 := fact168 h; have f1 := fact147 h; have f2 := fact137 h; have f3 := fact158 h
  have f4 := fact138 h; have f5 := fact148 h; have f6 := fact159 h; have f7 := fact149 h
  have f8 := fact139 h; have f9 := fact140 h; have f10 := fact150 h; have f11 := fact153 n
  have f12 := fact169 n; have f13 := fact161 q; have f14 := fact170 q; have f15 := fact163 q
  have f16 := fact164 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  have f0 := fact147 h; have f1 := fact138 h; have f2 := fact149 h; have f3 := fact139 h
  have f4 := fact140 h; have f5 := fact150 h; have f6 := fact171 h; have f7 := fact172 n
  have f8 := fact173 q; have f9 := fact167 q; have f10 := fact174 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact149 h
  have f4 := fact140 h; have f5 := fact160 n; have f6 := fact175 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 1) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact149 h
  have f4 := fact140 h; have f5 := fact151 n; have f6 := fact176 q; have f7 := fact177 q
  have f8 := fact178 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact169 n; have f5 := fact176 q; have f6 := fact177 q; have f7 := fact178 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 3) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact148 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact172 n; have f6 := fact178 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 0) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact149 h
  have f4 := fact140 h; have f5 := fact160 n; have f6 := fact179 q; have f7 := fact180 q
  have f8 := fact181 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 1) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact149 h
  have f4 := fact140 h; have f5 := fact151 n; have f6 := fact182 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 2) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact149 h
  have f4 := fact140 h; have f5 := fact153 n; have f6 := fact180 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 3) : False := by
  have f0 := fact147 h; have f1 := fact137 h; have f2 := fact148 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact172 n; have f6 := fact181 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q n
    · exact cell_p10_0_1 h q n
    · exact cell_p10_0_2 h q n
    · exact cell_p10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q n
    · exact cell_p10_1_1 h q n
    · exact cell_p10_1_2 h q n
    · exact cell_p10_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q n
    · exact cell_p10_2_1 h q n
    · exact cell_p10_2_2 h q n
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q n
    · exact cell_p10_3_1 h q n
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 0) : False := by
  have f0 := fact183 h; have f1 := fact184 h; have f2 := fact185 h; have f3 := fact186 h
  have f4 := fact187 h; have f5 := fact188 n; have f6 := fact189 n; have f7 := fact190 q
  have f8 := fact191 q; have f9 := fact192 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact196 h; have f7 := fact197 n
  have f8 := fact198 q; have f9 := fact191 q; have f10 := fact192 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 2) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact199 n; have f7 := fact191 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 3) : False := by
  have f0 := fact183 h; have f1 := fact184 h; have f2 := fact185 h; have f3 := fact186 h
  have f4 := fact200 h; have f5 := fact201 n; have f6 := fact202 n; have f7 := fact190 q
  have f8 := fact191 q; have f9 := fact192 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  have f0 := fact203 h; have f1 := fact193 h; have f2 := fact183 h; have f3 := fact194 h
  have f4 := fact204 h; have f5 := fact185 h; have f6 := fact195 h; have f7 := fact186 h
  have f8 := fact196 h; have f9 := fact205 n; have f10 := fact188 n; have f11 := fact206 q
  have f12 := fact207 q; have f13 := fact208 q; have f14 := fact209 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 1) : False := by
  have f0 := fact196 h; have f1 := fact210 h; have f2 := fact197 n; have f3 := fact211 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact204 h; have f5 := fact185 h; have f6 := fact195 h; have f7 := fact186 h
  have f8 := fact196 h; have f9 := fact199 n; have f10 := fact212 n; have f11 := fact213 q
  have f12 := fact214 q; have f13 := fact215 q; have f14 := fact216 q; have f15 := fact208 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact186 h; have f7 := fact196 h
  have f8 := fact217 n; have f9 := fact218 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 0) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact205 n; have f7 := fact219 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 1) : False := by
  have f0 := fact203 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact204 h; have f5 := fact185 h; have f6 := fact195 h; have f7 := fact197 n
  have f8 := fact220 q; have f9 := fact221 q; have f10 := fact222 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  have f0 := fact183 h; have f1 := fact184 h; have f2 := fact185 h; have f3 := fact186 h
  have f4 := fact223 h; have f5 := fact212 n; have f6 := fact224 q; have f7 := fact221 q
  have f8 := fact222 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 3) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact196 h; have f7 := fact217 n
  have f8 := fact222 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 0) : False := by
  have f0 := fact203 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact204 h; have f5 := fact185 h; have f6 := fact195 h; have f7 := fact205 n
  have f8 := fact225 q; have f9 := fact226 q; have f10 := fact227 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 1) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact197 n; have f7 := fact228 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 2) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact199 n; have f7 := fact226 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 3) : False := by
  have f0 := fact193 h; have f1 := fact183 h; have f2 := fact194 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact195 h; have f6 := fact196 h; have f7 := fact217 n
  have f8 := fact227 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q n
    · exact cell_p11_0_1 h q n
    · exact cell_p11_0_2 h q n
    · exact cell_p11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q n
    · exact cell_p11_1_1 h q n
    · exact cell_p11_1_2 h q n
    · exact cell_p11_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q n
    · exact cell_p11_2_1 h q n
    · exact cell_p11_2_2 h q n
    · exact cell_p11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q n
    · exact cell_p11_3_1 h q n
    · exact cell_p11_3_2 h q n
    · exact cell_p11_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 0) : False := by
  have f0 := fact229 h; have f1 := fact230 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact234 h; have f6 := fact235 h; have f7 := fact236 h
  have f8 := fact237 n; have f9 := fact238 n; have f10 := fact239 q; have f11 := fact240 q
  have f12 := fact241 q; have f13 := fact242 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  have f0 := fact243 h; have f1 := fact244 h; have f2 := fact230 h; have f3 := fact233 h
  have f4 := fact245 h; have f5 := fact246 n; have f6 := fact240 q; have f7 := fact241 q
  have f8 := fact242 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 2) : False := by
  have f0 := fact244 h; have f1 := fact230 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact247 n; have f6 := fact241 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 3) : False := by
  have f0 := fact244 h; have f1 := fact231 h; have f2 := fact232 h; have f3 := fact233 h
  have f4 := fact248 n; have f5 := fact239 q; have f6 := fact242 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 0) : False := by
  have f0 := fact243 h; have f1 := fact229 h; have f2 := fact244 h; have f3 := fact230 h
  have f4 := fact232 h; have f5 := fact233 h; have f6 := fact234 h; have f7 := fact245 h
  have f8 := fact249 n; have f9 := fact237 n; have f10 := fact250 q; have f11 := fact251 q
  have f12 := fact252 q; have f13 := fact253 q; have f14 := fact254 q; have f15 := fact255 q
  have f16 := fact256 q; have f17 := fact257 q; have f18 := fact258 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 1) : False := by
  have f0 := fact245 h; have f1 := fact259 h; have f2 := fact246 n; have f3 := fact260 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  have f0 := fact243 h; have f1 := fact229 h; have f2 := fact261 h; have f3 := fact244 h
  have f4 := fact230 h; have f5 := fact262 h; have f6 := fact232 h; have f7 := fact233 h
  have f8 := fact245 h; have f9 := fact259 h; have f10 := fact247 n; have f11 := fact263 n
  have f12 := fact264 n; have f13 := fact250 q; have f14 := fact265 q; have f15 := fact252 q
  have f16 := fact253 q; have f17 := fact266 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  have f0 := fact229 h; have f1 := fact244 h; have f2 := fact232 h; have f3 := fact233 h
  have f4 := fact234 h; have f5 := fact245 h; have f6 := fact267 n; have f7 := fact268 q
  have f8 := fact260 q; have f9 := fact254 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 0) : False := by
  have f0 := fact244 h; have f1 := fact230 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact249 n; have f6 := fact269 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 1) : False := by
  have f0 := fact229 h; have f1 := fact244 h; have f2 := fact230 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact246 n; have f6 := fact270 q; have f7 := fact271 q
  have f8 := fact272 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 2) : False := by
  have f0 := fact243 h; have f1 := fact229 h; have f2 := fact230 h; have f3 := fact262 h
  have f4 := fact232 h; have f5 := fact234 h; have f6 := fact259 h; have f7 := fact264 n
  have f8 := fact273 q; have f9 := fact271 q; have f10 := fact272 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 3) : False := by
  have f0 := fact243 h; have f1 := fact244 h; have f2 := fact230 h; have f3 := fact233 h
  have f4 := fact245 h; have f5 := fact267 n; have f6 := fact272 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 0) : False := by
  have f0 := fact229 h; have f1 := fact244 h; have f2 := fact230 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact249 n; have f6 := fact274 q; have f7 := fact275 q
  have f8 := fact276 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 1) : False := by
  have f0 := fact244 h; have f1 := fact230 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact246 n; have f6 := fact277 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 2) : False := by
  have f0 := fact244 h; have f1 := fact230 h; have f2 := fact231 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact247 n; have f6 := fact275 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 3) : False := by
  have f0 := fact243 h; have f1 := fact244 h; have f2 := fact230 h; have f3 := fact233 h
  have f4 := fact245 h; have f5 := fact267 n; have f6 := fact276 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q n
    · exact cell_p12_0_1 h q n
    · exact cell_p12_0_2 h q n
    · exact cell_p12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q n
    · exact cell_p12_1_1 h q n
    · exact cell_p12_1_2 h q n
    · exact cell_p12_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q n
    · exact cell_p12_2_1 h q n
    · exact cell_p12_2_2 h q n
    · exact cell_p12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q n
    · exact cell_p12_3_1 h q n
    · exact cell_p12_3_2 h q n
    · exact cell_p12_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 0) : False := by
  have f0 := fact278 h; have f1 := fact279 h; have f2 := fact280 h; have f3 := fact281 n
  have f4 := fact282 q; have f5 := fact283 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact286 h; have f3 := fact279 h
  have f4 := fact287 h; have f5 := fact288 n; have f6 := fact289 q; have f7 := fact283 q
  have f8 := fact290 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 2) : False := by
  have f0 := fact285 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact280 h
  have f4 := fact293 h; have f5 := fact294 n; have f6 := fact295 n; have f7 := fact282 q
  have f8 := fact283 q; have f9 := fact290 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 3) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact291 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact296 n; have f6 := fact290 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  have f0 := fact297 h; have f1 := fact298 h; have f2 := fact284 h; have f3 := fact285 h
  have f4 := fact291 h; have f5 := fact286 h; have f6 := fact299 h; have f7 := fact279 h
  have f8 := fact280 h; have f9 := fact287 h; have f10 := fact300 h; have f11 := fact301 n
  have f12 := fact302 n; have f13 := fact281 n; have f14 := fact303 q; have f15 := fact304 q
  have f16 := fact305 q; have f17 := fact306 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 1) : False := by
  have f0 := fact287 h; have f1 := fact300 h; have f2 := fact288 n; have f3 := fact307 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  have f0 := fact284 h; have f1 := fact291 h; have f2 := fact279 h; have f3 := fact292 h
  have f4 := fact280 h; have f5 := fact287 h; have f6 := fact308 n; have f7 := fact309 q
  have f8 := fact307 q; have f9 := fact310 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact291 h; have f3 := fact286 h
  have f4 := fact279 h; have f5 := fact292 h; have f6 := fact280 h; have f7 := fact287 h
  have f8 := fact296 n; have f9 := fact311 n; have f10 := fact303 q; have f11 := fact307 q
  have f12 := fact312 q; have f13 := fact306 q; have f14 := fact313 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact291 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact301 n; have f6 := fact314 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 1) : False := by
  have f0 := fact285 h; have f1 := fact278 h; have f2 := fact279 h; have f3 := fact280 h
  have f4 := fact288 n; have f5 := fact315 q; have f6 := fact316 q; have f7 := fact317 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 2) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact286 h; have f3 := fact279 h
  have f4 := fact287 h; have f5 := fact308 n; have f6 := fact316 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact291 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact311 n; have f6 := fact315 q; have f7 := fact316 q
  have f8 := fact317 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 0) : False := by
  have f0 := fact285 h; have f1 := fact278 h; have f2 := fact279 h; have f3 := fact280 h
  have f4 := fact301 n; have f5 := fact318 q; have f6 := fact319 q; have f7 := fact320 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 1) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact291 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact288 n; have f6 := fact321 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 2) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact286 h; have f3 := fact279 h
  have f4 := fact287 h; have f5 := fact308 n; have f6 := fact319 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 3) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact291 h; have f3 := fact279 h
  have f4 := fact280 h; have f5 := fact296 n; have f6 := fact320 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q n
    · exact cell_m00_0_1 h q n
    · exact cell_m00_0_2 h q n
    · exact cell_m00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q n
    · exact cell_m00_1_1 h q n
    · exact cell_m00_1_2 h q n
    · exact cell_m00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q n
    · exact cell_m00_2_1 h q n
    · exact cell_m00_2_2 h q n
    · exact cell_m00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q n
    · exact cell_m00_3_1 h q n
    · exact cell_m00_3_2 h q n
    · exact cell_m00_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 0) : False := by
  have f0 := fact322 h; have f1 := fact323 h; have f2 := fact324 h; have f3 := fact325 h
  have f4 := fact326 h; have f5 := fact327 n; have f6 := fact328 n; have f7 := fact329 q
  have f8 := fact330 q; have f9 := fact331 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact335 h; have f7 := fact336 n
  have f8 := fact337 q; have f9 := fact330 q; have f10 := fact331 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 2) : False := by
  have f0 := fact322 h; have f1 := fact323 h; have f2 := fact324 h; have f3 := fact325 h
  have f4 := fact338 h; have f5 := fact339 n; have f6 := fact340 n; have f7 := fact329 q
  have f8 := fact330 q; have f9 := fact331 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 3) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact341 n; have f7 := fact331 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  have f0 := fact342 h; have f1 := fact343 h; have f2 := fact332 h; have f3 := fact333 h
  have f4 := fact322 h; have f5 := fact323 h; have f6 := fact344 h; have f7 := fact334 h
  have f8 := fact324 h; have f9 := fact325 h; have f10 := fact335 h; have f11 := fact345 n
  have f12 := fact327 n; have f13 := fact346 q; have f14 := fact347 q; have f15 := fact348 q
  have f16 := fact349 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 1) : False := by
  have f0 := fact335 h; have f1 := fact350 h; have f2 := fact336 n; have f3 := fact351 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  have f0 := fact342 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact344 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact325 h; have f7 := fact335 h
  have f8 := fact352 n; have f9 := fact353 q; have f10 := fact351 q; have f11 := fact354 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  have f0 := fact342 h; have f1 := fact343 h; have f2 := fact333 h; have f3 := fact322 h
  have f4 := fact344 h; have f5 := fact334 h; have f6 := fact324 h; have f7 := fact325 h
  have f8 := fact335 h; have f9 := fact341 n; have f10 := fact355 n; have f11 := fact346 q
  have f12 := fact356 q; have f13 := fact348 q; have f14 := fact349 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 0) : False := by
  have f0 := fact342 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact345 n; have f7 := fact357 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 1) : False := by
  have f0 := fact342 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact358 h; have f7 := fact336 n
  have f8 := fact359 q; have f9 := fact360 q; have f10 := fact361 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact335 h; have f7 := fact352 n
  have f8 := fact360 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact358 h; have f7 := fact355 n
  have f8 := fact359 q; have f9 := fact360 q; have f10 := fact361 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 0) : False := by
  have f0 := fact342 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact344 h; have f5 := fact334 h; have f6 := fact324 h; have f7 := fact345 n
  have f8 := fact362 q; have f9 := fact363 q; have f10 := fact364 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 1) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact336 n; have f7 := fact365 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact335 h; have f7 := fact352 n
  have f8 := fact363 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 3) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact334 h; have f5 := fact324 h; have f6 := fact341 n; have f7 := fact364 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q n
    · exact cell_m01_0_1 h q n
    · exact cell_m01_0_2 h q n
    · exact cell_m01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q n
    · exact cell_m01_1_1 h q n
    · exact cell_m01_1_2 h q n
    · exact cell_m01_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q n
    · exact cell_m01_2_1 h q n
    · exact cell_m01_2_2 h q n
    · exact cell_m01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q n
    · exact cell_m01_3_1 h q n
    · exact cell_m01_3_2 h q n
    · exact cell_m01_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 0) : False := by
  have f0 := fact366 h; have f1 := fact367 h; have f2 := fact368 h; have f3 := fact369 h
  have f4 := fact370 h; have f5 := fact371 n; have f6 := fact372 n; have f7 := fact373 q
  have f8 := fact374 q; have f9 := fact375 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  have f0 := fact376 h; have f1 := fact377 h; have f2 := fact367 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact380 n; have f6 := fact381 q; have f7 := fact374 q
  have f8 := fact375 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 2) : False := by
  have f0 := fact366 h; have f1 := fact367 h; have f2 := fact368 h; have f3 := fact369 h
  have f4 := fact382 h; have f5 := fact383 n; have f6 := fact384 n; have f7 := fact373 q
  have f8 := fact374 q; have f9 := fact375 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 3) : False := by
  have f0 := fact377 h; have f1 := fact367 h; have f2 := fact385 h; have f3 := fact368 h
  have f4 := fact378 h; have f5 := fact386 n; have f6 := fact375 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 0) : False := by
  have f0 := fact376 h; have f1 := fact366 h; have f2 := fact377 h; have f3 := fact368 h
  have f4 := fact378 h; have f5 := fact369 h; have f6 := fact379 h; have f7 := fact387 n
  have f8 := fact371 n; have f9 := fact388 q; have f10 := fact389 q; have f11 := fact390 q
  have f12 := fact391 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 1) : False := by
  have f0 := fact379 h; have f1 := fact392 h; have f2 := fact380 n; have f3 := fact393 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  have f0 := fact366 h; have f1 := fact377 h; have f2 := fact368 h; have f3 := fact378 h
  have f4 := fact369 h; have f5 := fact379 h; have f6 := fact394 n; have f7 := fact395 q
  have f8 := fact393 q; have f9 := fact396 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  have f0 := fact376 h; have f1 := fact366 h; have f2 := fact377 h; have f3 := fact367 h
  have f4 := fact368 h; have f5 := fact378 h; have f6 := fact369 h; have f7 := fact379 h
  have f8 := fact386 n; have f9 := fact397 n; have f10 := fact388 q; have f11 := fact393 q
  have f12 := fact398 q; have f13 := fact390 q; have f14 := fact391 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 0) : False := by
  have f0 := fact377 h; have f1 := fact367 h; have f2 := fact385 h; have f3 := fact368 h
  have f4 := fact378 h; have f5 := fact387 n; have f6 := fact399 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 1) : False := by
  have f0 := fact367 h; have f1 := fact385 h; have f2 := fact368 h; have f3 := fact378 h
  have f4 := fact380 n; have f5 := fact400 q; have f6 := fact401 q; have f7 := fact402 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 2) : False := by
  have f0 := fact376 h; have f1 := fact377 h; have f2 := fact367 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact394 n; have f6 := fact401 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  have f0 := fact366 h; have f1 := fact367 h; have f2 := fact368 h; have f3 := fact397 n
  have f4 := fact400 q; have f5 := fact401 q; have f6 := fact402 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 0) : False := by
  have f0 := fact367 h; have f1 := fact385 h; have f2 := fact368 h; have f3 := fact378 h
  have f4 := fact387 n; have f5 := fact403 q; have f6 := fact404 q; have f7 := fact405 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 1) : False := by
  have f0 := fact377 h; have f1 := fact367 h; have f2 := fact385 h; have f3 := fact368 h
  have f4 := fact378 h; have f5 := fact380 n; have f6 := fact406 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 2) : False := by
  have f0 := fact376 h; have f1 := fact377 h; have f2 := fact367 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact394 n; have f6 := fact404 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 3) : False := by
  have f0 := fact377 h; have f1 := fact367 h; have f2 := fact385 h; have f3 := fact368 h
  have f4 := fact378 h; have f5 := fact386 n; have f6 := fact405 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q n
    · exact cell_m02_0_1 h q n
    · exact cell_m02_0_2 h q n
    · exact cell_m02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q n
    · exact cell_m02_1_1 h q n
    · exact cell_m02_1_2 h q n
    · exact cell_m02_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q n
    · exact cell_m02_2_1 h q n
    · exact cell_m02_2_2 h q n
    · exact cell_m02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q n
    · exact cell_m02_3_1 h q n
    · exact cell_m02_3_2 h q n
    · exact cell_m02_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 0) : False := by
  have f0 := fact407 h; have f1 := fact408 h; have f2 := fact409 n; have f3 := fact410 q
  have f4 := fact411 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact414 h; have f3 := fact415 h
  have f4 := fact416 h; have f5 := fact417 n; have f6 := fact418 q; have f7 := fact411 q
  have f8 := fact419 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 2) : False := by
  have f0 := fact412 h; have f1 := fact407 h; have f2 := fact415 h; have f3 := fact408 h
  have f4 := fact420 n; have f5 := fact410 q; have f6 := fact411 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 3) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact407 h; have f3 := fact415 h
  have f4 := fact408 h; have f5 := fact421 n; have f6 := fact419 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact407 h; have f3 := fact414 h
  have f4 := fact415 h; have f5 := fact408 h; have f6 := fact416 h; have f7 := fact422 h
  have f8 := fact423 n; have f9 := fact424 n; have f10 := fact409 n; have f11 := fact425 q
  have f12 := fact426 q; have f13 := fact427 q; have f14 := fact428 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 1) : False := by
  have f0 := fact416 h; have f1 := fact422 h; have f2 := fact417 n; have f3 := fact429 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  have f0 := fact412 h; have f1 := fact407 h; have f2 := fact415 h; have f3 := fact430 h
  have f4 := fact408 h; have f5 := fact416 h; have f6 := fact431 h; have f7 := fact432 n
  have f8 := fact433 q; have f9 := fact429 q; have f10 := fact434 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  have f0 := fact435 h; have f1 := fact412 h; have f2 := fact413 h; have f3 := fact407 h
  have f4 := fact414 h; have f5 := fact415 h; have f6 := fact408 h; have f7 := fact416 h
  have f8 := fact422 h; have f9 := fact421 n; have f10 := fact436 n; have f11 := fact437 n
  have f12 := fact425 q; have f13 := fact438 q; have f14 := fact439 q; have f15 := fact428 q
  have f16 := fact440 q; have f17 := fact441 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact407 h; have f3 := fact415 h
  have f4 := fact408 h; have f5 := fact423 n; have f6 := fact442 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 1) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact407 h; have f3 := fact415 h
  have f4 := fact408 h; have f5 := fact417 n; have f6 := fact443 q; have f7 := fact444 q
  have f8 := fact445 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 2) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact414 h; have f3 := fact415 h
  have f4 := fact416 h; have f5 := fact432 n; have f6 := fact444 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  have f0 := fact435 h; have f1 := fact414 h; have f2 := fact422 h; have f3 := fact437 n
  have f4 := fact446 q; have f5 := fact445 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 0) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact407 h; have f3 := fact415 h
  have f4 := fact408 h; have f5 := fact423 n; have f6 := fact447 q; have f7 := fact448 q
  have f8 := fact449 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 1) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact407 h; have f3 := fact415 h
  have f4 := fact408 h; have f5 := fact417 n; have f6 := fact450 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 2) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact414 h; have f3 := fact415 h
  have f4 := fact416 h; have f5 := fact432 n; have f6 := fact448 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 3) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact407 h; have f3 := fact415 h
  have f4 := fact408 h; have f5 := fact421 n; have f6 := fact449 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q n
    · exact cell_m10_0_1 h q n
    · exact cell_m10_0_2 h q n
    · exact cell_m10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q n
    · exact cell_m10_1_1 h q n
    · exact cell_m10_1_2 h q n
    · exact cell_m10_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q n
    · exact cell_m10_2_1 h q n
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q n
    · exact cell_m10_3_1 h q n
    · exact cell_m10_3_2 h q n
    · exact cell_m10_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 0) : False := by
  have f0 := fact451 h; have f1 := fact452 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact455 n; have f5 := fact456 q; have f6 := fact457 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact460 h; have f7 := fact461 n
  have f8 := fact462 q; have f9 := fact457 q; have f10 := fact463 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 2) : False := by
  have f0 := fact451 h; have f1 := fact452 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact464 n; have f5 := fact456 q; have f6 := fact457 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 3) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact465 n; have f7 := fact463 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  have f0 := fact466 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact467 h; have f5 := fact468 h; have f6 := fact453 h; have f7 := fact454 h
  have f8 := fact460 h; have f9 := fact469 h; have f10 := fact470 n; have f11 := fact471 n
  have f12 := fact455 n; have f13 := fact472 q; have f14 := fact473 q; have f15 := fact474 q
  have f16 := fact475 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 1) : False := by
  have f0 := fact460 h; have f1 := fact469 h; have f2 := fact461 n; have f3 := fact476 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact477 h; have f7 := fact460 h
  have f8 := fact478 n; have f9 := fact479 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  have f0 := fact480 h; have f1 := fact466 h; have f2 := fact458 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact459 h; have f6 := fact467 h; have f7 := fact468 h
  have f8 := fact453 h; have f9 := fact454 h; have f10 := fact460 h; have f11 := fact469 h
  have f12 := fact465 n; have f13 := fact481 n; have f14 := fact482 n; have f15 := fact472 q
  have f16 := fact483 q; have f17 := fact484 q; have f18 := fact475 q; have f19 := fact485 q
  have f20 := fact486 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 0) : False := by
  have f0 := fact466 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact470 n; have f7 := fact487 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 1) : False := by
  have f0 := fact466 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact488 h; have f7 := fact461 n
  have f8 := fact489 q; have f9 := fact490 q; have f10 := fact491 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 2) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact460 h; have f7 := fact478 n
  have f8 := fact490 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact482 n; have f7 := fact489 q
  have f8 := fact490 q; have f9 := fact491 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 0) : False := by
  have f0 := fact466 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact468 h; have f5 := fact453 h; have f6 := fact454 h; have f7 := fact470 n
  have f8 := fact492 q; have f9 := fact493 q; have f10 := fact494 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 1) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact461 n; have f7 := fact495 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 2) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact460 h; have f7 := fact478 n
  have f8 := fact493 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 3) : False := by
  have f0 := fact458 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact459 h
  have f4 := fact453 h; have f5 := fact454 h; have f6 := fact465 n; have f7 := fact494 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q n
    · exact cell_m11_0_1 h q n
    · exact cell_m11_0_2 h q n
    · exact cell_m11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q n
    · exact cell_m11_1_1 h q n
    · exact cell_m11_1_2 h q n
    · exact cell_m11_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q n
    · exact cell_m11_2_1 h q n
    · exact cell_m11_2_2 h q n
    · exact cell_m11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q n
    · exact cell_m11_3_1 h q n
    · exact cell_m11_3_2 h q n
    · exact cell_m11_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 0) : False := by
  have f0 := fact496 h; have f1 := fact497 h; have f2 := fact498 n; have f3 := fact499 q
  have f4 := fact500 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  have f0 := fact501 h; have f1 := fact502 h; have f2 := fact503 h; have f3 := fact504 h
  have f4 := fact505 h; have f5 := fact506 n; have f6 := fact507 q; have f7 := fact500 q
  have f8 := fact508 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 2) : False := by
  have f0 := fact496 h; have f1 := fact502 h; have f2 := fact503 h; have f3 := fact497 h
  have f4 := fact504 h; have f5 := fact509 h; have f6 := fact510 h; have f7 := fact511 n
  have f8 := fact512 n; have f9 := fact499 q; have f10 := fact500 q; have f11 := fact508 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 3) : False := by
  have f0 := fact502 h; have f1 := fact503 h; have f2 := fact513 h; have f3 := fact497 h
  have f4 := fact504 h; have f5 := fact514 n; have f6 := fact508 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  have f0 := fact501 h; have f1 := fact496 h; have f2 := fact502 h; have f3 := fact503 h
  have f4 := fact497 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact515 h
  have f8 := fact516 n; have f9 := fact517 n; have f10 := fact498 n; have f11 := fact518 q
  have f12 := fact519 q; have f13 := fact520 q; have f14 := fact521 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 1) : False := by
  have f0 := fact505 h; have f1 := fact515 h; have f2 := fact506 n; have f3 := fact522 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  have f0 := fact496 h; have f1 := fact502 h; have f2 := fact497 h; have f3 := fact504 h
  have f4 := fact509 h; have f5 := fact505 h; have f6 := fact523 n; have f7 := fact524 q
  have f8 := fact522 q; have f9 := fact525 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  have f0 := fact501 h; have f1 := fact496 h; have f2 := fact502 h; have f3 := fact503 h
  have f4 := fact526 h; have f5 := fact497 h; have f6 := fact504 h; have f7 := fact509 h
  have f8 := fact505 h; have f9 := fact515 h; have f10 := fact514 n; have f11 := fact527 n
  have f12 := fact518 q; have f13 := fact528 q; have f14 := fact525 q; have f15 := fact521 q
  have f16 := fact529 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 0) : False := by
  have f0 := fact502 h; have f1 := fact503 h; have f2 := fact513 h; have f3 := fact497 h
  have f4 := fact504 h; have f5 := fact516 n; have f6 := fact530 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 1) : False := by
  have f0 := fact496 h; have f1 := fact502 h; have f2 := fact503 h; have f3 := fact497 h
  have f4 := fact504 h; have f5 := fact506 n; have f6 := fact531 q; have f7 := fact532 q
  have f8 := fact533 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 2) : False := by
  have f0 := fact501 h; have f1 := fact502 h; have f2 := fact503 h; have f3 := fact504 h
  have f4 := fact505 h; have f5 := fact523 n; have f6 := fact532 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 3) : False := by
  have f0 := fact496 h; have f1 := fact503 h; have f2 := fact497 h; have f3 := fact527 n
  have f4 := fact531 q; have f5 := fact532 q; have f6 := fact533 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 0) : False := by
  have f0 := fact496 h; have f1 := fact502 h; have f2 := fact503 h; have f3 := fact497 h
  have f4 := fact504 h; have f5 := fact516 n; have f6 := fact534 q; have f7 := fact535 q
  have f8 := fact536 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 1) : False := by
  have f0 := fact502 h; have f1 := fact503 h; have f2 := fact513 h; have f3 := fact497 h
  have f4 := fact504 h; have f5 := fact506 n; have f6 := fact537 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 2) : False := by
  have f0 := fact501 h; have f1 := fact502 h; have f2 := fact503 h; have f3 := fact504 h
  have f4 := fact505 h; have f5 := fact523 n; have f6 := fact535 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 3) : False := by
  have f0 := fact502 h; have f1 := fact503 h; have f2 := fact513 h; have f3 := fact497 h
  have f4 := fact504 h; have f5 := fact514 n; have f6 := fact536 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q n
    · exact cell_m12_0_1 h q n
    · exact cell_m12_0_2 h q n
    · exact cell_m12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q n
    · exact cell_m12_1_1 h q n
    · exact cell_m12_1_2 h q n
    · exact cell_m12_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q n
    · exact cell_m12_2_1 h q n
    · exact cell_m12_2_2 h q n
    · exact cell_m12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q n
    · exact cell_m12_3_1 h q n
    · exact cell_m12_3_2 h q n
    · exact cell_m12_3_3 h q n

/-- **The pieces of the short L entry of sign `+` lie in the Q slot** at a `2` exit, in register
coordinates. -/
theorem arith : Arith false true := by
  intro r prev par sec h sign m lat i hc
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact case_p00 ⟨h,m,lat⟩ i hc
  · exact case_p01 ⟨h,m,lat⟩ i hc
  · exact case_p02 ⟨h,m,lat⟩ i hc
  · exact case_p10 ⟨h,m,lat⟩ i hc
  · exact case_p11 ⟨h,m,lat⟩ i hc
  · exact case_p12 ⟨h,m,lat⟩ i hc
  · exact case_m00 ⟨h,m,lat⟩ i hc
  · exact case_m01 ⟨h,m,lat⟩ i hc
  · exact case_m02 ⟨h,m,lat⟩ i hc
  · exact case_m10 ⟨h,m,lat⟩ i hc
  · exact case_m11 ⟨h,m,lat⟩ i hc
  · exact case_m12 ⟨h,m,lat⟩ i hc

end FLatticePaper.Tiles.LSlotTestsTwoPlus
