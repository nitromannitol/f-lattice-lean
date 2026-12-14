import FLatticePaper.Tiles.AltParentMinusBounds

/-! A point of the negative even interface at a two exit belongs to one of its two common grandparents. -/

namespace FLatticePaper.Tiles.AltParentMinusTwoBounds

open CorrectedRegisterDiagram CorrectedLevelTests AltParentMinusFrame AltParentMinusBounds
open scoped AltParentMinusBounds

section
open FLatticePaper.Farey FLatticePaper.Construction

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [
      level, signed, width, testPoint, doubleX, pixel, right, shape, block, corner, directions,
      AltParentSharedFrame.shape, AltParentSharedFrame.block, orientation, Shape.probe, Shape.line,
      Probe.line, Line.fact, bias, displacement, oldOdd, oldEven, inSector, Fin.ext_iff,
      Prod.smul_mk, mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact3 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact5 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact6 {r : Register} (b0 : Inside false r 1 false 0 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact7 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact8 {r : Register} (b0 : Outside false r 1 false 0 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact9 {r : Register} (b0 : Outside false r 1 false 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact10 {r : Register} (b0 : Inside false r 1 false 0 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact11 {r : Register} (b0 : Outside false r 1 false 0 4 2) :
    r.X ≤ 4 + (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) := by
  normalize_fact b0 0

private theorem fact12 {r : Register} (b0 : Outside false r 1 false 0 4 3) :
    r.T ≤ 4 + (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Outside false r 1 false 0 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Outside false r 1 false 0 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact15 {r : Register} (b0 : Outside false r 1 false 0 3 3) :
    r.M ≤ 4 + (r.X - (1 + (-1 + r.T + r.T)) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact17 {r : Register} (b0 : Outside false r 1 false 0 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) < -2 ∨ r.X - (1 + (-1 + r.T + r.T)) +
      r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact18 {r : Register} (b0 : Inside false r 1 false 0 0) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact19 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.Y - r.M + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact20 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.M < 2 + r.X ∨ 2 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact21 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.M < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact22 {r : Register} (b0 : Inside false r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact23 {r : Register} (b0 : Inside false r 1 false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact24 {r : Register} (b0 : Frame false r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact25 {r : Register} (b0 : Frame false r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact26 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact27 {r : Register} (b0 : Outside false r 1 false 0 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.n) < 2 ∨ 2 *
      (r.M - r.T - r.T) < -(2 * (-1 + (r.n + r.d + (1 + (-1 + r.T + r.T) - r.X)))) := by
  normalize_fact b0 7

private theorem fact28 {r : Register} (b0 : Outside false r 1 false 0 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X
      - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.d := by
  normalize_fact b0 7

private theorem fact29 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact30 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact31 {r : Register} (b0 : Frame false r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact32 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M - r.T - r.T + r.n < r.X - (1 + (-1 + r.T + r.T)) ∨ r.X - (1 + (-1 + r.T + r.T)) < r.M - r.T
      - r.T + r.n ∨ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact33 {r : Register} (b0 : Outside false r 1 false 0 4 3) :
    r.T + r.n < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact34 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.Y - r.M + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact35 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.Y - r.M + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact36 {r : Register} (b0 : Inside false r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact37 {r : Register} (b0 : Outside false r 1 false 0 3 2) :
    r.X ≤ 4 + (1 + (-1 + r.T + r.T)) := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Frame false r 1 false 0) :
    r.T + r.n < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) ∨ r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) < r.T + r.n ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact39 {r : Register} (b0 : Outside false r 1 false 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact40 {r : Register} (b0 : Outside false r 1 false 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact41 {r : Register} (b0 : Inside false r 1 false 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact42 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact43 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact44 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact45 {r : Register} (b0 : Frame false r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact46 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact47 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact48 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact49 {r : Register} (b0 : Inside false r 1 false 1 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact50 {r : Register} (b0 : Outside false r 1 false 1 4 3) :
    r.T ≤ 4 + (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Outside false r 1 false 1 3 3) :
    r.M ≤ 4 + (r.X - (1 + (-1 + r.T + r.T)) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Outside false r 1 false 1 4 2) :
    r.X ≤ 4 + (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Frame false r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact54 {r : Register} (b0 : Frame false r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact55 {r : Register} (b0 : Frame false r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact56 {r : Register} (b0 : Outside false r 1 false 1 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.n < -1 ∨ r.T - (r.M - r.T) <
      -(2 * (r.X - (1 + (-1 + r.T + r.T)) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact57 {r : Register} (b0 : Inside false r 1 false 1 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact58 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact59 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.M < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact60 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact61 {r : Register} (b0 : Inside false r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact62 {r : Register} (b0 : Frame false r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact63 {r : Register} (b0 : Outside false r 1 false 1 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Outside false r 1 false 1 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n)) < 3 ∨ 3 *
      (r.M - r.T - r.T) < -(2 * (-1 + (-r.d + (1 + (-1 + r.T + r.T) - r.X)))) := by
  normalize_fact b0 8

private theorem fact65 {r : Register} (b0 : Outside false r 1 false 1 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.n < 1 ∨ r.T < r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact66 {r : Register} (b0 : Inside false r 1 false 1 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact67 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact68 {r : Register} (b0 : Outside false r 1 false 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d - r.n)) :=
      by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact70 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M - r.T - r.T + r.n < r.X - (1 + (-1 + r.T + r.T)) ∨ r.X - (1 + (-1 + r.T + r.T)) < r.M - r.T
      - r.T + r.n ∨ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact71 {r : Register} (b0 : Outside false r 1 false 1 4 3) :
    r.T + r.n < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact72 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.Y - r.M + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 2

private theorem fact73 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.Y - r.M + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 3

private theorem fact74 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.Y - r.M + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 4

private theorem fact75 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.M < 3 + r.X ∨ 3 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact76 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.M < 2 + r.X ∨ 2 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact77 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact78 {r : Register} (b0 : Inside false r 1 false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact79 {r : Register} (b0 : Outside false r 1 false 1 3 2) :
    r.X ≤ 4 + (1 + (-1 + r.T + r.T)) := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Frame false r 1 false 1) :
    r.T + r.n < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) ∨ r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) < r.T + r.n ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact81 {r : Register} (b0 : Outside false r 1 false 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact82 {r : Register} (b0 : Outside false r 1 false 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact83 {r : Register} (b0 : Outside false r 1 false 1 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.Y - r.M + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 1

private theorem fact85 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact86 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact87 {r : Register} (b0 : Frame false r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact88 {r : Register} (b0 : Frame false r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact89 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact90 {r : Register} (b0 : Frame false r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact91 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact92 {r : Register} (b0 : Inside false r 1 false 2 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact93 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact94 {r : Register} (b0 : Outside false r 1 false 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d - r.n)) :=
      by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Inside false r 1 false 2 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact96 {r : Register} (b0 : Outside false r 1 false 2 4 2) :
    r.X ≤ 4 + (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) := by
  normalize_fact b0 0

private theorem fact97 {r : Register} (b0 : Outside false r 1 false 2 4 3) :
    r.T ≤ 4 + (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Outside false r 1 false 2 3 3) :
    r.M ≤ 4 + (r.X - (1 + (-1 + r.T + r.T)) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Frame false r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact100 {r : Register} (b0 : Frame false r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact101 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact102 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.n < -1 ∨ r.T - (r.M - r.T) <
      -(2 * (r.X - (1 + (-1 + r.T + r.T)) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact103 {r : Register} (b0 : Inside false r 1 false 2 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact104 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact105 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.M < 3 + r.X ∨ 3 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact106 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.M < 2 + r.X ∨ 2 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact107 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.M < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact108 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact109 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact110 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact111 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact112 {r : Register} (b0 : Frame false r 1 false 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact113 {r : Register} (b0 : Outside false r 1 false 2 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n)) < 3 ∨ 3 *
      (r.M - r.T - r.T) < -(2 * (-1 + (-r.d + (1 + (-1 + r.T + r.T) - r.X)))) := by
  normalize_fact b0 8

private theorem fact114 {r : Register} (b0 : Outside false r 1 false 2 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact115 {r : Register} (b0 : Frame false r 1 false 2) :
    r.M - r.T - r.T + r.n < r.X - (1 + (-1 + r.T + r.T)) ∨ r.X - (1 + (-1 + r.T + r.T)) < r.M - r.T
      - r.T + r.n ∨ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact116 {r : Register} (b0 : Outside false r 1 false 2 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact117 {r : Register} (b0 : Outside false r 1 false 2 4 3) :
    r.T + r.n < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact118 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact119 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact120 {r : Register} (b0 : Outside false r 1 false 2 3 2) :
    r.X ≤ 4 + (1 + (-1 + r.T + r.T)) := by
  normalize_fact b0 0

private theorem fact121 {r : Register} (b0 : Frame false r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact122 {r : Register} (b0 : Frame false r 1 false 2) :
    r.T + r.n < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) ∨ r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) < r.T + r.n ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact123 {r : Register} (b0 : Outside false r 1 false 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact124 {r : Register} (b0 : Outside false r 1 false 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact125 {r : Register} (b0 : Outside false r 1 false 2 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.n < 1 ∨ r.T < r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact126 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 1

private theorem fact127 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 2

private theorem fact128 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 3

private theorem fact129 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 4

private theorem fact130 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact131 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact132 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact133 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact134 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact135 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact136 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact137 {r : Register} (b0 : Inside false r 1 true 0 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact138 {r : Register} (b0 : Outside false r 1 true 0 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact139 {r : Register} (b0 : Outside false r 1 true 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1))) := by
  normalize_fact b0 0

private theorem fact140 {r : Register} (b0 : Inside false r 1 true 0 1) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact141 {r : Register} (b0 : Outside false r 1 true 0 4 2) :
    r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact142 {r : Register} (b0 : Outside false r 1 true 0 4 3) :
    r.T ≤ 4 + (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact143 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M ≤ 4 + (r.X - (1 + (-1 + r.T + r.T)) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact144 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact145 {r : Register} (b0 : Frame false r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact146 {r : Register} (b0 : Outside false r 1 true 0 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) < -2 ∨ r.X - (1 + (-1 + r.T + r.T)) +
      r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact147 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact148 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact149 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact150 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact151 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact152 {r : Register} (b0 : Inside false r 1 true 0 0) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact153 {r : Register} (b0 : Inside false r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact154 {r : Register} (b0 : Frame false r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact155 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact156 {r : Register} (b0 : Outside false r 1 true 0 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact157 {r : Register} (b0 : Outside false r 1 true 0 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1))) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (1 + (-1 + r.T + r.T) - r.X))) := by
  normalize_fact b0 7

private theorem fact158 {r : Register} (b0 : Outside false r 1 true 0 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact159 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact160 {r : Register} (b0 : Frame false r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact161 {r : Register} (b0 : Inside false r 1 true 0 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact162 {r : Register} (b0 : Frame false r 1 true 0) :
    r.M - r.T - r.T < r.X - (1 + (-1 + r.T + r.T)) + r.n ∨ r.X - (1 + (-1 + r.T + r.T)) + r.n < r.M
      - r.T - r.T ∨ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d - r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact163 {r : Register} (b0 : Frame false r 1 true 0) :
    r.T < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n ∨ r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n < r.T ∨ r.M +
      (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y
      - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1)

private theorem fact164 {r : Register} (b0 : Outside false r 1 true 0 4 3) :
    r.T < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact165 {r : Register} (b0 : Outside false r 1 true 0 4 3) :
    r.T - (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n) < 1 ∨ 2 * r.T < 1 -
      (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact166 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact167 {r : Register} (b0 : Inside false r 1 true 0 0) :
    r.Y - r.M < 2 * r.T ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact168 {r : Register} (b0 : Inside false r 1 true 0 2) :
    r.Y ≤ r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact169 {r : Register} (b0 : Inside false r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact170 {r : Register} (b0 : Outside false r 1 true 0 3 2) :
    r.X - (1 + (-1 + r.T + r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact171 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M - r.T - r.T < r.X - (1 + (-1 + r.T + r.T)) + r.n ∨ 0 < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact172 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + r.n) < 1 ∨ r.M - 2 * r.T < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact173 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact174 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact175 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact176 {r : Register} (b0 : Frame false r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact177 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact178 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact179 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact180 {r : Register} (b0 : Inside false r 1 true 1 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact181 {r : Register} (b0 : Outside false r 1 true 1 4 3) :
    r.T ≤ 4 + (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact182 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M ≤ 4 + (r.X - (1 + (-1 + r.T + r.T)) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact183 {r : Register} (b0 : Outside false r 1 true 1 4 2) :
    r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact184 {r : Register} (b0 : Frame false r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact185 {r : Register} (b0 : Frame false r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact186 {r : Register} (b0 : Outside false r 1 true 1 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) < -2 ∨ r.X - (1 + (-1 + r.T + r.T)) +
      r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact187 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact188 {r : Register} (b0 : Inside false r 1 true 1 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact189 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact190 {r : Register} (b0 : Inside false r 1 true 1 0) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact191 {r : Register} (b0 : Inside false r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact192 {r : Register} (b0 : Outside false r 1 true 1 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1))) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (1 + (-1 + r.T + r.T) - r.X))) := by
  normalize_fact b0 7

private theorem fact193 {r : Register} (b0 : Outside false r 1 true 1 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact194 {r : Register} (b0 : Inside false r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact195 {r : Register} (b0 : Frame false r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact196 {r : Register} (b0 : Outside false r 1 true 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1))) := by
  normalize_fact b0 0

private theorem fact197 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M - r.T - r.T < r.X - (1 + (-1 + r.T + r.T)) + r.n ∨ r.X - (1 + (-1 + r.T + r.T)) + r.n < r.M
      - r.T - r.T ∨ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d - r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact198 {r : Register} (b0 : Frame false r 1 true 1) :
    r.T < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n ∨ r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n < r.T ∨ r.M +
      (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y
      - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1)

private theorem fact199 {r : Register} (b0 : Outside false r 1 true 1 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact200 {r : Register} (b0 : Outside false r 1 true 1 4 3) :
    r.T < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact201 {r : Register} (b0 : Outside false r 1 true 1 4 3) :
    r.T - (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n) < 1 ∨ 2 * r.T < 1 -
      (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact202 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact203 {r : Register} (b0 : Inside false r 1 true 1 0) :
    r.Y - r.M < 2 * r.T ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact204 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact205 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact206 {r : Register} (b0 : Inside false r 1 true 1 2) :
    r.Y ≤ r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact207 {r : Register} (b0 : Inside false r 1 true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact208 {r : Register} (b0 : Outside false r 1 true 1 3 2) :
    r.X - (1 + (-1 + r.T + r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact209 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M - r.T - r.T < r.X - (1 + (-1 + r.T + r.T)) + r.n ∨ 0 < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact210 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + r.n) < 1 ∨ r.M - 2 * r.T < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact211 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact212 {r : Register} (b0 : Frame false r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact213 {r : Register} (b0 : Frame false r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact214 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact215 {r : Register} (b0 : Frame false r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact216 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact217 {r : Register} (b0 : Inside false r 1 true 2 1) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact218 {r : Register} (b0 : Outside false r 1 true 2 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact219 {r : Register} (b0 : Outside false r 1 true 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1))) := by
  normalize_fact b0 0

private theorem fact220 {r : Register} (b0 : Inside false r 1 true 2 1) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact221 {r : Register} (b0 : Outside false r 1 true 2 4 2) :
    r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact222 {r : Register} (b0 : Outside false r 1 true 2 4 3) :
    r.T ≤ 4 + (r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact223 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M ≤ 4 + (r.X - (1 + (-1 + r.T + r.T)) + (r.d + -r.n)) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact224 {r : Register} (b0 : Frame false r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact225 {r : Register} (b0 : Outside false r 1 true 2 3 0) :
    r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) < -2 ∨ r.X - (1 + (-1 + r.T + r.T)) +
      r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact226 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact227 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact228 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact229 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -2 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact230 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -1 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact231 {r : Register} (b0 : Inside false r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact232 {r : Register} (b0 : Frame false r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact233 {r : Register} (b0 : Frame false r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact234 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact235 {r : Register} (b0 : Outside false r 1 true 2 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1))) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (1 + (-1 + r.T + r.T) - r.X))) := by
  normalize_fact b0 7

private theorem fact236 {r : Register} (b0 : Outside false r 1 true 2 4 0) :
    r.Y - (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact237 {r : Register} (b0 : Inside false r 1 true 2 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact238 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M - r.T - r.T < r.X - (1 + (-1 + r.T + r.T)) + (r.d + -r.n) ∨ r.X - (1 + (-1 + r.T + r.T)) +
      (r.d + -r.n) < r.M - r.T - r.T ∨ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.d + 2 ≤ 0 ∨
      r.M ≤ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.d + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact239 {r : Register} (b0 : Outside false r 1 true 2 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact240 {r : Register} (b0 : Outside false r 1 true 2 4 3) :
    r.T < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (r.d + -r.n) ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact241 {r : Register} (b0 : Inside false r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact242 {r : Register} (b0 : Outside false r 1 true 2 3 2) :
    r.X - (1 + (-1 + r.T + r.T)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact243 {r : Register} (b0 : Frame false r 1 true 2) :
    r.T < r.X - (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (r.d + -r.n) ∨ r.X -
      (1 + (r.M - r.T - r.T + -1 + -1 + r.T)) + (r.d + -r.n) < r.T ∨ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y -
      (2 * r.T + (-2 + (r.M - 2 * r.T) + (r.M - 2 * r.T) + 1)) + 2 * r.d - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact244 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + (r.d + -r.n)) < 1 ∨ r.M - 2 * r.T < r.Y -
      (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.d + 2 := by
  normalize_fact b0 6

private theorem fact245 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + (-1 + r.T + r.T)) + (r.d + -r.n)) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y
      - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.d + 2 := by
  normalize_fact b0 7

private theorem fact246 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact247 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact248 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact249 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact250 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact251 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact252 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact253 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact254 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact255 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact256 {r : Register} (b0 : Outside false r (-1) false 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact257 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact258 {r : Register} (b0 : Outside false r (-1) false 0 4 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (2 - r.T)) := by
  normalize_fact b0 0

private theorem fact259 {r : Register} (b0 : Outside false r (-1) false 0 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (2 - r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact260 {r : Register} (b0 : Frame false r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact261 {r : Register} (b0 : Outside false r (-1) false 0 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact262 {r : Register} (b0 : Outside false r (-1) false 0 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact263 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (1 - r.T)) := by
  normalize_fact b0 0

private theorem fact264 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact265 {r : Register} (b0 : Frame false r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact266 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 *
      (r.X - (r.T + r.T + -1 + (1 - r.T)) + r.d) := by
  normalize_fact b0 6

private theorem fact267 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact268 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.X < r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact269 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact270 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact271 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact272 {r : Register} (b0 : Outside false r (-1) false 0 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.n) < 1 ∨ r.M - r.T - r.T < 2
      * (1 - (r.X - (r.T + r.T + -1 + (1 - r.T)) + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact273 {r : Register} (b0 : Outside false r (-1) false 0 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n) < 0 ∨ r.d < r.T + r.T
      + -1 + (2 - r.T) - r.X := by
  normalize_fact b0 5

private theorem fact274 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact275 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.Y - r.M + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact276 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact277 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact278 {r : Register} (b0 : Frame false r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact279 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact280 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.T + r.T + -1 + (1 - r.T) < r.X ∨ r.X < r.T + r.T + -1 + (1 - r.T) ∨ r.Y ≤ -2 + 2 * r.T +
      (r.M - 2 * r.T + 1) ∨ r.M ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact281 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.T + r.T + -1 + (2 - r.T) < r.X ∨ r.X < r.T + r.T + -1 + (2 - r.T) ∨ r.M + r.Y ≤ -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) ∨ -2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) ≤
      r.Y := by
  normalize_fact gap b0 4 2 0 (-1)

private theorem fact282 {r : Register} (b0 : Outside false r (-1) false 0 4 2) :
    r.X < r.T + r.T + -1 + (2 - r.T) ∨ r.Y < -2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) :=
      by
  normalize_fact b0 5

private theorem fact283 {r : Register} (b0 : Outside false r (-1) false 0 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) < 1 ∨ 2 * r.T < -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) - r.Y := by
  normalize_fact b0 6

private theorem fact284 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.Y - r.M + 2 * r.n < 4 + 2 * r.T ∨ r.X + (-r.d + -r.n) + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact285 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.Y - r.M + 2 * r.n < 2 * r.T ∨ r.X + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact286 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.X < 2 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact287 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.X < 1 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact288 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact289 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X < r.T + r.T + -1 + (1 - r.T) ∨ -2 + 2 * r.T + (r.M - 2 * r.T + 1) < r.Y := by
  normalize_fact b0 5

private theorem fact290 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) < 1 ∨ r.M - 2 * r.T < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) := by
  normalize_fact b0 6

private theorem fact291 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.Y - r.M + 2 * r.n < 3 + 2 * r.T ∨ r.X + (-r.d + -r.n) + 1 ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact292 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.Y - r.M + 2 * r.n < 2 + 2 * r.T ∨ r.X + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact293 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.Y - r.M + 2 * r.n < 1 + 2 * r.T ∨ r.X + (-r.d + -r.n) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact294 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact295 {r : Register} (b0 : Outside false r (-1) false 0 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T)) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact296 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact297 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact298 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact299 {r : Register} (b0 : Frame false r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact300 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact301 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact302 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact303 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact304 {r : Register} (b0 : Outside false r (-1) false 1 4 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (2 - r.T)) := by
  normalize_fact b0 0

private theorem fact305 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (1 - r.T)) := by
  normalize_fact b0 0

private theorem fact306 {r : Register} (b0 : Outside false r (-1) false 1 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (2 - r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact307 {r : Register} (b0 : Frame false r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact308 {r : Register} (b0 : Frame false r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact309 {r : Register} (b0 : Outside false r (-1) false 1 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact310 {r : Register} (b0 : Outside false r (-1) false 1 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.X -
      (r.T + r.T + -1 + (1 - r.T)) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact311 {r : Register} (b0 : Outside false r (-1) false 1 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact312 {r : Register} (b0 : Outside false r (-1) false 1 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.n < 1 ∨ r.T < r.n + r.d +
      (r.T + r.T + -1 + (2 - r.T) - r.X) := by
  normalize_fact b0 6

private theorem fact313 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    1 < 2 * r.T - (r.Y - r.M + (r.d - r.n)) ∨ r.X + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact314 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.X < r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact315 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact316 {r : Register} (b0 : Outside false r (-1) false 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact317 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact318 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact319 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact320 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.T + r.T + -1 + (1 - r.T) < r.X ∨ r.X < r.T + r.T + -1 + (1 - r.T) ∨ r.Y ≤ -2 + 2 * r.T +
      (r.M - 2 * r.T + 1) ∨ r.M ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact321 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.T + r.T + -1 + (2 - r.T) < r.X ∨ r.X < r.T + r.T + -1 + (2 - r.T) ∨ r.M + r.Y ≤ -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) ∨ -2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) ≤
      r.Y := by
  normalize_fact gap b0 4 2 0 (-1)

private theorem fact322 {r : Register} (b0 : Outside false r (-1) false 1 4 2) :
    r.X < r.T + r.T + -1 + (2 - r.T) ∨ r.Y < -2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) :=
      by
  normalize_fact b0 5

private theorem fact323 {r : Register} (b0 : Outside false r (-1) false 1 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) < 1 ∨ 2 * r.T < -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) - r.Y := by
  normalize_fact b0 6

private theorem fact324 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact325 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.X < 2 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact326 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.X < 1 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact327 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact328 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact329 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X < r.T + r.T + -1 + (1 - r.T) ∨ -2 + 2 * r.T + (r.M - 2 * r.T + 1) < r.Y := by
  normalize_fact b0 5

private theorem fact330 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) < 1 ∨ r.M - 2 * r.T < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) := by
  normalize_fact b0 6

private theorem fact331 {r : Register} (b0 : Outside false r (-1) false 1 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T)) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact332 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact333 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact334 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact335 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact336 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact337 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact338 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact339 {r : Register} (b0 : Outside false r (-1) false 2 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact340 {r : Register} (b0 : Outside false r (-1) false 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact341 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact342 {r : Register} (b0 : Outside false r (-1) false 2 4 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (2 - r.T)) := by
  normalize_fact b0 0

private theorem fact343 {r : Register} (b0 : Outside false r (-1) false 2 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (2 - r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact344 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (1 - r.T)) := by
  normalize_fact b0 0

private theorem fact345 {r : Register} (b0 : Frame false r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact346 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact347 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact348 {r : Register} (b0 : Outside false r (-1) false 2 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.n < 0 ∨ 0 < r.X -
      (r.T + r.T + -1 + (1 - r.T)) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact349 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.T + (r.n + r.d) ≤ r.X := by
  normalize_fact b0 0 4

private theorem fact350 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.X < r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact351 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact352 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact353 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact354 {r : Register} (b0 : Outside false r (-1) false 2 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.X -
      (r.T + r.T + -1 + (1 - r.T)) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact355 {r : Register} (b0 : Outside false r (-1) false 2 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact356 {r : Register} (b0 : Frame false r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact357 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact358 {r : Register} (b0 : Frame false r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact359 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.T + r.T + -1 + (1 - r.T) < r.X ∨ r.X < r.T + r.T + -1 + (1 - r.T) ∨ r.Y ≤ -2 + 2 * r.T +
      (r.M - 2 * r.T + 1) ∨ r.M ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact360 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.T + r.T + -1 + (2 - r.T) < r.X ∨ r.X < r.T + r.T + -1 + (2 - r.T) ∨ r.M + r.Y ≤ -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) ∨ -2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) ≤
      r.Y := by
  normalize_fact gap b0 4 2 0 (-1)

private theorem fact361 {r : Register} (b0 : Outside false r (-1) false 2 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact362 {r : Register} (b0 : Outside false r (-1) false 2 4 2) :
    r.X < r.T + r.T + -1 + (2 - r.T) ∨ r.Y < -2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) :=
      by
  normalize_fact b0 5

private theorem fact363 {r : Register} (b0 : Outside false r (-1) false 2 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) < 1 ∨ 2 * r.T < -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) - r.Y := by
  normalize_fact b0 6

private theorem fact364 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact365 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    1 < 2 * r.T - (r.Y - r.M + (r.d - r.n)) ∨ r.X + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact366 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.X < 1 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact367 {r : Register} (b0 : Frame false r (-1) false 2) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact368 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X < r.T + r.T + -1 + (1 - r.T) ∨ -2 + 2 * r.T + (r.M - 2 * r.T + 1) < r.Y := by
  normalize_fact b0 5

private theorem fact369 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) < 1 ∨ r.M - 2 * r.T < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) := by
  normalize_fact b0 6

private theorem fact370 {r : Register} (b0 : Outside false r (-1) false 2 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T)) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact371 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact372 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact373 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact374 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact375 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact376 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact377 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact378 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact379 {r : Register} (b0 : Outside false r (-1) true 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1))) := by
  normalize_fact b0 0

private theorem fact380 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact381 {r : Register} (b0 : Outside false r (-1) true 0 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact382 {r : Register} (b0 : Outside false r (-1) true 0 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (2 - r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact383 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact384 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact385 {r : Register} (b0 : Frame false r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact386 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 *
      (r.X - (r.T + r.T + -1 + (1 - r.T)) + r.d) := by
  normalize_fact b0 6

private theorem fact387 {r : Register} (b0 : Outside false r (-1) true 0 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact388 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact389 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n < 1 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact390 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact391 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact392 {r : Register} (b0 : Frame false r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact393 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact394 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n < 2 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact395 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact396 {r : Register} (b0 : Outside false r (-1) true 0 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1))) < 1 ∨ r.M - r.T - r.T < 2 *
      (1 - (r.X - (r.T + r.T + -1 + (1 - r.T)))) := by
  normalize_fact b0 6

private theorem fact397 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact398 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact399 {r : Register} (b0 : Frame false r (-1) true 0) :
    0 < r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1 + (1 - r.T)) +
      (r.d + -r.n) < 0 ∨ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact400 {r : Register} (b0 : Outside false r (-1) true 0 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact401 {r : Register} (b0 : Outside false r (-1) true 0 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) + (r.d + -r.n) < 0 ∨ 2 * r.d < -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) - r.Y := by
  normalize_fact b0 5

private theorem fact402 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n < r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact403 {r : Register} (b0 : Frame false r (-1) true 0) :
    0 < r.X - (r.T + r.T + -1 + (2 - r.T)) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1 + (2 - r.T)) +
      (r.d + -r.n) < 0 ∨ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.d ≤ 0
      ∨ r.M ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 0

private theorem fact404 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact405 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact406 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.Y - r.M < 4 + 2 * r.T ∨ r.X + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact407 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.Y - r.M < 2 * r.T ∨ r.X + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact408 {r : Register} (b0 : Outside false r (-1) true 0 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T)) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact409 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact410 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact411 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact412 {r : Register} (b0 : Frame false r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact413 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact414 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact415 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact416 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact417 {r : Register} (b0 : Outside false r (-1) true 1 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact418 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact419 {r : Register} (b0 : Outside false r (-1) true 1 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (2 - r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact420 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact421 {r : Register} (b0 : Frame false r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact422 {r : Register} (b0 : Frame false r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact423 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 *
      (r.X - (r.T + r.T + -1 + (1 - r.T)) + r.d) := by
  normalize_fact b0 6

private theorem fact424 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact425 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.X + r.n < 1 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact426 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact427 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact428 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact429 {r : Register} (b0 : Outside false r (-1) true 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1))) := by
  normalize_fact b0 0

private theorem fact430 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact431 {r : Register} (b0 : Outside false r (-1) true 1 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact432 {r : Register} (b0 : Outside false r (-1) true 1 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1))) < 1 ∨ r.M - r.T - r.T < 2 *
      (1 - (r.X - (r.T + r.T + -1 + (1 - r.T)))) := by
  normalize_fact b0 6

private theorem fact433 {r : Register} (b0 : Outside false r (-1) true 1 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n) < 0 ∨ r.d < r.T + r.T
      + -1 + (2 - r.T) - r.X := by
  normalize_fact b0 5

private theorem fact434 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.X + r.n < r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact435 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact436 {r : Register} (b0 : Frame false r (-1) true 1) :
    0 < r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1 + (1 - r.T)) +
      (r.d + -r.n) < 0 ∨ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact437 {r : Register} (b0 : Outside false r (-1) true 1 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) + (r.d + -r.n) < 0 ∨ 2 * r.d < -2 + 2 * r.T +
      (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) - r.Y := by
  normalize_fact b0 5

private theorem fact438 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.X + r.n < 2 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact439 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact440 {r : Register} (b0 : Frame false r (-1) true 1) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact441 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact442 {r : Register} (b0 : Frame false r (-1) true 1) :
    0 < r.X - (r.T + r.T + -1 + (2 - r.T)) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1 + (2 - r.T)) +
      (r.d + -r.n) < 0 ∨ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.d ≤ 0
      ∨ r.M ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 0

private theorem fact443 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact444 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact445 {r : Register} (b0 : Outside false r (-1) true 1 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact446 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact447 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.Y - r.M < 4 + 2 * r.T ∨ r.X + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact448 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.Y - r.M < 2 * r.T ∨ r.X + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact449 {r : Register} (b0 : Outside false r (-1) true 1 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T)) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact450 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact451 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact452 {r : Register} (b0 : Frame false r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact453 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact454 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact455 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact456 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact457 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact458 {r : Register} (b0 : Outside false r (-1) true 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1))) := by
  normalize_fact b0 0

private theorem fact459 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact460 {r : Register} (b0 : Outside false r (-1) true 2 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact461 {r : Register} (b0 : Outside false r (-1) true 2 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (2 - r.T)) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact462 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact463 {r : Register} (b0 : Frame false r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact464 {r : Register} (b0 : Frame false r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact465 {r : Register} (b0 : Frame false r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact466 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact467 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 *
      (r.X - (r.T + r.T + -1 + (1 - r.T)) + r.d) := by
  normalize_fact b0 6

private theorem fact468 {r : Register} (b0 : Outside false r (-1) true 2 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact469 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.X + (r.d + -r.n) < r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact470 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact471 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact472 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact473 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact474 {r : Register} (b0 : Outside false r (-1) true 2 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1))) < 1 ∨ r.M - r.T - r.T < 2 *
      (1 - (r.X - (r.T + r.T + -1 + (1 - r.T)))) := by
  normalize_fact b0 6

private theorem fact475 {r : Register} (b0 : Outside false r (-1) true 2 4 0) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (r.d - r.n) < 0 ∨ r.d < r.T + r.T
      + -1 + (2 - r.T) - r.X := by
  normalize_fact b0 5

private theorem fact476 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact477 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact478 {r : Register} (b0 : Frame false r (-1) true 2) :
    0 < r.X - (r.T + r.T + -1 + (1 - r.T)) + r.n ∨ r.X - (r.T + r.T + -1 + (1 - r.T)) + r.n < 0 ∨
      r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (-r.d - r.n) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact479 {r : Register} (b0 : Frame false r (-1) true 2) :
    0 < r.X - (r.T + r.T + -1 + (2 - r.T)) + r.n ∨ r.X - (r.T + r.T + -1 + (2 - r.T)) + r.n < 0 ∨
      r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1)) + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 (-1)

private theorem fact480 {r : Register} (b0 : Outside false r (-1) true 2 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact481 {r : Register} (b0 : Outside false r (-1) true 2 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) + r.n < 0 ∨ 0 < r.n + r.d +
      (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) - r.Y) := by
  normalize_fact b0 5

private theorem fact482 {r : Register} (b0 : Outside false r (-1) true 2 4 2) :
    r.X - (r.T + r.T + -1 + (2 - r.T)) + r.n < 1 ∨ 2 * r.T < r.n + r.d +
      (-2 + 2 * r.T + (r.M - 2 * r.T + (r.M - 2 * r.T) + 1) - r.Y) := by
  normalize_fact b0 6

private theorem fact483 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact484 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.Y - r.M < 4 + 2 * r.T ∨ r.X + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact485 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.Y - r.M < 2 * r.T ∨ r.X + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact486 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    r.Y ≤ r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact487 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + r.n < 0 ∨ 0 < r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) +
      (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact488 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T)) + r.n < 1 ∨ r.M - 2 * r.T < r.Y -
      (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact489 {r : Register} (b0 : Outside false r (-1) true 2 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n)) + r.T + r.T := by
  normalize_fact b0 0

end

private theorem directEvenLowFace0 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 s; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace1 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact7 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact8 g
  have f5 := fact9 z; have f6 := fact10 p; have f7 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace2 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact11 z; have f6 := fact5 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace3 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact12 z; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace4 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 1)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact7 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact13 g; have f5 := fact14 z; have f6 := fact5 s; have f7 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace5 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact15 g; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace6 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact15 g; have f6 := fact11 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace7 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact17 g
  have f8 := fact18 s; have f9 := fact19 s; have f10 := fact5 s; have f11 := fact20 s
  have f12 := fact21 s; have f13 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenLowFace8 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 0)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact7 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact8 g
  have f5 := fact9 z; have f6 := fact23 p; have f7 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace9 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 0)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact17 g
  have f8 := fact12 z; have f9 := fact18 s; have f10 := fact19 s; have f11 := fact20 s
  have f12 := fact21 s; have f13 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenLowFace10 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 1)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact24 h; have f3 := fact3 h
  have f4 := fact25 h; have f5 := fact26 h; have f6 := fact13 g; have f7 := fact27 g
  have f8 := fact28 z; have f9 := fact19 s; have f10 := fact21 s; have f11 := fact29 s
  have f12 := fact23 p; have f13 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenLowFace11 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact9 z; have f6 := fact19 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace12 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 1)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact25 h; have f7 := fact4 h
  have f8 := fact31 h; have f9 := fact32 h; have f10 := fact13 g; have f11 := fact27 g
  have f12 := fact33 z; have f13 := fact19 s; have f14 := fact34 s; have f15 := fact35 s
  have f16 := fact5 s; have f17 := fact21 s; have f18 := fact29 s; have f19 := fact36 p
  have f20 := fact23 p; have f21 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenLowFace13 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (g : Outside false r 1 false 0 3 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact37 g; have f6 := fact5 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace14 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 2)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact37 g; have f6 := fact12 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace15 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact25 h; have f7 := fact4 h
  have f8 := fact32 h; have f9 := fact38 h; have f10 := fact39 g; have f11 := fact40 g
  have f12 := fact14 z; have f13 := fact41 s; have f14 := fact19 s; have f15 := fact5 s
  have f16 := fact21 s; have f17 := fact36 p; have f18 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenLowFace16 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact32 h; have f6 := fact39 g; have f7 := fact33 z
  have f8 := fact19 s; have f9 := fact36 p; have f10 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame false r 1 false 0) :
    AltParentSharedFrame.Cover (fun i => (shape false r 1 i).contains r false 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenLowFace0 h s p
    · exact directEvenLowFace1 h p g z
    · exact directEvenLowFace2 h s z
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace4 h s p g z
    · exact directEvenLowFace0 h s p
    · exact directEvenLowFace2 h s z
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace0 h s p
    · exact directEvenLowFace0 h s p
    · exact directEvenLowFace2 h s z
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace5 h p g
    · exact directEvenLowFace5 h p g
    · exact directEvenLowFace6 h g z
    · exact directEvenLowFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenLowFace7 h s p g
    · exact directEvenLowFace8 h p g z
    · exact directEvenLowFace2 h s z
    · exact directEvenLowFace9 h s p g z
    · exact directEvenLowFace10 h s p g z
    · exact directEvenLowFace11 h s z
    · exact directEvenLowFace2 h s z
    · exact directEvenLowFace12 h s p g z
    · exact directEvenLowFace13 h s g
    · exact directEvenLowFace13 h s g
    · exact directEvenLowFace2 h s z
    · exact directEvenLowFace14 h g z
    · exact directEvenLowFace15 h s p g z
    · exact directEvenLowFace11 h s z
    · exact directEvenLowFace6 h g z
    · exact directEvenLowFace16 h s p g z

private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact45 h
  have f4 := fact46 h; have f5 := fact47 h; have f6 := fact48 s; have f7 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (z : Outside false r 1 false 1 4 3) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact45 h
  have f4 := fact46 h; have f5 := fact47 h; have f6 := fact50 z; have f7 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace2 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 3) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact45 h
  have f4 := fact46 h; have f5 := fact47 h; have f6 := fact51 g; have f7 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact45 h
  have f4 := fact46 h; have f5 := fact47 h; have f6 := fact51 g; have f7 := fact52 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace4 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 0) : False := by
  have f0 := fact42 h; have f1 := fact53 h; have f2 := fact43 h; have f3 := fact44 h
  have f4 := fact45 h; have f5 := fact54 h; have f6 := fact46 h; have f7 := fact47 h
  have f8 := fact55 h; have f9 := fact56 g; have f10 := fact57 s; have f11 := fact58 s
  have f12 := fact48 s; have f13 := fact59 s; have f14 := fact60 p; have f15 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 0)
    (z : Outside false r 1 false 1 4 1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := h.regular.scaleParity
  have bd8 := g 0
  have bd9 := z 0
  have bd10 := p 2 0
  have bd11 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact45 h
  have f4 := fact54 h; have f5 := fact46 h; have f6 := fact47 h; have f7 := fact52 z
  have f8 := fact48 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 0) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact45 h
  have f4 := fact54 h; have f5 := fact46 h; have f6 := fact47 h; have f7 := fact55 h
  have f8 := fact56 g; have f9 := fact57 s; have f10 := fact58 s; have f11 := fact48 s
  have f12 := fact59 s; have f13 := fact60 p; have f14 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenMiddleFace8 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact53 h; have f1 := fact62 h; have f2 := fact43 h; have f3 := fact44 h
  have f4 := fact45 h; have f5 := fact46 h; have f6 := fact47 h; have f7 := fact55 h
  have f8 := fact63 g; have f9 := fact64 g; have f10 := fact65 z; have f11 := fact66 s
  have f12 := fact59 s; have f13 := fact67 s; have f14 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenMiddleFace9 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (z : Outside false r 1 false 1 4 1) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact46 h
  have f4 := fact47 h; have f5 := fact55 h; have f6 := fact68 z; have f7 := fact58 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace10 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 3) : False := by
  have f0 := fact42 h; have f1 := fact53 h; have f2 := fact62 h; have f3 := fact43 h
  have f4 := fact44 h; have f5 := fact45 h; have f6 := fact46 h; have f7 := fact47 h
  have f8 := fact55 h; have f9 := fact69 h; have f10 := fact70 h; have f11 := fact63 g
  have f12 := fact64 g; have f13 := fact71 z; have f14 := fact58 s; have f15 := fact72 s
  have f16 := fact73 s; have f17 := fact74 s; have f18 := fact75 s; have f19 := fact76 s
  have f20 := fact59 s; have f21 := fact67 s; have f22 := fact77 p; have f23 := fact78 p
  have f24 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem directEvenMiddleFace11 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (g : Outside false r 1 false 1 3 2) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact46 h
  have f4 := fact47 h; have f5 := fact55 h; have f6 := fact79 g; have f7 := fact48 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace12 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 2)
    (z : Outside false r 1 false 1 4 3) : False := by
  have f0 := fact42 h; have f1 := fact43 h; have f2 := fact44 h; have f3 := fact46 h
  have f4 := fact47 h; have f5 := fact55 h; have f6 := fact79 g; have f7 := fact50 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace13 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact42 h; have f1 := fact53 h; have f2 := fact43 h; have f3 := fact44 h
  have f4 := fact45 h; have f5 := fact54 h; have f6 := fact46 h; have f7 := fact47 h
  have f8 := fact55 h; have f9 := fact70 h; have f10 := fact80 h; have f11 := fact81 g
  have f12 := fact82 g; have f13 := fact83 z; have f14 := fact65 z; have f15 := fact57 s
  have f16 := fact58 s; have f17 := fact84 s; have f18 := fact72 s; have f19 := fact73 s
  have f20 := fact74 s; have f21 := fact48 s; have f22 := fact59 s; have f23 := fact85 s
  have f24 := fact60 p; have f25 := fact78 p; have f26 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25 f26
  all_goals omega

private theorem directEvenMiddleFace14 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 3) : False := by
  have f0 := fact42 h; have f1 := fact53 h; have f2 := fact43 h; have f3 := fact44 h
  have f4 := fact45 h; have f5 := fact54 h; have f6 := fact46 h; have f7 := fact47 h
  have f8 := fact55 h; have f9 := fact70 h; have f10 := fact81 g; have f11 := fact71 z
  have f12 := fact57 s; have f13 := fact58 s; have f14 := fact84 s; have f15 := fact72 s
  have f16 := fact73 s; have f17 := fact74 s; have f18 := fact48 s; have f19 := fact59 s
  have f20 := fact60 p; have f21 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame false r 1 false 1) :
    AltParentSharedFrame.Cover (fun i => (shape false r 1 i).contains r false 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace1 h p z
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace1 h p z
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace0 h s p
    · exact directEvenMiddleFace1 h p z
    · exact directEvenMiddleFace2 h p g
    · exact directEvenMiddleFace2 h p g
    · exact directEvenMiddleFace3 h g z
    · exact directEvenMiddleFace1 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenMiddleFace4 h s p g
    · exact directEvenMiddleFace5 h p g z
    · exact directEvenMiddleFace6 h s z
    · exact directEvenMiddleFace7 h s p g
    · exact directEvenMiddleFace8 h s p g z
    · exact directEvenMiddleFace9 h s z
    · exact directEvenMiddleFace6 h s z
    · exact directEvenMiddleFace10 h s p g z
    · exact directEvenMiddleFace11 h s g
    · exact directEvenMiddleFace11 h s g
    · exact directEvenMiddleFace6 h s z
    · exact directEvenMiddleFace12 h g z
    · exact directEvenMiddleFace13 h s p g z
    · exact directEvenMiddleFace9 h s z
    · exact directEvenMiddleFace3 h g z
    · exact directEvenMiddleFace14 h s p g z

private theorem directEvenHighFace0 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact91 s; have f6 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace1 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 0)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact93 g; have f6 := fact94 z; have f7 := fact95 p
  have f8 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenHighFace2 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact96 z; have f6 := fact91 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace3 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact97 z; have f6 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace4 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 3) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact98 g; have f6 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace5 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact98 g; have f6 := fact96 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace6 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 0) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact99 h
  have f4 := fact89 h; have f5 := fact90 h; have f6 := fact100 h; have f7 := fact101 h
  have f8 := fact102 g; have f9 := fact103 s; have f10 := fact104 s; have f11 := fact91 s
  have f12 := fact105 s; have f13 := fact106 s; have f14 := fact107 s; have f15 := fact108 p
  have f16 := fact109 p; have f17 := fact110 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenHighFace7 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 0)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact93 g; have f6 := fact94 z; have f7 := fact111 p
  have f8 := fact110 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenHighFace8 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 0) : False := by
  have f0 := fact86 h; have f1 := fact88 h; have f2 := fact99 h; have f3 := fact89 h
  have f4 := fact100 h; have f5 := fact101 h; have f6 := fact102 g; have f7 := fact104 s
  have f8 := fact107 s; have f9 := fact108 p; have f10 := fact109 p; have f11 := fact110 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenHighFace9 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 1)
    (z : Outside false r 1 false 2 4 0) : False := by
  have f0 := fact86 h; have f1 := fact112 h; have f2 := fact87 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact100 h; have f6 := fact113 g; have f7 := fact114 z
  have f8 := fact110 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenHighFace10 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact89 h; have f3 := fact90 h
  have f4 := fact100 h; have f5 := fact94 z; have f6 := fact104 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace11 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 1)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact88 h; have f3 := fact89 h
  have f4 := fact90 h; have f5 := fact100 h; have f6 := fact115 h; have f7 := fact116 g
  have f8 := fact113 g; have f9 := fact117 z; have f10 := fact104 s; have f11 := fact107 s
  have f12 := fact118 s; have f13 := fact108 p; have f14 := fact119 p; have f15 := fact110 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenHighFace12 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (g : Outside false r 1 false 2 3 2) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact89 h; have f3 := fact90 h
  have f4 := fact100 h; have f5 := fact120 g; have f6 := fact91 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace13 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 2)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact86 h; have f1 := fact87 h; have f2 := fact89 h; have f3 := fact90 h
  have f4 := fact100 h; have f5 := fact120 g; have f6 := fact97 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace14 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 0) : False := by
  have f0 := fact121 h; have f1 := fact86 h; have f2 := fact87 h; have f3 := fact88 h
  have f4 := fact99 h; have f5 := fact89 h; have f6 := fact90 h; have f7 := fact100 h
  have f8 := fact101 h; have f9 := fact115 h; have f10 := fact122 h; have f11 := fact98 g
  have f12 := fact123 g; have f13 := fact124 g; have f14 := fact114 z; have f15 := fact125 z
  have f16 := fact103 s; have f17 := fact104 s; have f18 := fact126 s; have f19 := fact127 s
  have f20 := fact128 s; have f21 := fact129 s; have f22 := fact130 s; have f23 := fact109 p
  have f24 := fact111 p; have f25 := fact110 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25
  all_goals omega

private theorem directEvenHighFace15 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact121 h; have f1 := fact86 h; have f2 := fact99 h; have f3 := fact89 h
  have f4 := fact100 h; have f5 := fact101 h; have f6 := fact115 h; have f7 := fact123 g
  have f8 := fact117 z; have f9 := fact104 s; have f10 := fact109 p; have f11 := fact119 p
  have f12 := fact110 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame false r 1 false 2) :
    AltParentSharedFrame.Cover (fun i => (shape false r 1 i).contains r false 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenHighFace0 h s p
    · exact directEvenHighFace1 h p g z
    · exact directEvenHighFace2 h s z
    · exact directEvenHighFace3 h p z
    · exact directEvenHighFace0 h s p
    · exact directEvenHighFace0 h s p
    · exact directEvenHighFace2 h s z
    · exact directEvenHighFace3 h p z
    · exact directEvenHighFace0 h s p
    · exact directEvenHighFace0 h s p
    · exact directEvenHighFace2 h s z
    · exact directEvenHighFace3 h p z
    · exact directEvenHighFace4 h p g
    · exact directEvenHighFace4 h p g
    · exact directEvenHighFace5 h g z
    · exact directEvenHighFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenHighFace6 h s p g
    · exact directEvenHighFace7 h p g z
    · exact directEvenHighFace2 h s z
    · exact directEvenHighFace8 h s p g
    · exact directEvenHighFace9 h p g z
    · exact directEvenHighFace10 h s z
    · exact directEvenHighFace2 h s z
    · exact directEvenHighFace11 h s p g z
    · exact directEvenHighFace12 h s g
    · exact directEvenHighFace12 h s g
    · exact directEvenHighFace2 h s z
    · exact directEvenHighFace13 h g z
    · exact directEvenHighFace14 h s p g z
    · exact directEvenHighFace10 h s z
    · exact directEvenHighFace5 h g z
    · exact directEvenHighFace15 h s p g z

private theorem directOddLowFace0 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1) : False := by
  have f0 := fact131 h; have f1 := fact132 h; have f2 := fact133 h; have f3 := fact134 h
  have f4 := fact135 h; have f5 := fact136 s; have f6 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace1 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 0)
    (z : Outside false r 1 true 0 4 1) : False := by
  have f0 := fact131 h; have f1 := fact132 h; have f2 := fact133 h; have f3 := fact134 h
  have f4 := fact135 h; have f5 := fact138 g; have f6 := fact139 z; have f7 := fact140 p
  have f8 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace2 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (z : Outside false r 1 true 0 4 2) : False := by
  have f0 := fact131 h; have f1 := fact132 h; have f2 := fact133 h; have f3 := fact134 h
  have f4 := fact135 h; have f5 := fact141 z; have f6 := fact136 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace3 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact131 h; have f1 := fact132 h; have f2 := fact133 h; have f3 := fact134 h
  have f4 := fact135 h; have f5 := fact142 z; have f6 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace4 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 3) : False := by
  have f0 := fact131 h; have f1 := fact132 h; have f2 := fact133 h; have f3 := fact134 h
  have f4 := fact135 h; have f5 := fact143 g; have f6 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace5 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 2) : False := by
  have f0 := fact131 h; have f1 := fact132 h; have f2 := fact133 h; have f3 := fact134 h
  have f4 := fact135 h; have f5 := fact143 g; have f6 := fact141 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace6 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0) : False := by
  have f0 := fact132 h; have f1 := fact133 h; have f2 := fact144 h; have f3 := fact145 h
  have f4 := fact135 h; have f5 := fact146 g; have f6 := fact147 s; have f7 := fact136 s
  have f8 := fact148 s; have f9 := fact149 s; have f10 := fact150 s; have f11 := fact151 s
  have f12 := fact152 s; have f13 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddLowFace7 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0)
    (z : Outside false r 1 true 0 4 1) : False := by
  have bd0 := h.regular.evenSize
  have bd1 := h.regular.evenY
  have bd2 := h.regular.oddParity
  have bd3 := h.regular.oddSize
  have bd4 := h.regular.oddY
  have bd5 := g 0
  have bd6 := z 0
  have bd7 := s 2 0
  have bd8 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddLowFace8 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact132 h; have f1 := fact154 h; have f2 := fact133 h; have f3 := fact144 h
  have f4 := fact155 h; have f5 := fact145 h; have f6 := fact135 h; have f7 := fact146 g
  have f8 := fact142 z; have f9 := fact147 s; have f10 := fact136 s; have f11 := fact150 s
  have f12 := fact151 s; have f13 := fact152 s; have f14 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddLowFace9 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 1)
    (z : Outside false r 1 true 0 4 0) : False := by
  have f0 := fact154 h; have f1 := fact144 h; have f2 := fact155 h; have f3 := fact135 h
  have f4 := fact156 g; have f5 := fact157 g; have f6 := fact158 z; have f7 := fact152 s
  have f8 := fact159 p; have f9 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directOddLowFace10 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (z : Outside false r 1 true 0 4 1) : False := by
  have f0 := fact131 h; have f1 := fact133 h; have f2 := fact134 h; have f3 := fact160 h
  have f4 := fact135 h; have f5 := fact139 z; have f6 := fact161 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace11 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 1)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact131 h; have f1 := fact132 h; have f2 := fact133 h; have f3 := fact144 h
  have f4 := fact134 h; have f5 := fact160 h; have f6 := fact135 h; have f7 := fact162 h
  have f8 := fact163 h; have f9 := fact156 g; have f10 := fact157 g; have f11 := fact164 z
  have f12 := fact165 z; have f13 := fact166 s; have f14 := fact167 s; have f15 := fact150 s
  have f16 := fact151 s; have f17 := fact152 s; have f18 := fact159 p; have f19 := fact168 p
  have f20 := fact169 p; have f21 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddLowFace12 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (g : Outside false r 1 true 0 3 2) : False := by
  have f0 := fact131 h; have f1 := fact133 h; have f2 := fact134 h; have f3 := fact160 h
  have f4 := fact135 h; have f5 := fact170 g; have f6 := fact136 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace13 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 2)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact131 h; have f1 := fact133 h; have f2 := fact134 h; have f3 := fact160 h
  have f4 := fact135 h; have f5 := fact170 g; have f6 := fact142 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace14 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 0) : False := by
  have f0 := fact131 h; have f1 := fact133 h; have f2 := fact134 h; have f3 := fact160 h
  have f4 := fact135 h; have f5 := fact162 h; have f6 := fact171 g; have f7 := fact172 g
  have f8 := fact158 z; have f9 := fact166 s; have f10 := fact161 s; have f11 := fact152 s
  have f12 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLowFace15 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact131 h; have f1 := fact133 h; have f2 := fact134 h; have f3 := fact160 h
  have f4 := fact135 h; have f5 := fact162 h; have f6 := fact171 g; have f7 := fact172 g
  have f8 := fact164 z; have f9 := fact161 s; have f10 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame false r 1 true 0) :
    AltParentSharedFrame.Cover (fun i => (shape false r 1 i).contains r true 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddLowFace0 h s p
    · exact directOddLowFace1 h p g z
    · exact directOddLowFace2 h s z
    · exact directOddLowFace3 h p z
    · exact directOddLowFace0 h s p
    · exact directOddLowFace0 h s p
    · exact directOddLowFace2 h s z
    · exact directOddLowFace3 h p z
    · exact directOddLowFace0 h s p
    · exact directOddLowFace0 h s p
    · exact directOddLowFace2 h s z
    · exact directOddLowFace3 h p z
    · exact directOddLowFace4 h p g
    · exact directOddLowFace4 h p g
    · exact directOddLowFace5 h g z
    · exact directOddLowFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddLowFace6 h s p g
    · exact directOddLowFace7 h s p g z
    · exact directOddLowFace2 h s z
    · exact directOddLowFace8 h s p g z
    · exact directOddLowFace9 h s p g z
    · exact directOddLowFace10 h s z
    · exact directOddLowFace2 h s z
    · exact directOddLowFace11 h s p g z
    · exact directOddLowFace12 h s g
    · exact directOddLowFace12 h s g
    · exact directOddLowFace2 h s z
    · exact directOddLowFace13 h g z
    · exact directOddLowFace14 h s p g z
    · exact directOddLowFace10 h s z
    · exact directOddLowFace5 h g z
    · exact directOddLowFace15 h s p g z

private theorem directOddMiddleFace0 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact179 s; have f7 := fact180 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace1 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (z : Outside false r 1 true 1 4 3) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact181 z; have f7 := fact180 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace2 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 3) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact182 g; have f7 := fact180 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace3 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact182 g; have f7 := fact183 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace4 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 0) : False := by
  have f0 := fact173 h; have f1 := fact184 h; have f2 := fact174 h; have f3 := fact175 h
  have f4 := fact176 h; have f5 := fact185 h; have f6 := fact177 h; have f7 := fact178 h
  have f8 := fact186 g; have f9 := fact187 s; have f10 := fact188 s; have f11 := fact179 s
  have f12 := fact189 s; have f13 := fact190 s; have f14 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddMiddleFace5 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 0)
    (z : Outside false r 1 true 1 4 1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := g 0
  have bd8 := z 0
  have bd9 := p 2 0
  have bd10 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddleFace6 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (z : Outside false r 1 true 1 4 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact185 h; have f5 := fact177 h; have f6 := fact178 h; have f7 := fact183 z
  have f8 := fact179 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddMiddleFace7 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact185 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact192 g; have f7 := fact193 z
  have f8 := fact190 s; have f9 := fact194 p; have f10 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddMiddleFace8 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (z : Outside false r 1 true 1 4 1) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact177 h
  have f4 := fact178 h; have f5 := fact195 h; have f6 := fact196 z; have f7 := fact188 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace9 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 3) : False := by
  have f0 := fact173 h; have f1 := fact184 h; have f2 := fact174 h; have f3 := fact175 h
  have f4 := fact176 h; have f5 := fact185 h; have f6 := fact177 h; have f7 := fact178 h
  have f8 := fact195 h; have f9 := fact197 h; have f10 := fact198 h; have f11 := fact199 g
  have f12 := fact192 g; have f13 := fact200 z; have f14 := fact201 z; have f15 := fact202 s
  have f16 := fact203 s; have f17 := fact204 s; have f18 := fact205 s; have f19 := fact189 s
  have f20 := fact190 s; have f21 := fact194 p; have f22 := fact206 p; have f23 := fact207 p
  have f24 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem directOddMiddleFace10 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (g : Outside false r 1 true 1 3 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact177 h
  have f4 := fact178 h; have f5 := fact195 h; have f6 := fact208 g; have f7 := fact179 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace11 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 2)
    (z : Outside false r 1 true 1 4 3) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact177 h
  have f4 := fact178 h; have f5 := fact195 h; have f6 := fact208 g; have f7 := fact181 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace12 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact184 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact185 h; have f5 := fact177 h; have f6 := fact178 h; have f7 := fact195 h
  have f8 := fact197 h; have f9 := fact209 g; have f10 := fact210 g; have f11 := fact193 z
  have f12 := fact187 s; have f13 := fact188 s; have f14 := fact203 s; have f15 := fact179 s
  have f16 := fact205 s; have f17 := fact189 s; have f18 := fact190 s; have f19 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddMiddleFace13 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 3) : False := by
  have f0 := fact184 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact185 h; have f5 := fact177 h; have f6 := fact178 h; have f7 := fact195 h
  have f8 := fact197 h; have f9 := fact209 g; have f10 := fact210 g; have f11 := fact200 z
  have f12 := fact187 s; have f13 := fact203 s; have f14 := fact179 s; have f15 := fact205 s
  have f16 := fact189 s; have f17 := fact190 s; have f18 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame false r 1 true 1) :
    AltParentSharedFrame.Cover (fun i => (shape false r 1 i).contains r true 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace1 h p z
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace1 h p z
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace0 h s p
    · exact directOddMiddleFace1 h p z
    · exact directOddMiddleFace2 h p g
    · exact directOddMiddleFace2 h p g
    · exact directOddMiddleFace3 h g z
    · exact directOddMiddleFace1 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddMiddleFace4 h s p g
    · exact directOddMiddleFace5 h p g z
    · exact directOddMiddleFace6 h s z
    · exact directOddMiddleFace4 h s p g
    · exact directOddMiddleFace7 h s p g z
    · exact directOddMiddleFace8 h s z
    · exact directOddMiddleFace6 h s z
    · exact directOddMiddleFace9 h s p g z
    · exact directOddMiddleFace10 h s g
    · exact directOddMiddleFace10 h s g
    · exact directOddMiddleFace6 h s z
    · exact directOddMiddleFace11 h g z
    · exact directOddMiddleFace12 h s p g z
    · exact directOddMiddleFace8 h s z
    · exact directOddMiddleFace3 h g z
    · exact directOddMiddleFace13 h s p g z

private theorem directOddHighFace0 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact215 h; have f5 := fact216 s; have f6 := fact217 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace1 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 0)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact215 h; have f5 := fact218 g; have f6 := fact219 z; have f7 := fact220 p
  have f8 := fact217 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddHighFace2 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (z : Outside false r 1 true 2 4 2) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact215 h; have f5 := fact221 z; have f6 := fact216 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace3 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact215 h; have f5 := fact222 z; have f6 := fact217 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace4 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 3) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact215 h; have f5 := fact223 g; have f6 := fact217 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace5 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 2) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact215 h; have f5 := fact223 g; have f6 := fact221 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace6 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 0) : False := by
  have f0 := fact224 h; have f1 := fact211 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact225 g; have f5 := fact226 s; have f6 := fact216 s; have f7 := fact227 s
  have f8 := fact228 s; have f9 := fact229 s; have f10 := fact230 s; have f11 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddHighFace7 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 0)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact211 h; have f1 := fact213 h; have f2 := fact214 h; have f3 := fact232 h
  have f4 := fact218 g; have f5 := fact219 z; have f6 := fact216 s; have f7 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddHighFace8 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 0)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact211 h; have f1 := fact213 h; have f2 := fact233 h; have f3 := fact214 h
  have f4 := fact234 h; have f5 := fact225 g; have f6 := fact222 z; have f7 := fact226 s
  have f8 := fact216 s; have f9 := fact227 s; have f10 := fact228 s; have f11 := fact229 s
  have f12 := fact230 s; have f13 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddHighFace9 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 0) : False := by
  have f0 := fact224 h; have f1 := fact211 h; have f2 := fact214 h; have f3 := fact235 g
  have f4 := fact236 z; have f5 := fact231 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace10 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact214 h; have f3 := fact215 h
  have f4 := fact232 h; have f5 := fact219 z; have f6 := fact237 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace11 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact214 h; have f3 := fact215 h
  have f4 := fact232 h; have f5 := fact238 h; have f6 := fact239 g; have f7 := fact240 z
  have f8 := fact237 s; have f9 := fact216 s; have f10 := fact241 p; have f11 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddHighFace12 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (g : Outside false r 1 true 2 3 2) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact214 h; have f3 := fact215 h
  have f4 := fact232 h; have f5 := fact242 g; have f6 := fact216 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace13 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 2)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact214 h; have f3 := fact215 h
  have f4 := fact232 h; have f5 := fact242 g; have f6 := fact222 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace14 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 0) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact213 h; have f3 := fact214 h
  have f4 := fact215 h; have f5 := fact232 h; have f6 := fact238 h; have f7 := fact243 h
  have f8 := fact244 g; have f9 := fact245 g; have f10 := fact236 z; have f11 := fact237 s
  have f12 := fact216 s; have f13 := fact241 p; have f14 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddHighFace15 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact211 h; have f1 := fact212 h; have f2 := fact214 h; have f3 := fact215 h
  have f4 := fact232 h; have f5 := fact238 h; have f6 := fact244 g; have f7 := fact240 z
  have f8 := fact237 s; have f9 := fact241 p; have f10 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame false r 1 true 2) :
    AltParentSharedFrame.Cover (fun i => (shape false r 1 i).contains r true 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddHighFace0 h s p
    · exact directOddHighFace1 h p g z
    · exact directOddHighFace2 h s z
    · exact directOddHighFace3 h p z
    · exact directOddHighFace0 h s p
    · exact directOddHighFace0 h s p
    · exact directOddHighFace2 h s z
    · exact directOddHighFace3 h p z
    · exact directOddHighFace0 h s p
    · exact directOddHighFace0 h s p
    · exact directOddHighFace2 h s z
    · exact directOddHighFace3 h p z
    · exact directOddHighFace4 h p g
    · exact directOddHighFace4 h p g
    · exact directOddHighFace5 h g z
    · exact directOddHighFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddHighFace6 h s p g
    · exact directOddHighFace7 h s p g z
    · exact directOddHighFace2 h s z
    · exact directOddHighFace8 h s p g z
    · exact directOddHighFace9 h p g z
    · exact directOddHighFace10 h s z
    · exact directOddHighFace2 h s z
    · exact directOddHighFace11 h s p g z
    · exact directOddHighFace12 h s g
    · exact directOddHighFace12 h s g
    · exact directOddHighFace2 h s z
    · exact directOddHighFace13 h g z
    · exact directOddHighFace14 h s p g z
    · exact directOddHighFace10 h s z
    · exact directOddHighFace5 h g z
    · exact directOddHighFace15 h s p g z

private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact248 h; have f3 := fact249 h
  have f4 := fact250 h; have f5 := fact251 s; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact253 h; have f1 := fact247 h; have f2 := fact254 h; have f3 := fact255 g
  have f4 := fact256 z; have f5 := fact252 p; have f6 := fact257 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace2 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact248 h; have f3 := fact249 h
  have f4 := fact250 h; have f5 := fact258 z; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (z : Outside false r (-1) false 0 4 3) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact248 h; have f3 := fact249 h
  have f4 := fact250 h; have f5 := fact259 z; have f6 := fact251 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace4 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact253 h; have f1 := fact247 h; have f2 := fact260 h; have f3 := fact249 h
  have f4 := fact250 h; have f5 := fact261 g; have f6 := fact262 z; have f7 := fact251 s
  have f8 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 2) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact248 h; have f3 := fact249 h
  have f4 := fact250 h; have f5 := fact263 g; have f6 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 3) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact248 h; have f3 := fact249 h
  have f4 := fact250 h; have f5 := fact263 g; have f6 := fact259 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact248 h; have f3 := fact264 h
  have f4 := fact249 h; have f5 := fact265 h; have f6 := fact250 h; have f7 := fact266 g
  have f8 := fact262 z; have f9 := fact267 s; have f10 := fact251 s; have f11 := fact268 s
  have f12 := fact269 p; have f13 := fact270 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenLowFace8 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact253 h; have f1 := fact247 h; have f2 := fact254 h; have f3 := fact255 g
  have f4 := fact256 z; have f5 := fact270 p; have f6 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace9 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact248 h; have f3 := fact264 h
  have f4 := fact249 h; have f5 := fact265 h; have f6 := fact250 h; have f7 := fact266 g
  have f8 := fact258 z; have f9 := fact267 s; have f10 := fact268 s; have f11 := fact269 p
  have f12 := fact270 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenLowFace10 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact246 h; have f1 := fact248 h; have f2 := fact249 h; have f3 := fact265 h
  have f4 := fact250 h; have f5 := fact272 g; have f6 := fact273 z; have f7 := fact274 s
  have f8 := fact268 s; have f9 := fact270 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseEvenLowFace11 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact246 h; have f1 := fact248 h; have f2 := fact249 h; have f3 := fact265 h
  have f4 := fact250 h; have f5 := fact256 z; have f6 := fact275 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace12 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact276 h; have f1 := fact253 h; have f2 := fact277 h; have f3 := fact246 h
  have f4 := fact247 h; have f5 := fact248 h; have f6 := fact260 h; have f7 := fact249 h
  have f8 := fact265 h; have f9 := fact250 h; have f10 := fact278 h; have f11 := fact279 h
  have f12 := fact280 h; have f13 := fact281 h; have f14 := fact261 g; have f15 := fact272 g
  have f16 := fact282 z; have f17 := fact283 z; have f18 := fact274 s; have f19 := fact275 s
  have f20 := fact284 s; have f21 := fact285 s; have f22 := fact251 s; have f23 := fact286 s
  have f24 := fact287 s; have f25 := fact268 s; have f26 := fact288 p; have f27 := fact270 p
  have f28 := fact271 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25 f26 f27 f28
  all_goals omega

private theorem reverseEvenLowFace13 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact253 h; have f1 := fact246 h; have f2 := fact247 h; have f3 := fact248 h
  have f4 := fact249 h; have f5 := fact250 h; have f6 := fact280 h; have f7 := fact263 g
  have f8 := fact289 g; have f9 := fact290 g; have f10 := fact262 z; have f11 := fact273 z
  have f12 := fact274 s; have f13 := fact267 s; have f14 := fact275 s; have f15 := fact284 s
  have f16 := fact291 s; have f17 := fact292 s; have f18 := fact293 s; have f19 := fact285 s
  have f20 := fact294 s; have f21 := fact268 s; have f22 := fact269 p; have f23 := fact270 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseEvenLowFace14 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact246 h; have f1 := fact248 h; have f2 := fact249 h; have f3 := fact265 h
  have f4 := fact250 h; have f5 := fact280 h; have f6 := fact289 g; have f7 := fact290 g
  have f8 := fact282 z; have f9 := fact275 s; have f10 := fact270 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenLowFace15 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (g : Outside false r (-1) false 0 3 3) : False := by
  have f0 := fact246 h; have f1 := fact248 h; have f2 := fact249 h; have f3 := fact265 h
  have f4 := fact250 h; have f5 := fact295 g; have f6 := fact251 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace16 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 3)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact246 h; have f1 := fact248 h; have f2 := fact249 h; have f3 := fact265 h
  have f4 := fact250 h; have f5 := fact295 g; have f6 := fact258 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame false r (-1) false 0) :
    AltParentSharedFrame.Cover (fun i => (shape false r (-1) i).contains r false 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenLowFace0 h s p
    · exact reverseEvenLowFace1 h p g z
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace3 h s z
    · exact reverseEvenLowFace4 h s p g z
    · exact reverseEvenLowFace0 h s p
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace3 h s z
    · exact reverseEvenLowFace5 h p g
    · exact reverseEvenLowFace5 h p g
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace6 h g z
    · exact reverseEvenLowFace0 h s p
    · exact reverseEvenLowFace0 h s p
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenLowFace7 h s p g z
    · exact reverseEvenLowFace8 h p g z
    · exact reverseEvenLowFace9 h s p g z
    · exact reverseEvenLowFace3 h s z
    · exact reverseEvenLowFace10 h s p g z
    · exact reverseEvenLowFace11 h s z
    · exact reverseEvenLowFace12 h s p g z
    · exact reverseEvenLowFace3 h s z
    · exact reverseEvenLowFace13 h s p g z
    · exact reverseEvenLowFace11 h s z
    · exact reverseEvenLowFace14 h s p g z
    · exact reverseEvenLowFace6 h g z
    · exact reverseEvenLowFace15 h s g
    · exact reverseEvenLowFace15 h s g
    · exact reverseEvenLowFace16 h g z
    · exact reverseEvenLowFace3 h s z

private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact299 h
  have f4 := fact300 h; have f5 := fact301 h; have f6 := fact302 s; have f7 := fact303 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact299 h
  have f4 := fact300 h; have f5 := fact301 h; have f6 := fact304 z; have f7 := fact303 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace2 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 2) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact299 h
  have f4 := fact300 h; have f5 := fact301 h; have f6 := fact305 g; have f7 := fact303 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 3) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact299 h
  have f4 := fact300 h; have f5 := fact301 h; have f6 := fact305 g; have f7 := fact306 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenDiff
  have bd2 := h.regular.evenSector.1
  have bd3 := h.regular.evenSector.2
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := g 5
  have bd8 := s 0 4
  have bd9 := s 3 0
  have bd10 := s 3 5
  have bd11 := p 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := g 0
  have bd8 := z 0
  have bd9 := p 2 0
  have bd10 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenDiff
  have bd2 := h.regular.evenSector.1
  have bd3 := h.regular.evenSector.2
  have bd4 := h.regular.evenSize
  have bd5 := h.regular.oddParity
  have bd6 := h.regular.oddSector.1
  have bd7 := h.regular.oddSector.2
  have bd8 := g 5
  have bd9 := s 0 4
  have bd10 := s 1 0
  have bd11 := s 3 0
  have bd12 := s 3 3
  have bd13 := s 3 4
  have bd14 := s 3 5
  have bd15 := p 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12 bd13 bd14 bd15
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12 bd13 bd14 bd15
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseEvenMiddleFace7 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (z : Outside false r (-1) false 1 4 3) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact299 h
  have f4 := fact307 h; have f5 := fact300 h; have f6 := fact301 h; have f7 := fact306 z
  have f8 := fact302 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenMiddleFace8 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 1)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact297 h; have f1 := fact298 h; have f2 := fact307 h; have f3 := fact300 h
  have f4 := fact301 h; have f5 := fact308 h; have f6 := fact309 g; have f7 := fact310 g
  have f8 := fact311 z; have f9 := fact312 z; have f10 := fact313 s; have f11 := fact314 s
  have f12 := fact315 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenMiddleFace9 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact300 h
  have f4 := fact301 h; have f5 := fact308 h; have f6 := fact316 z; have f7 := fact317 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace10 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 1)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have f0 := fact296 h; have f1 := fact318 h; have f2 := fact319 h; have f3 := fact297 h
  have f4 := fact298 h; have f5 := fact299 h; have f6 := fact300 h; have f7 := fact301 h
  have f8 := fact308 h; have f9 := fact320 h; have f10 := fact321 h; have f11 := fact309 g
  have f12 := fact310 g; have f13 := fact322 z; have f14 := fact323 z; have f15 := fact324 s
  have f16 := fact317 s; have f17 := fact313 s; have f18 := fact325 s; have f19 := fact326 s
  have f20 := fact314 s; have f21 := fact327 p; have f22 := fact315 p; have f23 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseEvenMiddleFace11 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact296 h; have f1 := fact319 h; have f2 := fact297 h; have f3 := fact298 h
  have f4 := fact307 h; have f5 := fact300 h; have f6 := fact301 h; have f7 := fact308 h
  have f8 := fact320 h; have f9 := fact329 g; have f10 := fact330 g; have f11 := fact311 z
  have f12 := fact317 s; have f13 := fact315 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenMiddleFace12 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have f0 := fact319 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact300 h
  have f4 := fact301 h; have f5 := fact308 h; have f6 := fact320 h; have f7 := fact329 g
  have f8 := fact330 g; have f9 := fact322 z; have f10 := fact317 s; have f11 := fact315 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenMiddleFace13 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (g : Outside false r (-1) false 1 3 3) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact300 h
  have f4 := fact301 h; have f5 := fact308 h; have f6 := fact331 g; have f7 := fact302 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace14 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 3)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact300 h
  have f4 := fact301 h; have f5 := fact308 h; have f6 := fact331 g; have f7 := fact304 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame false r (-1) false 1) :
    AltParentSharedFrame.Cover (fun i => (shape false r (-1) i).contains r false 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace1 h p z
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace1 h p z
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace2 h p g
    · exact reverseEvenMiddleFace2 h p g
    · exact reverseEvenMiddleFace1 h p z
    · exact reverseEvenMiddleFace3 h g z
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace0 h s p
    · exact reverseEvenMiddleFace1 h p z
    · exact reverseEvenMiddleFace0 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenMiddleFace4 h s p g
    · exact reverseEvenMiddleFace5 h p g z
    · exact reverseEvenMiddleFace6 h s p g
    · exact reverseEvenMiddleFace7 h s z
    · exact reverseEvenMiddleFace8 h s p g z
    · exact reverseEvenMiddleFace9 h s z
    · exact reverseEvenMiddleFace10 h s p g z
    · exact reverseEvenMiddleFace7 h s z
    · exact reverseEvenMiddleFace11 h s p g z
    · exact reverseEvenMiddleFace9 h s z
    · exact reverseEvenMiddleFace12 h s p g z
    · exact reverseEvenMiddleFace3 h g z
    · exact reverseEvenMiddleFace13 h s g
    · exact reverseEvenMiddleFace13 h s g
    · exact reverseEvenMiddleFace14 h g z
    · exact reverseEvenMiddleFace7 h s z

private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 s; have f6 := fact338 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 0)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact339 g; have f6 := fact340 z; have f7 := fact338 p
  have f8 := fact341 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace2 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact342 z; have f6 := fact338 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (z : Outside false r (-1) false 2 4 3) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact343 z; have f6 := fact337 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact344 g; have f6 := fact338 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 3) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact344 g; have f6 := fact343 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (g : Outside false r (-1) false 2 3 0) : False := by
  have f0 := fact345 h; have f1 := fact332 h; have f2 := fact333 h; have f3 := fact346 h
  have f4 := fact335 h; have f5 := fact336 h; have f6 := fact347 h; have f7 := fact348 g
  have f8 := fact349 s; have f9 := fact337 s; have f10 := fact350 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenHighFace7 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 0)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact339 g; have f6 := fact340 z; have f7 := fact351 p
  have f8 := fact352 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace8 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (g : Outside false r (-1) false 2 3 0)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact345 h; have f1 := fact332 h; have f2 := fact333 h; have f3 := fact346 h
  have f4 := fact335 h; have f5 := fact336 h; have f6 := fact347 h; have f7 := fact348 g
  have f8 := fact342 z; have f9 := fact349 s; have f10 := fact350 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenHighFace9 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 1)
    (z : Outside false r (-1) false 2 4 0) : False := by
  have f0 := fact332 h; have f1 := fact353 h; have f2 := fact333 h; have f3 := fact346 h
  have f4 := fact335 h; have f5 := fact336 h; have f6 := fact347 h; have f7 := fact354 g
  have f8 := fact355 z; have f9 := fact351 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseEvenHighFace10 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact335 h; have f3 := fact336 h
  have f4 := fact356 h; have f5 := fact340 z; have f6 := fact357 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace11 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 1)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact345 h; have f1 := fact332 h; have f2 := fact333 h; have f3 := fact334 h
  have f4 := fact346 h; have f5 := fact335 h; have f6 := fact336 h; have f7 := fact356 h
  have f8 := fact347 h; have f9 := fact358 h; have f10 := fact359 h; have f11 := fact360 h
  have f12 := fact361 g; have f13 := fact354 g; have f14 := fact362 z; have f15 := fact363 z
  have f16 := fact364 s; have f17 := fact357 s; have f18 := fact365 s; have f19 := fact366 s
  have f20 := fact350 s; have f21 := fact351 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenHighFace12 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 0) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact367 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact356 h; have f6 := fact347 h; have f7 := fact359 h
  have f8 := fact368 g; have f9 := fact369 g; have f10 := fact355 z; have f11 := fact357 s
  have f12 := fact351 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenHighFace13 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact335 h; have f3 := fact336 h
  have f4 := fact356 h; have f5 := fact359 h; have f6 := fact368 g; have f7 := fact369 g
  have f8 := fact362 z; have f9 := fact357 s; have f10 := fact351 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenHighFace14 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (g : Outside false r (-1) false 2 3 3) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact335 h; have f3 := fact336 h
  have f4 := fact356 h; have f5 := fact370 g; have f6 := fact337 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace15 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 3)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact335 h; have f3 := fact336 h
  have f4 := fact356 h; have f5 := fact370 g; have f6 := fact342 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame false r (-1) false 2) :
    AltParentSharedFrame.Cover (fun i => (shape false r (-1) i).contains r false 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenHighFace0 h s p
    · exact reverseEvenHighFace1 h p g z
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace3 h s z
    · exact reverseEvenHighFace0 h s p
    · exact reverseEvenHighFace0 h s p
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace3 h s z
    · exact reverseEvenHighFace4 h p g
    · exact reverseEvenHighFace4 h p g
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace5 h g z
    · exact reverseEvenHighFace0 h s p
    · exact reverseEvenHighFace0 h s p
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenHighFace6 h s g
    · exact reverseEvenHighFace7 h p g z
    · exact reverseEvenHighFace8 h s g z
    · exact reverseEvenHighFace3 h s z
    · exact reverseEvenHighFace9 h p g z
    · exact reverseEvenHighFace10 h s z
    · exact reverseEvenHighFace11 h s p g z
    · exact reverseEvenHighFace3 h s z
    · exact reverseEvenHighFace12 h s p g z
    · exact reverseEvenHighFace10 h s z
    · exact reverseEvenHighFace13 h s p g z
    · exact reverseEvenHighFace5 h g z
    · exact reverseEvenHighFace14 h s g
    · exact reverseEvenHighFace14 h s g
    · exact reverseEvenHighFace15 h g z
    · exact reverseEvenHighFace3 h s z

private theorem reverseOddLowFace0 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact376 s; have f6 := fact377 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace1 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 0)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact378 g; have f6 := fact379 z; have f7 := fact377 p
  have f8 := fact380 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddLowFace2 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Outside false r (-1) true 0 4 2) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact381 z; have f6 := fact377 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace3 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact382 z; have f6 := fact376 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace4 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 2) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact383 g; have f6 := fact377 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace5 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact383 g; have f6 := fact382 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace6 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact372 h; have f1 := fact373 h; have f2 := fact384 h; have f3 := fact385 h
  have f4 := fact375 h; have f5 := fact386 g; have f6 := fact387 z; have f7 := fact388 s
  have f8 := fact376 s; have f9 := fact389 s; have f10 := fact390 p; have f11 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddLowFace7 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have bd0 := h.regular.evenSize
  have bd1 := h.regular.evenY
  have bd2 := h.regular.oddParity
  have bd3 := h.regular.oddSize
  have bd4 := h.regular.oddY
  have bd5 := g 0
  have bd6 := z 0
  have bd7 := s 3 0
  have bd8 := p 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddLowFace8 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0) : False := by
  have f0 := fact372 h; have f1 := fact373 h; have f2 := fact384 h; have f3 := fact392 h
  have f4 := fact385 h; have f5 := fact375 h; have f6 := fact386 g; have f7 := fact393 s
  have f8 := fact376 s; have f9 := fact394 s; have f10 := fact389 s; have f11 := fact390 p
  have f12 := fact391 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddLowFace9 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 1)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact395 h; have f1 := fact373 h; have f2 := fact392 h; have f3 := fact374 h
  have f4 := fact385 h; have f5 := fact375 h; have f6 := fact396 g; have f7 := fact387 z
  have f8 := fact397 p; have f9 := fact391 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddLowFace10 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact371 h; have f1 := fact373 h; have f2 := fact374 h; have f3 := fact385 h
  have f4 := fact375 h; have f5 := fact379 z; have f6 := fact398 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace11 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 1)
    (z : Outside false r (-1) true 0 4 2) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact385 h; have f5 := fact375 h; have f6 := fact399 h; have f7 := fact400 g
  have f8 := fact396 g; have f9 := fact401 z; have f10 := fact388 s; have f11 := fact398 s
  have f12 := fact376 s; have f13 := fact389 s; have f14 := fact402 s; have f15 := fact397 p
  have f16 := fact391 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddLowFace12 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact392 h
  have f4 := fact374 h; have f5 := fact385 h; have f6 := fact375 h; have f7 := fact399 h
  have f8 := fact403 h; have f9 := fact404 g; have f10 := fact405 g; have f11 := fact387 z
  have f12 := fact393 s; have f13 := fact398 s; have f14 := fact406 s; have f15 := fact407 s
  have f16 := fact376 s; have f17 := fact389 s; have f18 := fact397 p; have f19 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddLowFace13 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 2) : False := by
  have f0 := fact371 h; have f1 := fact373 h; have f2 := fact374 h; have f3 := fact385 h
  have f4 := fact375 h; have f5 := fact399 h; have f6 := fact404 g; have f7 := fact401 z
  have f8 := fact398 s; have f9 := fact397 p; have f10 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddLowFace14 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (g : Outside false r (-1) true 0 3 3) : False := by
  have f0 := fact371 h; have f1 := fact373 h; have f2 := fact374 h; have f3 := fact385 h
  have f4 := fact375 h; have f5 := fact408 g; have f6 := fact376 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace15 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 3)
    (z : Outside false r (-1) true 0 4 2) : False := by
  have f0 := fact371 h; have f1 := fact373 h; have f2 := fact374 h; have f3 := fact385 h
  have f4 := fact375 h; have f5 := fact408 g; have f6 := fact381 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame false r (-1) true 0) :
    AltParentSharedFrame.Cover (fun i => (shape false r (-1) i).contains r true 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddLowFace0 h s p
    · exact reverseOddLowFace1 h p g z
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace3 h s z
    · exact reverseOddLowFace0 h s p
    · exact reverseOddLowFace0 h s p
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace3 h s z
    · exact reverseOddLowFace4 h p g
    · exact reverseOddLowFace4 h p g
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace5 h g z
    · exact reverseOddLowFace0 h s p
    · exact reverseOddLowFace0 h s p
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddLowFace6 h s p g z
    · exact reverseOddLowFace7 h s p g z
    · exact reverseOddLowFace8 h s p g
    · exact reverseOddLowFace3 h s z
    · exact reverseOddLowFace9 h p g z
    · exact reverseOddLowFace10 h s z
    · exact reverseOddLowFace11 h s p g z
    · exact reverseOddLowFace3 h s z
    · exact reverseOddLowFace12 h s p g z
    · exact reverseOddLowFace10 h s z
    · exact reverseOddLowFace13 h s p g z
    · exact reverseOddLowFace5 h g z
    · exact reverseOddLowFace14 h s g
    · exact reverseOddLowFace14 h s g
    · exact reverseOddLowFace15 h g z
    · exact reverseOddLowFace3 h s z

private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact412 h
  have f4 := fact413 h; have f5 := fact414 h; have f6 := fact415 s; have f7 := fact416 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact412 h
  have f4 := fact413 h; have f5 := fact414 h; have f6 := fact417 z; have f7 := fact416 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace2 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 2) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact412 h
  have f4 := fact413 h; have f5 := fact414 h; have f6 := fact418 g; have f7 := fact416 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 3) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact412 h
  have f4 := fact413 h; have f5 := fact414 h; have f6 := fact418 g; have f7 := fact419 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0) : False := by
  have f0 := fact420 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact412 h
  have f4 := fact421 h; have f5 := fact413 h; have f6 := fact414 h; have f7 := fact422 h
  have f8 := fact423 g; have f9 := fact424 s; have f10 := fact425 s; have f11 := fact426 p
  have f12 := fact427 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact412 h
  have f4 := fact421 h; have f5 := fact413 h; have f6 := fact414 h; have f7 := fact428 g
  have f8 := fact429 z; have f9 := fact427 p; have f10 := fact430 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (z : Outside false r (-1) true 1 4 3) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact412 h
  have f4 := fact421 h; have f5 := fact413 h; have f6 := fact414 h; have f7 := fact419 z
  have f8 := fact415 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact422 h; have f6 := fact431 g; have f7 := fact432 g
  have f8 := fact433 z; have f9 := fact434 s; have f10 := fact427 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddMiddleFace8 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact422 h; have f6 := fact429 z; have f7 := fact435 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace9 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have f0 := fact409 h; have f1 := fact420 h; have f2 := fact410 h; have f3 := fact411 h
  have f4 := fact412 h; have f5 := fact421 h; have f6 := fact413 h; have f7 := fact414 h
  have f8 := fact422 h; have f9 := fact436 h; have f10 := fact431 g; have f11 := fact432 g
  have f12 := fact437 z; have f13 := fact424 s; have f14 := fact435 s; have f15 := fact438 s
  have f16 := fact425 s; have f17 := fact434 s; have f18 := fact439 p; have f19 := fact427 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddMiddleFace10 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact409 h; have f1 := fact420 h; have f2 := fact410 h; have f3 := fact411 h
  have f4 := fact412 h; have f5 := fact440 h; have f6 := fact421 h; have f7 := fact413 h
  have f8 := fact414 h; have f9 := fact422 h; have f10 := fact441 h; have f11 := fact436 h
  have f12 := fact442 h; have f13 := fact443 g; have f14 := fact444 g; have f15 := fact445 z
  have f16 := fact424 s; have f17 := fact446 s; have f18 := fact435 s; have f19 := fact447 s
  have f20 := fact448 s; have f21 := fact415 s; have f22 := fact425 s; have f23 := fact427 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseOddMiddleFace11 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := gap h 3 2 0 0
  have bd8 := g 6
  have bd9 := z 5
  have bd10 := s 0 0
  have bd11 := s 1 0
  have bd12 := p 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace12 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (g : Outside false r (-1) true 1 3 3) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact422 h; have f6 := fact449 g; have f7 := fact415 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace13 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 3)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have f0 := fact409 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact413 h
  have f4 := fact414 h; have f5 := fact422 h; have f6 := fact449 g; have f7 := fact417 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame false r (-1) true 1) :
    AltParentSharedFrame.Cover (fun i => (shape false r (-1) i).contains r true 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace1 h p z
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace1 h p z
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace2 h p g
    · exact reverseOddMiddleFace2 h p g
    · exact reverseOddMiddleFace1 h p z
    · exact reverseOddMiddleFace3 h g z
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace0 h s p
    · exact reverseOddMiddleFace1 h p z
    · exact reverseOddMiddleFace0 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddMiddleFace4 h s p g
    · exact reverseOddMiddleFace5 h p g z
    · exact reverseOddMiddleFace4 h s p g
    · exact reverseOddMiddleFace6 h s z
    · exact reverseOddMiddleFace7 h s p g z
    · exact reverseOddMiddleFace8 h s z
    · exact reverseOddMiddleFace9 h s p g z
    · exact reverseOddMiddleFace6 h s z
    · exact reverseOddMiddleFace10 h s p g z
    · exact reverseOddMiddleFace8 h s z
    · exact reverseOddMiddleFace11 h s p g z
    · exact reverseOddMiddleFace3 h g z
    · exact reverseOddMiddleFace12 h s g
    · exact reverseOddMiddleFace12 h s g
    · exact reverseOddMiddleFace13 h g z
    · exact reverseOddMiddleFace6 h s z

private theorem reverseOddHighFace0 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact455 s; have f6 := fact456 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace1 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 0)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact457 g; have f6 := fact458 z; have f7 := fact456 p
  have f8 := fact459 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddHighFace2 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact460 z; have f6 := fact456 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace3 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact461 z; have f6 := fact455 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace4 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 2) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact462 g; have f6 := fact456 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace5 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact462 g; have f6 := fact461 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace6 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 0)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact463 h; have f1 := fact450 h; have f2 := fact464 h; have f3 := fact453 h
  have f4 := fact465 h; have f5 := fact466 h; have f6 := fact467 g; have f7 := fact468 z
  have f8 := fact455 s; have f9 := fact469 s; have f10 := fact470 p; have f11 := fact471 p
  have f12 := fact472 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddHighFace7 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 0)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact450 h; have f1 := fact452 h; have f2 := fact453 h; have f3 := fact457 g
  have f4 := fact458 z; have f5 := fact455 s; have f6 := fact472 p; have f7 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace8 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 0) : False := by
  have f0 := fact463 h; have f1 := fact450 h; have f2 := fact464 h; have f3 := fact453 h
  have f4 := fact465 h; have f5 := fact466 h; have f6 := fact467 g; have f7 := fact455 s
  have f8 := fact469 s; have f9 := fact470 p; have f10 := fact471 p; have f11 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddHighFace9 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 1)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact463 h; have f1 := fact450 h; have f2 := fact453 h; have f3 := fact465 h
  have f4 := fact474 g; have f5 := fact475 z; have f6 := fact455 s; have f7 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace10 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact465 h; have f5 := fact458 z; have f6 := fact476 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace11 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 1)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact465 h; have f6 := fact477 h; have f7 := fact478 h
  have f8 := fact479 h; have f9 := fact480 g; have f10 := fact474 g; have f11 := fact481 z
  have f12 := fact482 z; have f13 := fact483 s; have f14 := fact484 s; have f15 := fact485 s
  have f16 := fact455 s; have f17 := fact486 p; have f18 := fact472 p; have f19 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddHighFace12 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact465 h; have f5 := fact478 h; have f6 := fact487 g; have f7 := fact488 g
  have f8 := fact468 z; have f9 := fact476 s; have f10 := fact455 s; have f11 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddHighFace13 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact465 h; have f5 := fact478 h; have f6 := fact487 g; have f7 := fact488 g
  have f8 := fact481 z; have f9 := fact476 s; have f10 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddHighFace14 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (g : Outside false r (-1) true 2 3 3) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact465 h; have f5 := fact489 g; have f6 := fact455 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace15 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 3)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact465 h; have f5 := fact489 g; have f6 := fact460 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame false r (-1) true 2) :
    AltParentSharedFrame.Cover (fun i => (shape false r (-1) i).contains r true 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddHighFace0 h s p
    · exact reverseOddHighFace1 h p g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace3 h s z
    · exact reverseOddHighFace0 h s p
    · exact reverseOddHighFace0 h s p
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace3 h s z
    · exact reverseOddHighFace4 h p g
    · exact reverseOddHighFace4 h p g
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace5 h g z
    · exact reverseOddHighFace0 h s p
    · exact reverseOddHighFace0 h s p
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddHighFace6 h s p g z
    · exact reverseOddHighFace7 h s p g z
    · exact reverseOddHighFace8 h s p g
    · exact reverseOddHighFace3 h s z
    · exact reverseOddHighFace9 h s p g z
    · exact reverseOddHighFace10 h s z
    · exact reverseOddHighFace11 h s p g z
    · exact reverseOddHighFace3 h s z
    · exact reverseOddHighFace12 h s p g z
    · exact reverseOddHighFace10 h s z
    · exact reverseOddHighFace13 h s p g z
    · exact reverseOddHighFace5 h g z
    · exact reverseOddHighFace14 h s g
    · exact reverseOddHighFace14 h s g
    · exact reverseOddHighFace15 h g z
    · exact reverseOddHighFace3 h s z

/-- The standard copy and both head polygons have only the two common grandparents on their intersection. -/
theorem cover (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (reg : Regular r false sec)
    (sg : prev=1 ∨ prev= -1) (m : r.M ∣ r.S)
    (lat : ∀ i : Fin 7, (shape false r prev i.val).lattice r (orientation false prev) par sec) :
    AltParentSharedFrame.Cover (fun i => (shape false r prev i).contains r par sec) := by
  have h : Frame false r prev par sec := ⟨reg,m,lat⟩
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentMinusTwoBounds
