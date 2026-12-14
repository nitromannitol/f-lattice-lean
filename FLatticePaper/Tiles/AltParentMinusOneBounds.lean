import FLatticePaper.Tiles.AltParentMinusBounds

/-! A point of the negative even interface at a one exit belongs to one of its two common grandparents. -/

namespace FLatticePaper.Tiles.AltParentMinusOneBounds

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

private theorem fact0 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact2 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Frame true r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact4 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact5 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact6 {r : Register} (b0 : Frame true r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact7 {r : Register} (b0 : Frame true r 1 false 0) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 4 0 0 0

private theorem fact8 {r : Register} (b0 : Outside true r 1 false 0 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact9 {r : Register} (b0 : Outside true r 1 false 0 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.M - r.T < r.X - r.T + r.d := by
  normalize_fact b0 6

private theorem fact10 {r : Register} (b0 : Inside true r 1 false 0 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact11 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact12 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.X < r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact13 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact14 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact15 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact16 {r : Register} (b0 : Frame true r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact17 {r : Register} (b0 : Frame true r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact18 {r : Register} (b0 : Frame true r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact19 {r : Register} (b0 : Outside true r 1 false 0 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) < 0 ∨ 2 * (r.X - (r.T + 1) + r.d) < 0 :=
      by
  normalize_fact b0 5

private theorem fact20 {r : Register} (b0 : Outside true r 1 false 0 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Outside true r 1 false 0 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M + -1) + 2 * r.n) < 1 ∨ r.M - r.T < 1 -
      (r.X - r.T + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact22 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.X < 1 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact23 {r : Register} (b0 : Frame true r 1 false 0) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M ≤ r.Y - (r.M + -1) := by
  normalize_fact gap b0 4 2 0 0

private theorem fact24 {r : Register} (b0 : Outside true r 1 false 0 4 2) :
    r.X < r.T ∨ r.M < r.Y + 1 := by
  normalize_fact b0 5

private theorem fact25 {r : Register} (b0 : Outside true r 1 false 0 4 2) :
    r.X - r.T < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M + -1) := by
  normalize_fact b0 6

private theorem fact26 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.Y - r.M + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact27 {r : Register} (b0 : Frame true r 1 false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact28 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact29 {r : Register} (b0 : Outside true r 1 false 0 4 3) :
    r.M ≤ 4 + (r.X - r.T + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Outside true r 1 false 0 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.n) + r.M := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Outside true r 1 false 0 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Frame true r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact33 {r : Register} (b0 : Outside true r 1 false 0 3 1) :
    2 * r.T - r.M < r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.n ∨ 2 *
      (-1 + (r.n + r.d + (r.T + 1 - r.X))) < 0 := by
  normalize_fact b0 5

private theorem fact34 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n < 1 + r.M ∨ r.X - r.T + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact35 {r : Register} (b0 : Frame true r 1 false 0) :
    r.T + 1 < r.X ∨ r.X < r.T + 1 ∨ r.M + r.Y ≤ r.M + -1 + (r.M + r.M - 2 * r.T) ∨ r.M + -1 +
      (r.M + r.M - 2 * r.T) ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact36 {r : Register} (b0 : Outside true r 1 false 0 3 2) :
    r.X < r.T + 1 ∨ r.Y < r.M + -1 + (r.M + r.M - 2 * r.T) := by
  normalize_fact b0 5

private theorem fact37 {r : Register} (b0 : Outside true r 1 false 0 3 2) :
    r.X - (r.T + 1) < 1 ∨ 2 * r.T - r.M < r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y := by
  normalize_fact b0 6

private theorem fact38 {r : Register} (b0 : Inside true r 1 false 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact39 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n < 4 + r.M ∨ r.X - r.T + (-r.d + -r.n) ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact40 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n < 3 + r.M ∨ r.X - r.T + (-r.d + -r.n) ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact41 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n < 2 + r.M ∨ r.X - r.T + (-r.d + -r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact42 {r : Register} (b0 : Outside true r 1 false 0 3 2) :
    r.X ≤ 4 + (r.T + 1) := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Outside true r 1 false 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.T + 1) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Outside true r 1 false 0 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Inside true r 1 false 0 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact46 {r : Register} (b0 : Inside true r 1 false 0 2) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact47 {r : Register} (b0 : Frame true r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact48 {r : Register} (b0 : Frame true r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact49 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact50 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact51 {r : Register} (b0 : Frame true r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact52 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact53 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact54 {r : Register} (b0 : Outside true r 1 false 1 4 0) :
    r.Y - (r.M + -1) + 2 * r.n < 0 ∨ 0 < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact55 {r : Register} (b0 : Inside true r 1 false 1 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.T + (r.n + r.d) ≤ r.X := by
  normalize_fact b0 0 4

private theorem fact56 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact57 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.X < r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact58 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact59 {r : Register} (b0 : Frame true r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact60 {r : Register} (b0 : Frame true r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact61 {r : Register} (b0 : Frame true r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact62 {r : Register} (b0 : Outside true r 1 false 1 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.n < 1 ∨ r.T + r.T - r.M <
      -(2 * (r.X - (r.T + 1) + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact63 {r : Register} (b0 : Outside true r 1 false 1 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Outside true r 1 false 1 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d < 1 := by
  normalize_fact b0 5

private theorem fact65 {r : Register} (b0 : Frame true r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact66 {r : Register} (b0 : Frame true r 1 false 1) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M ≤ r.Y - (r.M + -1) := by
  normalize_fact gap b0 4 2 0 0

private theorem fact67 {r : Register} (b0 : Outside true r 1 false 1 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Outside true r 1 false 1 4 2) :
    r.X < r.T ∨ r.M < r.Y + 1 := by
  normalize_fact b0 5

private theorem fact69 {r : Register} (b0 : Outside true r 1 false 1 4 2) :
    r.X - r.T < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M + -1) := by
  normalize_fact b0 6

private theorem fact70 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact71 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.X < 1 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact72 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact73 {r : Register} (b0 : Outside true r 1 false 1 4 3) :
    r.M ≤ 4 + (r.X - r.T + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Outside true r 1 false 1 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Outside true r 1 false 1 4 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Outside true r 1 false 1 3 1) :
    2 * r.T - r.M - (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n)) < 1 ∨ r.T + r.T - r.M <
      -(2 * (-1 + (-r.d + (r.T + 1 - r.X)))) := by
  normalize_fact b0 6

private theorem fact77 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.Y - (r.M + -1) + (r.d - r.n) < r.M ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact78 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact79 {r : Register} (b0 : Frame true r 1 false 1) :
    r.T + 1 < r.X ∨ r.X < r.T + 1 ∨ r.M + r.Y ≤ r.M + -1 + (r.M + r.M - 2 * r.T) ∨ r.M + -1 +
      (r.M + r.M - 2 * r.T) ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact80 {r : Register} (b0 : Outside true r 1 false 1 3 2) :
    r.X < r.T + 1 ∨ r.Y < r.M + -1 + (r.M + r.M - 2 * r.T) := by
  normalize_fact b0 5

private theorem fact81 {r : Register} (b0 : Outside true r 1 false 1 3 2) :
    r.X - (r.T + 1) < 1 ∨ 2 * r.T - r.M < r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y := by
  normalize_fact b0 6

private theorem fact82 {r : Register} (b0 : Inside true r 1 false 1 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact83 {r : Register} (b0 : Outside true r 1 false 1 3 2) :
    r.X ≤ 4 + (r.T + 1) := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Outside true r 1 false 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.T + 1) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Outside true r 1 false 1 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Inside true r 1 false 1 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact87 {r : Register} (b0 : Frame true r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact88 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact89 {r : Register} (b0 : Frame true r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact90 {r : Register} (b0 : Frame true r 1 false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact91 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact92 {r : Register} (b0 : Frame true r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact93 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact94 {r : Register} (b0 : Outside true r 1 false 2 4 0) :
    r.Y - (r.M + -1) + 2 * r.n < 0 ∨ 0 < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact95 {r : Register} (b0 : Inside true r 1 false 2 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.T + (r.n + r.d) ≤ r.X := by
  normalize_fact b0 0 4

private theorem fact96 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact97 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.X < r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact98 {r : Register} (b0 : Frame true r 1 false 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact99 {r : Register} (b0 : Frame true r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact100 {r : Register} (b0 : Outside true r 1 false 2 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.n < 1 ∨ r.T + r.T - r.M <
      -(2 * (r.X - (r.T + 1) + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact101 {r : Register} (b0 : Outside true r 1 false 2 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact103 {r : Register} (b0 : Frame true r 1 false 2) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M ≤ r.Y - (r.M + -1) := by
  normalize_fact gap b0 4 2 0 0

private theorem fact104 {r : Register} (b0 : Outside true r 1 false 2 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Outside true r 1 false 2 4 2) :
    r.X < r.T ∨ r.M < r.Y + 1 := by
  normalize_fact b0 5

private theorem fact106 {r : Register} (b0 : Outside true r 1 false 2 4 2) :
    r.X - r.T < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M + -1) := by
  normalize_fact b0 6

private theorem fact107 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact108 {r : Register} (b0 : Frame true r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact109 {r : Register} (b0 : Outside true r 1 false 2 4 3) :
    r.M ≤ 4 + (r.X - r.T + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Outside true r 1 false 2 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact111 {r : Register} (b0 : Outside true r 1 false 2 4 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact112 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact113 {r : Register} (b0 : Frame true r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact114 {r : Register} (b0 : Outside true r 1 false 2 3 1) :
    2 * r.T - r.M - (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n)) < 1 ∨ r.T + r.T - r.M <
      -(2 * (-1 + (-r.d + (r.T + 1 - r.X)))) := by
  normalize_fact b0 6

private theorem fact115 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.X < 1 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact116 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.Y - (r.M + -1) + (r.d - r.n) < r.M ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact117 {r : Register} (b0 : Frame true r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact118 {r : Register} (b0 : Outside true r 1 false 2 3 2) :
    r.X ≤ 4 + (r.T + 1) := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Frame true r 1 false 2) :
    r.T + 1 < r.X ∨ r.X < r.T + 1 ∨ r.M + r.Y ≤ r.M + -1 + (r.M + r.M - 2 * r.T) ∨ r.M + -1 +
      (r.M + r.M - 2 * r.T) ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact120 {r : Register} (b0 : Outside true r 1 false 2 3 2) :
    r.X < r.T + 1 ∨ r.Y < r.M + -1 + (r.M + r.M - 2 * r.T) := by
  normalize_fact b0 5

private theorem fact121 {r : Register} (b0 : Outside true r 1 false 2 3 2) :
    r.X - (r.T + 1) < 1 ∨ 2 * r.T - r.M < r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y := by
  normalize_fact b0 6

private theorem fact122 {r : Register} (b0 : Inside true r 1 false 2 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact123 {r : Register} (b0 : Outside true r 1 false 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.T + 1) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact124 {r : Register} (b0 : Inside true r 1 false 2 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : Inside true r 1 false 2 2) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact126 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact127 {r : Register} (b0 : Frame true r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact128 {r : Register} (b0 : Frame true r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact129 {r : Register} (b0 : Frame true r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact130 {r : Register} (b0 : Frame true r 1 true 0) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 4 0 0 0

private theorem fact131 {r : Register} (b0 : Outside true r 1 true 0 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact132 {r : Register} (b0 : Outside true r 1 true 0 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.M - r.T < r.X - r.T + r.d := by
  normalize_fact b0 6

private theorem fact133 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ 4 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 1

private theorem fact134 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ 3 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 2

private theorem fact135 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact136 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact137 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n < 1 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact138 {r : Register} (b0 : Inside true r 1 true 0 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact139 {r : Register} (b0 : Inside true r 1 true 0 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact140 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact141 {r : Register} (b0 : Frame true r 1 true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact142 {r : Register} (b0 : Frame true r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact143 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact144 {r : Register} (b0 : Outside true r 1 true 0 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) < 0 ∨ 2 * (r.X - (r.T + 1) + r.d) < 0 :=
      by
  normalize_fact b0 5

private theorem fact145 {r : Register} (b0 : Outside true r 1 true 0 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact146 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact147 {r : Register} (b0 : Frame true r 1 true 0) :
    0 < r.X - (r.T + 1) + (r.d + -r.n) ∨ r.X - (r.T + 1) + (r.d + -r.n) < 0 ∨ r.Y -
      (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y -
      (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact148 {r : Register} (b0 : Frame true r 1 true 0) :
    0 < r.X - r.T + (r.d + -r.n) ∨ r.X - r.T + (r.d + -r.n) < 0 ∨ r.Y - (r.M + -1) + 2 * r.d ≤ 0 ∨
      r.M ≤ r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 0

private theorem fact149 {r : Register} (b0 : Outside true r 1 true 0 4 2) :
    r.X - r.T + (r.d + -r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact150 {r : Register} (b0 : Outside true r 1 true 0 4 2) :
    r.X - r.T + (r.d + -r.n) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) < r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact151 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact152 {r : Register} (b0 : Outside true r 1 true 0 4 3) :
    r.M ≤ 4 + (r.X - r.T + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact153 {r : Register} (b0 : Outside true r 1 true 0 3 1) :
    2 * r.T - r.M < r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) ∨ 2 * (-1 + (r.T + 1 - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact154 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n < 2 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact155 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n < r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact156 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.Y ≤ r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact157 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.Y - (r.M + -1) < 4 + r.M ∨ 4 * r.T + r.X ≤ r.T := by
  normalize_fact b0 1 1

private theorem fact158 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.Y - (r.M + -1) < 3 + r.M ∨ 3 * r.T + r.X ≤ r.T := by
  normalize_fact b0 1 2

private theorem fact159 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.Y - (r.M + -1) < 2 + r.M ∨ 2 * r.T + r.X ≤ r.T := by
  normalize_fact b0 1 3

private theorem fact160 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.Y - (r.M + -1) < 1 + r.M ∨ r.X ≤ 0 := by
  normalize_fact b0 1 4

private theorem fact161 {r : Register} (b0 : Frame true r 1 true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact162 {r : Register} (b0 : Frame true r 1 true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact163 {r : Register} (b0 : Outside true r 1 true 0 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T))) + r.M := by
  normalize_fact b0 0

private theorem fact164 {r : Register} (b0 : Outside true r 1 true 0 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact165 {r : Register} (b0 : Outside true r 1 true 0 3 2) :
    r.X - (r.T + 1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact166 {r : Register} (b0 : Outside true r 1 true 0 3 2) :
    r.X - (r.T + 1) + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - 2 * r.T) < r.M + -1 +
      (r.M + r.M - 2 * r.T) - r.Y := by
  normalize_fact b0 4

private theorem fact167 {r : Register} (b0 : Outside true r 1 true 0 3 2) :
    r.X - (r.T + 1) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y := by
  normalize_fact b0 5

private theorem fact168 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact169 {r : Register} (b0 : Outside true r 1 true 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.T + 1) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact170 {r : Register} (b0 : Inside true r 1 true 0 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact171 {r : Register} (b0 : Outside true r 1 true 0 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact172 {r : Register} (b0 : Inside true r 1 true 0 2) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact173 {r : Register} (b0 : Frame true r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact174 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact175 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact176 {r : Register} (b0 : Frame true r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact177 {r : Register} (b0 : Frame true r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact178 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact179 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact180 {r : Register} (b0 : Frame true r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact181 {r : Register} (b0 : Frame true r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact182 {r : Register} (b0 : Frame true r 1 true 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 4 0 0 0

private theorem fact183 {r : Register} (b0 : Outside true r 1 true 1 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact184 {r : Register} (b0 : Outside true r 1 true 1 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.M - r.T < r.X - r.T + r.d := by
  normalize_fact b0 6

private theorem fact185 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ 4 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 1

private theorem fact186 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ 3 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 2

private theorem fact187 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact188 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact189 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.X + r.n < 1 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact190 {r : Register} (b0 : Inside true r 1 true 1 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact191 {r : Register} (b0 : Inside true r 1 true 1 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact192 {r : Register} (b0 : Inside true r 1 true 1 1) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact193 {r : Register} (b0 : Outside true r 1 true 1 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) < 0 ∨ 2 * (r.X - (r.T + 1) + r.d) < 0 :=
      by
  normalize_fact b0 5

private theorem fact194 {r : Register} (b0 : Outside true r 1 true 1 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact195 {r : Register} (b0 : Outside true r 1 true 1 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M + -1)) < 1 ∨ r.M - r.T < 1 - (r.X - r.T) := by
  normalize_fact b0 6

private theorem fact196 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact197 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.X + r.n < r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact198 {r : Register} (b0 : Frame true r 1 true 1) :
    0 < r.X - (r.T + 1) + (r.d + -r.n) ∨ r.X - (r.T + 1) + (r.d + -r.n) < 0 ∨ r.Y -
      (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y -
      (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact199 {r : Register} (b0 : Frame true r 1 true 1) :
    0 < r.X - r.T + (r.d + -r.n) ∨ r.X - r.T + (r.d + -r.n) < 0 ∨ r.Y - (r.M + -1) + 2 * r.d ≤ 0 ∨
      r.M ≤ r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 0

private theorem fact200 {r : Register} (b0 : Outside true r 1 true 1 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact201 {r : Register} (b0 : Outside true r 1 true 1 4 2) :
    r.X - r.T + (r.d + -r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact202 {r : Register} (b0 : Outside true r 1 true 1 4 2) :
    r.X - r.T + (r.d + -r.n) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) < r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact203 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact204 {r : Register} (b0 : Outside true r 1 true 1 4 3) :
    r.M ≤ 4 + (r.X - r.T + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact205 {r : Register} (b0 : Outside true r 1 true 1 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T))) + r.M := by
  normalize_fact b0 0

private theorem fact206 {r : Register} (b0 : Outside true r 1 true 1 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact207 {r : Register} (b0 : Outside true r 1 true 1 3 1) :
    2 * r.T - r.M < r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) ∨ 2 * (-1 + (r.T + 1 - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact208 {r : Register} (b0 : Inside true r 1 true 1 1) :
    r.Y - (r.M + -1) < 1 + r.M ∨ r.X ≤ 0 := by
  normalize_fact b0 1 4

private theorem fact209 {r : Register} (b0 : Inside true r 1 true 1 1) :
    r.Y - (r.M + -1) < 2 + r.M ∨ 2 * r.T + r.X ≤ r.T := by
  normalize_fact b0 1 3

private theorem fact210 {r : Register} (b0 : Outside true r 1 true 1 3 2) :
    r.X - (r.T + 1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact211 {r : Register} (b0 : Outside true r 1 true 1 3 2) :
    r.X - (r.T + 1) + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - 2 * r.T) < r.M + -1 +
      (r.M + r.M - 2 * r.T) - r.Y := by
  normalize_fact b0 4

private theorem fact212 {r : Register} (b0 : Outside true r 1 true 1 3 2) :
    r.X - (r.T + 1) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y := by
  normalize_fact b0 5

private theorem fact213 {r : Register} (b0 : Outside true r 1 true 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.T + 1) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact214 {r : Register} (b0 : Inside true r 1 true 1 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact215 {r : Register} (b0 : Frame true r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact216 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact217 {r : Register} (b0 : Frame true r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact218 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact219 {r : Register} (b0 : Frame true r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact220 {r : Register} (b0 : Frame true r 1 true 2) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 4 0 0 0

private theorem fact221 {r : Register} (b0 : Outside true r 1 true 2 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact222 {r : Register} (b0 : Outside true r 1 true 2 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.M - r.T < r.X - r.T + r.d := by
  normalize_fact b0 6

private theorem fact223 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -4 < r.Y - r.M + (r.d - r.n) ∨ 4 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 1

private theorem fact224 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -3 < r.Y - r.M + (r.d - r.n) ∨ 3 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 2

private theorem fact225 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact226 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact227 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact228 {r : Register} (b0 : Inside true r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact229 {r : Register} (b0 : Inside true r 1 true 2 1) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact230 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact231 {r : Register} (b0 : Outside true r 1 true 2 3 0) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) < 0 ∨ 2 * (r.X - (r.T + 1) + r.d) < 0 :=
      by
  normalize_fact b0 5

private theorem fact232 {r : Register} (b0 : Outside true r 1 true 2 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M + -1)) < 1 ∨ r.M - r.T < 1 - (r.X - r.T) := by
  normalize_fact b0 6

private theorem fact233 {r : Register} (b0 : Frame true r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact234 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact235 {r : Register} (b0 : Frame true r 1 true 2) :
    0 < r.X - r.T + r.n ∨ r.X - r.T + r.n < 0 ∨ r.Y - (r.M + -1) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y -
      (r.M + -1) + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 0

private theorem fact236 {r : Register} (b0 : Outside true r 1 true 2 4 2) :
    r.X - r.T + r.n < 0 ∨ 0 < r.Y - (r.M + -1) + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact237 {r : Register} (b0 : Outside true r 1 true 2 4 2) :
    r.X - r.T + r.n < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M + -1) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact238 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.Y ≤ r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact239 {r : Register} (b0 : Frame true r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact240 {r : Register} (b0 : Frame true r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact241 {r : Register} (b0 : Outside true r 1 true 2 4 3) :
    r.M ≤ 4 + (r.X - r.T + (r.d + -r.n)) + r.T := by
  normalize_fact b0 0

private theorem fact242 {r : Register} (b0 : Outside true r 1 true 2 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T))) + r.M := by
  normalize_fact b0 0

private theorem fact243 {r : Register} (b0 : Outside true r 1 true 2 4 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact244 {r : Register} (b0 : Frame true r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact245 {r : Register} (b0 : Outside true r 1 true 2 3 1) :
    2 * r.T - r.M < r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) ∨ 2 * (-1 + (r.T + 1 - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact246 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < 1 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact247 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact248 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.Y - (r.M + -1) < 1 + r.M ∨ r.X ≤ 0 := by
  normalize_fact b0 1 4

private theorem fact249 {r : Register} (b0 : Outside true r 1 true 2 4 2) :
    r.X - r.T + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact250 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact251 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact252 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact253 {r : Register} (b0 : Outside true r 1 true 2 3 2) :
    r.X - (r.T + 1) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact254 {r : Register} (b0 : Frame true r 1 true 2) :
    0 < r.X - (r.T + 1) + r.n ∨ r.X - (r.T + 1) + r.n < 0 ∨ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T))
      + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (-r.d - r.n) := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact255 {r : Register} (b0 : Outside true r 1 true 2 3 2) :
    r.X - (r.T + 1) + r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y) := by
  normalize_fact b0 5

private theorem fact256 {r : Register} (b0 : Outside true r 1 true 2 3 2) :
    r.X - (r.T + 1) + r.n < 1 ∨ 2 * r.T - r.M < r.n + r.d + (r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y)
      := by
  normalize_fact b0 6

private theorem fact257 {r : Register} (b0 : Outside true r 1 true 2 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact258 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact259 {r : Register} (b0 : Outside true r 1 true 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.T + 1) + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact260 {r : Register} (b0 : Inside true r 1 true 2 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact261 {r : Register} (b0 : Inside true r 1 true 2 2) :
    r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact262 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact263 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact264 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact265 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact266 {r : Register} (b0 : Frame true r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact267 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact268 {r : Register} (b0 : Outside true r (-1) false 0 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact269 {r : Register} (b0 : Outside true r (-1) false 0 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) < -1 ∨ r.d + (r.T - r.M) < r.T - r.X := by
  normalize_fact b0 4

private theorem fact270 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact271 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact272 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.M < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact273 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.Y - (r.M - 1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact274 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact275 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact276 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact277 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact278 {r : Register} (b0 : Frame true r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact279 {r : Register} (b0 : Outside true r (-1) false 0 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.d) := by
  normalize_fact b0 8

private theorem fact280 {r : Register} (b0 : Outside true r (-1) false 0 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + 2) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact281 {r : Register} (b0 : Outside true r (-1) false 0 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + 2) + 2 * r.n) < 1 ∨ r.M - r.T < r.X - r.T +
      (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact282 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.M < 4 + r.X ∨ 4 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact283 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact284 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact285 {r : Register} (b0 : Frame true r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact286 {r : Register} (b0 : Outside true r (-1) false 0 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact287 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T + (r.M - r.T + -1)) ∨ r.X -
      (r.M - r.T + (r.M - r.T + -1)) < r.T + r.T - r.M + r.n ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) ≤ 2 ∨ r.M ≤ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact288 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M - 1 + 2) + (r.d + r.n) +
      1 ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + 2) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact289 {r : Register} (b0 : Outside true r (-1) false 0 4 3) :
    r.M - r.T - (r.X - r.T + -r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + 2) + (r.d + r.n) + 1
      := by
  normalize_fact b0 6

private theorem fact290 {r : Register} (b0 : Outside true r (-1) false 0 4 3) :
    r.M - r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) < r.Y - (r.M - 1 + 2) +
      (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact291 {r : Register} (b0 : Outside true r (-1) false 0 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n) + r.M := by
  normalize_fact b0 0

private theorem fact292 {r : Register} (b0 : Outside true r (-1) false 0 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact293 {r : Register} (b0 : Outside true r (-1) false 0 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n) < -1 ∨ r.M -
      (r.T + r.T) < 2 * (1 - (r.X - (r.M - r.T + (r.M - r.T + -1)) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact294 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.Y - (r.M - 1) + 2 * r.n < 4 + r.M ∨ r.n + r.d + (r.M - r.T - r.X) ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact295 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.Y - (r.M - 1) + 2 * r.n < 1 + r.M ∨ r.n + r.d + (r.M - r.T - r.X) ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact296 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact297 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.Y - r.M + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact298 {r : Register} (b0 : Outside true r (-1) false 0 3 2) :
    r.X ≤ 4 + (r.M - r.T + (r.M - r.T + -1)) := by
  normalize_fact b0 0

private theorem fact299 {r : Register} (b0 : Outside true r (-1) false 0 4 3) :
    r.M ≤ 4 + (r.X - r.T + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact300 {r : Register} (b0 : Outside true r (-1) false 0 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T + (r.M - r.T + -1)) + -r.n) < -1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact301 {r : Register} (b0 : Outside true r (-1) false 0 3 3) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T + (r.M - r.T + -1)) ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact302 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact303 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.M < 2 + r.X ∨ 2 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact304 {r : Register} (b0 : Outside true r (-1) false 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T + (r.M - r.T + -1)) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact305 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact306 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact307 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact308 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact309 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact310 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact311 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact312 {r : Register} (b0 : Frame true r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact313 {r : Register} (b0 : Frame true r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact314 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact315 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact316 {r : Register} (b0 : Frame true r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact317 {r : Register} (b0 : Frame true r (-1) false 1) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X -
      r.M + (-r.d + -r.n) := by
  normalize_fact gap b0 0 0 0 (-1)

private theorem fact318 {r : Register} (b0 : Outside true r (-1) false 1 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact319 {r : Register} (b0 : Outside true r (-1) false 1 4 0) :
    r.Y - (r.M - 1 + 2) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 5

private theorem fact320 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    -4 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact321 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    -3 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(3 * r.T) := by
  normalize_fact b0 0 2

private theorem fact322 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    -2 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 0 3

private theorem fact323 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact324 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact325 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.M < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact326 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact327 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact328 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact329 {r : Register} (b0 : Outside true r (-1) false 1 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n < 2 ∨ r.T + r.T - r.M < r.X -
      (r.M - r.T + (r.M - r.T + -1)) + (-r.d + -r.n) := by
  normalize_fact b0 7

private theorem fact330 {r : Register} (b0 : Outside true r (-1) false 1 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + 2) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact331 {r : Register} (b0 : Outside true r (-1) false 1 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + 2) + (r.d - r.n)) < 2 ∨ 2 * (r.M - r.T) < r.X - r.T +
      r.d + 1 := by
  normalize_fact b0 7

private theorem fact332 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact333 {r : Register} (b0 : Outside true r (-1) false 1 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact334 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T + (r.M - r.T + -1)) ∨ r.X -
      (r.M - r.T + (r.M - r.T + -1)) < r.T + r.T - r.M + r.n ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) ≤ 2 ∨ r.M ≤ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact335 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M - 1 + 2) + (r.d + r.n) +
      1 ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + 2) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact336 {r : Register} (b0 : Outside true r (-1) false 1 4 3) :
    r.M ≤ 4 + (r.X - r.T + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact337 {r : Register} (b0 : Outside true r (-1) false 1 4 3) :
    r.M - r.T - (r.X - r.T + -r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + 2) + (r.d + r.n) + 1
      := by
  normalize_fact b0 6

private theorem fact338 {r : Register} (b0 : Outside true r (-1) false 1 4 3) :
    r.M - r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) < r.Y - (r.M - 1 + 2) +
      (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact339 {r : Register} (b0 : Outside true r (-1) false 1 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact340 {r : Register} (b0 : Outside true r (-1) false 1 4 0) :
    r.Y - (r.M - 1 + 2) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact341 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact342 {r : Register} (b0 : Outside true r (-1) false 1 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < -2 ∨
      -(2 * (r.T + r.T - r.M)) < 2 * (1 - (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.d)) := by
  normalize_fact b0 3

private theorem fact343 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 + r.M ∨ r.M - r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 1 3

private theorem fact344 {r : Register} (b0 : Outside true r (-1) false 1 3 2) :
    r.X ≤ 4 + (r.M - r.T + (r.M - r.T + -1)) := by
  normalize_fact b0 0

private theorem fact345 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact346 {r : Register} (b0 : Outside true r (-1) false 1 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T + (r.M - r.T + -1)) + -r.n) < -1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact347 {r : Register} (b0 : Outside true r (-1) false 1 3 3) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T + (r.M - r.T + -1)) ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact348 {r : Register} (b0 : Outside true r (-1) false 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T + (r.M - r.T + -1)) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact349 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact350 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact351 {r : Register} (b0 : Frame true r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact352 {r : Register} (b0 : Frame true r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact353 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact354 {r : Register} (b0 : Frame true r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact355 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact356 {r : Register} (b0 : Frame true r (-1) false 2) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X -
      r.M + (-r.d + -r.n) := by
  normalize_fact gap b0 0 0 0 (-1)

private theorem fact357 {r : Register} (b0 : Outside true r (-1) false 2 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact358 {r : Register} (b0 : Outside true r (-1) false 2 4 0) :
    r.Y - (r.M - 1 + 2) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 5

private theorem fact359 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact360 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact361 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact362 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.M < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact363 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact364 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact365 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact366 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact367 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact368 {r : Register} (b0 : Frame true r (-1) false 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact369 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact370 {r : Register} (b0 : Outside true r (-1) false 2 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n < 2 ∨ r.T + r.T - r.M < r.X -
      (r.M - r.T + (r.M - r.T + -1)) + (-r.d + -r.n) := by
  normalize_fact b0 7

private theorem fact371 {r : Register} (b0 : Outside true r (-1) false 2 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + 2) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact372 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact373 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact374 {r : Register} (b0 : Outside true r (-1) false 2 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact375 {r : Register} (b0 : Frame true r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact376 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T + (r.M - r.T + -1)) ∨ r.X -
      (r.M - r.T + (r.M - r.T + -1)) < r.T + r.T - r.M + r.n ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) ≤ 2 ∨ r.M ≤ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact377 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M - 1 + 2) + (r.d + r.n) +
      1 ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + 2) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact378 {r : Register} (b0 : Outside true r (-1) false 2 4 3) :
    r.M - r.T - (r.X - r.T + -r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + 2) + (r.d + r.n) + 1
      := by
  normalize_fact b0 6

private theorem fact379 {r : Register} (b0 : Outside true r (-1) false 2 4 3) :
    r.M - r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) < r.Y - (r.M - 1 + 2) +
      (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact380 {r : Register} (b0 : Outside true r (-1) false 2 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact381 {r : Register} (b0 : Outside true r (-1) false 2 4 0) :
    r.Y - (r.M - 1 + 2) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact382 {r : Register} (b0 : Outside true r (-1) false 2 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < -2 ∨
      -(2 * (r.T + r.T - r.M)) < 2 * (1 - (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.d)) := by
  normalize_fact b0 3

private theorem fact383 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact384 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 + r.M ∨ r.M - r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 1 3

private theorem fact385 {r : Register} (b0 : Outside true r (-1) false 2 3 2) :
    r.X ≤ 4 + (r.M - r.T + (r.M - r.T + -1)) := by
  normalize_fact b0 0

private theorem fact386 {r : Register} (b0 : Outside true r (-1) false 2 4 3) :
    r.M ≤ 4 + (r.X - r.T + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact387 {r : Register} (b0 : Outside true r (-1) false 2 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T + (r.M - r.T + -1)) + -r.n) < -1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact388 {r : Register} (b0 : Outside true r (-1) false 2 3 3) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T + (r.M - r.T + -1)) ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact389 {r : Register} (b0 : Outside true r (-1) false 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T + (r.M - r.T + -1)) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact390 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact391 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact392 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact393 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact394 {r : Register} (b0 : Frame true r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact395 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact396 {r : Register} (b0 : Outside true r (-1) true 0 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact397 {r : Register} (b0 : Outside true r (-1) true 0 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) < -1 ∨ r.d + (r.T - r.M) < r.T - r.X := by
  normalize_fact b0 4

private theorem fact398 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact399 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact400 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact401 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact402 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact403 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact404 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact405 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact406 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact407 {r : Register} (b0 : Outside true r (-1) true 0 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.d) := by
  normalize_fact b0 8

private theorem fact408 {r : Register} (b0 : Outside true r (-1) true 0 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + 2)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact409 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact410 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact411 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact412 {r : Register} (b0 : Outside true r (-1) true 0 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact413 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact414 {r : Register} (b0 : Frame true r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact415 {r : Register} (b0 : Frame true r (-1) true 0) :
    r.M - r.T < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M - r.T ∨ r.Y - (r.M - 1 + 2) + (-r.d - r.n) +
      1 ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + 2) + (-r.d - r.n) + 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact416 {r : Register} (b0 : Outside true r (-1) true 0 4 3) :
    r.M ≤ 4 + (r.X - r.T + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact417 {r : Register} (b0 : Outside true r (-1) true 0 4 3) :
    r.M - r.T < r.X - r.T + r.n ∨ 0 < r.Y - (r.M - 1 + 2) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact418 {r : Register} (b0 : Outside true r (-1) true 0 4 3) :
    r.M - r.T - (r.X - r.T + r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + 2) + (-r.d + -r.n) +
      1 := by
  normalize_fact b0 6

private theorem fact419 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact420 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact421 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact422 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact423 {r : Register} (b0 : Frame true r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact424 {r : Register} (b0 : Outside true r (-1) true 0 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T)))) + r.M := by
  normalize_fact b0 0

private theorem fact425 {r : Register} (b0 : Outside true r (-1) true 0 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T)))) < -1 ∨ r.M - (r.T + r.T) < 2 *
      (1 - (r.X - (r.M - r.T + (r.M - r.T + -1)))) := by
  normalize_fact b0 4

private theorem fact426 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    r.Y - (r.M - 1) < 4 + r.M ∨ 4 * r.T + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact427 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    r.Y - (r.M - 1) < 1 + r.M ∨ r.M ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact428 {r : Register} (b0 : Outside true r (-1) true 0 3 2) :
    r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact429 {r : Register} (b0 : Outside true r (-1) true 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact430 {r : Register} (b0 : Frame true r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact431 {r : Register} (b0 : Frame true r (-1) true 0) :
    r.T + r.T - r.M < r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n ∨ r.X -
      (r.M - r.T + (r.M - r.T + -1)) + r.n < r.T + r.T - r.M ∨ r.M +
      (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n)) ≤ 2 ∨ 2 ≤ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n) := by
  normalize_fact gap b0 3 3 0 (-1)

private theorem fact432 {r : Register} (b0 : Outside true r (-1) true 0 3 3) :
    r.T + r.T - r.M < r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact433 {r : Register} (b0 : Outside true r (-1) true 0 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n) < 1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact434 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact435 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact436 {r : Register} (b0 : Outside true r (-1) true 0 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact437 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact438 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact439 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact440 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact441 {r : Register} (b0 : Frame true r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact442 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact443 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact444 {r : Register} (b0 : Outside true r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) < -1 ∨ r.d + (r.T - r.M) < r.T - r.X := by
  normalize_fact b0 4

private theorem fact445 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact446 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact447 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact448 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact449 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact450 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact451 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact452 {r : Register} (b0 : Frame true r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact453 {r : Register} (b0 : Outside true r (-1) true 1 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.d) := by
  normalize_fact b0 8

private theorem fact454 {r : Register} (b0 : Outside true r (-1) true 1 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + 2)) < 1 ∨ r.M - r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact455 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact456 {r : Register} (b0 : Frame true r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact457 {r : Register} (b0 : Outside true r (-1) true 1 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact458 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact459 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.M - r.T < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M - r.T ∨ r.Y - (r.M - 1 + 2) + (-r.d - r.n) +
      1 ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + 2) + (-r.d - r.n) + 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact460 {r : Register} (b0 : Outside true r (-1) true 1 4 3) :
    r.M - r.T < r.X - r.T + r.n ∨ 0 < r.Y - (r.M - 1 + 2) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact461 {r : Register} (b0 : Outside true r (-1) true 1 4 3) :
    r.M - r.T - (r.X - r.T + r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + 2) + (-r.d + -r.n) +
      1 := by
  normalize_fact b0 6

private theorem fact462 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact463 {r : Register} (b0 : Outside true r (-1) true 1 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T)))) + r.M := by
  normalize_fact b0 0

private theorem fact464 {r : Register} (b0 : Outside true r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact465 {r : Register} (b0 : Outside true r (-1) true 1 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T)))) < -1 ∨ r.M - (r.T + r.T) < 2 *
      (1 - (r.X - (r.M - r.T + (r.M - r.T + -1)))) := by
  normalize_fact b0 4

private theorem fact466 {r : Register} (b0 : Outside true r (-1) true 1 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + 2)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact467 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.Y - (r.M - 1) < 4 + r.M ∨ 4 * r.T + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact468 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.Y - (r.M - 1) < 1 + r.M ∨ r.M ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact469 {r : Register} (b0 : Outside true r (-1) true 1 3 2) :
    r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact470 {r : Register} (b0 : Outside true r (-1) true 1 4 3) :
    r.M ≤ 4 + (r.X - r.T + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact471 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact472 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.T + r.T - r.M < r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n ∨ r.X -
      (r.M - r.T + (r.M - r.T + -1)) + r.n < r.T + r.T - r.M ∨ r.M +
      (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n)) ≤ 2 ∨ 2 ≤ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n) := by
  normalize_fact gap b0 3 3 0 (-1)

private theorem fact473 {r : Register} (b0 : Outside true r (-1) true 1 3 3) :
    r.T + r.T - r.M < r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact474 {r : Register} (b0 : Outside true r (-1) true 1 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n) < 1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact475 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact476 {r : Register} (b0 : Outside true r (-1) true 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact477 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.Y - (r.M - 1) < 3 + r.M ∨ 3 * r.T + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact478 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact479 {r : Register} (b0 : Frame true r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact480 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact481 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact482 {r : Register} (b0 : Frame true r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact483 {r : Register} (b0 : Outside true r (-1) true 2 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact484 {r : Register} (b0 : Outside true r (-1) true 2 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) < -1 ∨ r.d + (r.T - r.M) < r.T - r.X := by
  normalize_fact b0 4

private theorem fact485 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact486 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact487 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact488 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -2 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact489 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -1 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact490 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact491 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact492 {r : Register} (b0 : Frame true r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact493 {r : Register} (b0 : Outside true r (-1) true 2 3 0) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1)) + r.d) := by
  normalize_fact b0 8

private theorem fact494 {r : Register} (b0 : Outside true r (-1) true 2 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + 2)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact495 {r : Register} (b0 : Outside true r (-1) true 2 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + 2)) < 1 ∨ r.M - r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact496 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    0 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact497 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact498 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact499 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact500 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact501 {r : Register} (b0 : Outside true r (-1) true 2 4 2) :
    r.X - r.T + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact502 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact503 {r : Register} (b0 : Frame true r (-1) true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact504 {r : Register} (b0 : Frame true r (-1) true 2) :
    r.T + r.T - r.M < r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n) ∨ r.X -
      (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n) < r.T + r.T - r.M ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.d ≤ 2 ∨ r.M ≤ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.d - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact505 {r : Register} (b0 : Frame true r (-1) true 2) :
    r.M - r.T < r.X - r.T + (r.d + -r.n) ∨ r.X - r.T + (r.d + -r.n) < r.M - r.T ∨ r.Y -
      (r.M - 1 + 2) + 2 * r.d + 1 ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + 2) + 2 * r.d + 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact506 {r : Register} (b0 : Outside true r (-1) true 2 4 3) :
    r.M - r.T - (r.X - r.T + (r.d + -r.n)) < 1 ∨ r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + 2) + 2 * r.d
      + 1 := by
  normalize_fact b0 6

private theorem fact507 {r : Register} (b0 : Outside true r (-1) true 2 4 3) :
    r.M - r.T - (r.X - r.T + (r.d + -r.n)) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) < r.Y - (r.M - 1 + 2) + 2
      * r.d + 1 := by
  normalize_fact b0 7

private theorem fact508 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact509 {r : Register} (b0 : Outside true r (-1) true 2 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T)))) + r.M := by
  normalize_fact b0 0

private theorem fact510 {r : Register} (b0 : Outside true r (-1) true 2 4 0) :
    r.Y - (r.M - 1 + 2) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact511 {r : Register} (b0 : Frame true r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact512 {r : Register} (b0 : Outside true r (-1) true 2 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T)))) < -1 ∨ r.M - (r.T + r.T) < 2 *
      (1 - (r.X - (r.M - r.T + (r.M - r.T + -1)))) := by
  normalize_fact b0 4

private theorem fact513 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.Y - (r.M - 1) < 4 + r.M ∨ 4 * r.T + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact514 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.Y - (r.M - 1) < 1 + r.M ∨ r.M ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact515 {r : Register} (b0 : Outside true r (-1) true 2 3 2) :
    r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact516 {r : Register} (b0 : Outside true r (-1) true 2 4 3) :
    r.M ≤ 4 + (r.X - r.T + (r.d + -r.n)) + r.T := by
  normalize_fact b0 0

private theorem fact517 {r : Register} (b0 : Frame true r (-1) true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact518 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact519 {r : Register} (b0 : Outside true r (-1) true 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact520 {r : Register} (b0 : Outside true r (-1) true 2 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n)) < -1 ∨ r.M - 2 * r.T < 2
      - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.d) := by
  normalize_fact b0 4

private theorem fact521 {r : Register} (b0 : Outside true r (-1) true 2 3 3) :
    r.T + r.T - r.M < r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n) ∨ r.Y -
      (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.d < 2 := by
  normalize_fact b0 5

private theorem fact522 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact523 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact524 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 2 0

end

private theorem directEvenLowFace0 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 g; have f9 := fact9 z
  have f10 := fact10 s; have f11 := fact11 s; have f12 := fact12 s; have f13 := fact13 p
  have f14 := fact14 p; have f15 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenLowFace1 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact17 h
  have f4 := fact5 h; have f5 := fact18 h; have f6 := fact19 g; have f7 := fact20 z
  have f8 := fact21 z; have f9 := fact22 s; have f10 := fact12 s; have f11 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenLowFace2 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact17 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact23 h
  have f9 := fact19 g; have f10 := fact24 z; have f11 := fact25 z; have f12 := fact10 s
  have f13 := fact26 s; have f14 := fact11 s; have f15 := fact12 s; have f16 := fact14 p
  have f17 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenLowFace3 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (z : Outside true r 1 false 0 4 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact28 h; have f5 := fact29 z; have f6 := fact11 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace4 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact30 g
  have f4 := fact31 z; have f5 := fact14 p; have f6 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace5 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact17 h
  have f4 := fact5 h; have f5 := fact18 h; have f6 := fact32 h; have f7 := fact33 g
  have f8 := fact20 z; have f9 := fact26 s; have f10 := fact22 s; have f11 := fact12 s
  have f12 := fact34 p; have f13 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenLowFace6 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact17 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact18 h; have f7 := fact30 g
  have f8 := fact33 g; have f9 := fact26 s; have f10 := fact22 s; have f11 := fact12 s
  have f12 := fact34 p; have f13 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenLowFace7 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact9 z
  have f9 := fact10 s; have f10 := fact11 s; have f11 := fact12 s; have f12 := fact13 p
  have f13 := fact14 p; have f14 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenLowFace8 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact27 h
  have f4 := fact17 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact28 h
  have f8 := fact18 h; have f9 := fact32 h; have f10 := fact35 h; have f11 := fact23 h
  have f12 := fact36 g; have f13 := fact37 g; have f14 := fact20 z; have f15 := fact21 z
  have f16 := fact38 s; have f17 := fact26 s; have f18 := fact22 s; have f19 := fact12 s
  have f20 := fact34 p; have f21 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenLowFace9 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact17 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact32 h
  have f9 := fact23 h; have f10 := fact36 g; have f11 := fact24 z; have f12 := fact25 z
  have f13 := fact10 s; have f14 := fact26 s; have f15 := fact11 s; have f16 := fact12 s
  have f17 := fact13 p; have f18 := fact39 p; have f19 := fact40 p; have f20 := fact41 p
  have f21 := fact34 p; have f22 := fact14 p; have f23 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directEvenLowFace10 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact28 h; have f5 := fact42 g; have f6 := fact29 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace11 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (g : Outside true r 1 false 0 3 3) : False := by
  have f0 := fact1 h; have f1 := fact27 h; have f2 := fact5 h; have f3 := fact6 h
  have f4 := fact28 h; have f5 := fact43 g; have f6 := fact11 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace12 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact1 h; have f1 := fact27 h; have f2 := fact5 h; have f3 := fact6 h
  have f4 := fact28 h; have f5 := fact43 g; have f6 := fact44 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace13 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact28 h; have f5 := fact11 s; have f6 := fact45 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace14 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact17 h; have f3 := fact5 h
  have f4 := fact28 h; have f5 := fact8 g; have f6 := fact20 z; have f7 := fact11 s
  have f8 := fact45 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenLowFace15 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact28 h; have f5 := fact44 z; have f6 := fact45 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace16 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact30 g
  have f4 := fact31 z; have f5 := fact45 p; have f6 := fact46 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace17 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact28 h; have f5 := fact42 g; have f6 := fact45 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame true r 1 false 0) :
    AltParentSharedFrame.Cover (fun i => (shape true r 1 i).contains r false 0) := by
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
    · exact directEvenLowFace0 h s p g z
    · exact directEvenLowFace1 h s p g z
    · exact directEvenLowFace2 h s p g z
    · exact directEvenLowFace3 h s z
    · exact directEvenLowFace4 h p g z
    · exact directEvenLowFace5 h s p g z
    · exact directEvenLowFace6 h s p g
    · exact directEvenLowFace3 h s z
    · exact directEvenLowFace7 h s p z
    · exact directEvenLowFace8 h s p g z
    · exact directEvenLowFace9 h s p g z
    · exact directEvenLowFace10 h g z
    · exact directEvenLowFace11 h s g
    · exact directEvenLowFace11 h s g
    · exact directEvenLowFace12 h g z
    · exact directEvenLowFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenLowFace13 h s p
    · exact directEvenLowFace14 h s p g z
    · exact directEvenLowFace15 h p z
    · exact directEvenLowFace3 h s z
    · exact directEvenLowFace16 h p g z
    · exact directEvenLowFace13 h s p
    · exact directEvenLowFace15 h p z
    · exact directEvenLowFace3 h s z
    · exact directEvenLowFace17 h p g
    · exact directEvenLowFace17 h p g
    · exact directEvenLowFace15 h p z
    · exact directEvenLowFace10 h g z
    · exact directEvenLowFace13 h s p
    · exact directEvenLowFace13 h s p
    · exact directEvenLowFace15 h p z
    · exact directEvenLowFace3 h s z

private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact47 h; have f1 := fact48 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact54 z
  have f8 := fact55 s; have f9 := fact56 s; have f10 := fact57 s; have f11 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 0)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact47 h; have f1 := fact59 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact60 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact61 h
  have f8 := fact62 g; have f9 := fact63 z; have f10 := fact64 z; have f11 := fact57 s
  have f12 := fact58 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenMiddleFace2 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 0)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact61 h; have f7 := fact65 h
  have f8 := fact66 h; have f9 := fact67 g; have f10 := fact62 g; have f11 := fact68 z
  have f12 := fact69 z; have f13 := fact55 s; have f14 := fact70 s; have f15 := fact56 s
  have f16 := fact71 s; have f17 := fact57 s; have f18 := fact58 p; have f19 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (z : Outside true r 1 false 1 4 3) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact60 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact73 z
  have f8 := fact56 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenMiddleFace4 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact60 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact74 g
  have f8 := fact75 z; have f9 := fact58 p; have f10 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact48 h; have f1 := fact59 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact60 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact61 h
  have f8 := fact76 g; have f9 := fact63 z; have f10 := fact57 s; have f11 := fact77 p
  have f12 := fact58 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1) : False := by
  have f0 := fact48 h; have f1 := fact59 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact60 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact61 h
  have f8 := fact74 g; have f9 := fact76 g; have f10 := fact57 s; have f11 := fact77 p
  have f12 := fact58 p; have f13 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact47 h; have f1 := fact48 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact61 h
  have f8 := fact54 z; have f9 := fact55 s; have f10 := fact56 s; have f11 := fact71 s
  have f12 := fact57 s; have f13 := fact78 p; have f14 := fact58 p; have f15 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenMiddleFace8 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact48 h; have f1 := fact59 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact60 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact61 h
  have f8 := fact79 h; have f9 := fact66 h; have f10 := fact80 g; have f11 := fact81 g
  have f12 := fact63 z; have f13 := fact64 z; have f14 := fact82 s; have f15 := fact57 s
  have f16 := fact77 p; have f17 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenMiddleFace9 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact61 h; have f7 := fact66 h
  have f8 := fact80 g; have f9 := fact68 z; have f10 := fact69 z; have f11 := fact55 s
  have f12 := fact56 s; have f13 := fact71 s; have f14 := fact57 s; have f15 := fact78 p
  have f16 := fact77 p; have f17 := fact58 p; have f18 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenMiddleFace10 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 3) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact60 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact83 g
  have f8 := fact73 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenMiddleFace11 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (g : Outside true r 1 false 1 3 3) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact61 h; have f6 := fact84 g; have f7 := fact56 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace12 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Outside true r 1 false 1 3 3)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact61 h; have f6 := fact84 g; have f7 := fact85 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace13 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact60 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact56 s; have f7 := fact86 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace14 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 2)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact60 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact85 z; have f7 := fact86 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace15 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 2) : False := by
  have f0 := fact47 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact60 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact83 g; have f7 := fact86 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame true r 1 false 1) :
    AltParentSharedFrame.Cover (fun i => (shape true r 1 i).contains r false 1) := by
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
    · exact directEvenMiddleFace0 h s p z
    · exact directEvenMiddleFace1 h s p g z
    · exact directEvenMiddleFace2 h s p g z
    · exact directEvenMiddleFace3 h s z
    · exact directEvenMiddleFace4 h p g z
    · exact directEvenMiddleFace5 h s p g z
    · exact directEvenMiddleFace6 h s p g
    · exact directEvenMiddleFace3 h s z
    · exact directEvenMiddleFace7 h s p z
    · exact directEvenMiddleFace8 h s p g z
    · exact directEvenMiddleFace9 h s p g z
    · exact directEvenMiddleFace10 h g z
    · exact directEvenMiddleFace11 h s g
    · exact directEvenMiddleFace11 h s g
    · exact directEvenMiddleFace12 h g z
    · exact directEvenMiddleFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace14 h p z
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace14 h p z
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace15 h p g
    · exact directEvenMiddleFace15 h p g
    · exact directEvenMiddleFace14 h p z
    · exact directEvenMiddleFace15 h p g
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace13 h s p
    · exact directEvenMiddleFace14 h p z
    · exact directEvenMiddleFace13 h s p

private theorem directEvenHighFace0 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact87 h; have f1 := fact88 h; have f2 := fact89 h; have f3 := fact90 h
  have f4 := fact91 h; have f5 := fact92 h; have f6 := fact93 h; have f7 := fact94 z
  have f8 := fact95 s; have f9 := fact96 s; have f10 := fact97 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenHighFace1 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 0)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact98 h; have f1 := fact88 h; have f2 := fact89 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact99 h; have f6 := fact100 g; have f7 := fact101 z
  have f8 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenHighFace2 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 0)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact87 h; have f1 := fact88 h; have f2 := fact89 h; have f3 := fact90 h
  have f4 := fact91 h; have f5 := fact92 h; have f6 := fact99 h; have f7 := fact93 h
  have f8 := fact103 h; have f9 := fact100 g; have f10 := fact104 z; have f11 := fact105 z
  have f12 := fact106 z; have f13 := fact95 s; have f14 := fact107 s; have f15 := fact97 s
  have f16 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directEvenHighFace3 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (z : Outside true r 1 false 2 4 3) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact108 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact109 z; have f6 := fact96 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace4 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact108 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact110 g; have f6 := fact111 z; have f7 := fact102 p
  have f8 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenHighFace5 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1) : False := by
  have f0 := fact88 h; have f1 := fact90 h; have f2 := fact91 h; have f3 := fact99 h
  have f4 := fact93 h; have f5 := fact113 h; have f6 := fact110 g; have f7 := fact114 g
  have f8 := fact115 s; have f9 := fact97 s; have f10 := fact116 p; have f11 := fact102 p
  have f12 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenHighFace6 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1) : False := by
  have f0 := fact88 h; have f1 := fact90 h; have f2 := fact117 h; have f3 := fact91 h
  have f4 := fact99 h; have f5 := fact93 h; have f6 := fact113 h; have f7 := fact110 g
  have f8 := fact114 g; have f9 := fact97 s; have f10 := fact116 p; have f11 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenHighFace7 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact87 h; have f1 := fact88 h; have f2 := fact89 h; have f3 := fact90 h
  have f4 := fact91 h; have f5 := fact92 h; have f6 := fact93 h; have f7 := fact118 g
  have f8 := fact94 z; have f9 := fact95 s; have f10 := fact97 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenHighFace8 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact87 h; have f1 := fact88 h; have f2 := fact89 h; have f3 := fact108 h
  have f4 := fact90 h; have f5 := fact91 h; have f6 := fact92 h; have f7 := fact99 h
  have f8 := fact93 h; have f9 := fact113 h; have f10 := fact119 h; have f11 := fact103 h
  have f12 := fact120 g; have f13 := fact121 g; have f14 := fact101 z; have f15 := fact122 s
  have f16 := fact96 s; have f17 := fact115 s; have f18 := fact97 s; have f19 := fact116 p
  have f20 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenHighFace9 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact87 h; have f1 := fact90 h; have f2 := fact91 h; have f3 := fact93 h
  have f4 := fact103 h; have f5 := fact120 g; have f6 := fact105 z; have f7 := fact106 z
  have f8 := fact116 p; have f9 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directEvenHighFace10 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 3) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact108 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact118 g; have f6 := fact109 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace11 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (g : Outside true r 1 false 2 3 3) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact99 h; have f5 := fact123 g; have f6 := fact96 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace12 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Outside true r 1 false 2 3 3)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact99 h; have f5 := fact123 g; have f6 := fact104 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace13 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact108 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact96 s; have f6 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace14 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact108 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact104 z; have f6 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace15 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact108 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact110 g; have f6 := fact111 z; have f7 := fact124 p
  have f8 := fact125 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenHighFace16 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 2) : False := by
  have f0 := fact88 h; have f1 := fact89 h; have f2 := fact108 h; have f3 := fact91 h
  have f4 := fact92 h; have f5 := fact118 g; have f6 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame true r 1 false 2) :
    AltParentSharedFrame.Cover (fun i => (shape true r 1 i).contains r false 2) := by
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
    · exact directEvenHighFace0 h s z
    · exact directEvenHighFace1 h p g z
    · exact directEvenHighFace2 h s p g z
    · exact directEvenHighFace3 h s z
    · exact directEvenHighFace4 h p g z
    · exact directEvenHighFace5 h s p g
    · exact directEvenHighFace6 h s p g
    · exact directEvenHighFace3 h s z
    · exact directEvenHighFace7 h s g z
    · exact directEvenHighFace8 h s p g z
    · exact directEvenHighFace9 h p g z
    · exact directEvenHighFace10 h g z
    · exact directEvenHighFace11 h s g
    · exact directEvenHighFace11 h s g
    · exact directEvenHighFace12 h g z
    · exact directEvenHighFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenHighFace13 h s p
    · exact directEvenHighFace13 h s p
    · exact directEvenHighFace14 h p z
    · exact directEvenHighFace3 h s z
    · exact directEvenHighFace15 h p g z
    · exact directEvenHighFace13 h s p
    · exact directEvenHighFace14 h p z
    · exact directEvenHighFace3 h s z
    · exact directEvenHighFace16 h p g
    · exact directEvenHighFace16 h p g
    · exact directEvenHighFace14 h p z
    · exact directEvenHighFace10 h g z
    · exact directEvenHighFace13 h s p
    · exact directEvenHighFace13 h s p
    · exact directEvenHighFace14 h p z
    · exact directEvenHighFace3 h s z

private theorem directOddLowFace0 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact126 h; have f1 := fact127 h; have f2 := fact128 h; have f3 := fact129 h
  have f4 := fact130 h; have f5 := fact131 g; have f6 := fact132 z; have f7 := fact133 s
  have f8 := fact134 s; have f9 := fact135 s; have f10 := fact136 s; have f11 := fact137 s
  have f12 := fact138 p; have f13 := fact139 p; have f14 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddLowFace1 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact141 h; have f1 := fact142 h; have f2 := fact143 h; have f3 := fact129 h
  have f4 := fact144 g; have f5 := fact145 z; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace2 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact128 h; have f6 := fact129 h; have f7 := fact147 h
  have f8 := fact148 h; have f9 := fact131 g; have f10 := fact144 g; have f11 := fact149 z
  have f12 := fact150 z; have f13 := fact133 s; have f14 := fact151 s; have f15 := fact137 s
  have f16 := fact138 p; have f17 := fact139 p; have f18 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddLowFace3 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (z : Outside true r 1 true 0 4 3) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact143 h
  have f4 := fact129 h; have f5 := fact152 z; have f6 := fact136 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace4 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 0) : False := by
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

private theorem directOddLowFace5 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact126 h; have f1 := fact127 h; have f2 := fact129 h; have f3 := fact153 g
  have f4 := fact145 z; have f5 := fact154 s; have f6 := fact137 s; have f7 := fact155 s
  have f8 := fact156 p; have f9 := fact157 p; have f10 := fact158 p; have f11 := fact159 p
  have f12 := fact160 p; have f13 := fact139 p; have f14 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddLowFace6 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact126 h; have f1 := fact161 h; have f2 := fact127 h; have f3 := fact162 h
  have f4 := fact128 h; have f5 := fact129 h; have f6 := fact163 g; have f7 := fact153 g
  have f8 := fact164 z; have f9 := fact151 s; have f10 := fact137 s; have f11 := fact155 s
  have f12 := fact138 p; have f13 := fact159 p; have f14 := fact160 p; have f15 := fact139 p
  have f16 := fact140 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddLowFace7 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact126 h; have f1 := fact127 h; have f2 := fact142 h; have f3 := fact128 h
  have f4 := fact129 h; have f5 := fact130 h; have f6 := fact165 g; have f7 := fact132 z
  have f8 := fact135 s; have f9 := fact154 s; have f10 := fact137 s; have f11 := fact156 p
  have f12 := fact139 p; have f13 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddLowFace8 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact143 h
  have f4 := fact129 h; have f5 := fact148 h; have f6 := fact166 g; have f7 := fact167 g
  have f8 := fact145 z; have f9 := fact168 s; have f10 := fact154 s; have f11 := fact156 p
  have f12 := fact139 p; have f13 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddLowFace9 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact126 h; have f1 := fact127 h; have f2 := fact128 h; have f3 := fact129 h
  have f4 := fact148 h; have f5 := fact166 g; have f6 := fact167 g; have f7 := fact164 z
  have f8 := fact149 z; have f9 := fact135 s; have f10 := fact137 s; have f11 := fact139 p
  have f12 := fact140 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLowFace10 {r : Register}
    (h : Frame true r 1 true 0)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 3) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact143 h
  have f4 := fact129 h; have f5 := fact165 g; have f6 := fact152 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace11 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (g : Outside true r 1 true 0 3 3) : False := by
  have f0 := fact146 h; have f1 := fact127 h; have f2 := fact143 h; have f3 := fact128 h
  have f4 := fact129 h; have f5 := fact169 g; have f6 := fact136 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace12 {r : Register}
    (h : Frame true r 1 true 0)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact146 h; have f1 := fact127 h; have f2 := fact143 h; have f3 := fact128 h
  have f4 := fact129 h; have f5 := fact169 g; have f6 := fact164 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace13 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact143 h
  have f4 := fact129 h; have f5 := fact136 s; have f6 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace14 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact143 h
  have f4 := fact129 h; have f5 := fact164 z; have f6 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace15 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact143 h
  have f4 := fact129 h; have f5 := fact163 g; have f6 := fact171 z; have f7 := fact170 p
  have f8 := fact172 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace16 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 2) : False := by
  have f0 := fact146 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact143 h
  have f4 := fact129 h; have f5 := fact165 g; have f6 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame true r 1 true 0) :
    AltParentSharedFrame.Cover (fun i => (shape true r 1 i).contains r true 0) := by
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
    · exact directOddLowFace0 h s p g z
    · exact directOddLowFace1 h p g z
    · exact directOddLowFace2 h s p g z
    · exact directOddLowFace3 h s z
    · exact directOddLowFace4 h s p g z
    · exact directOddLowFace5 h s p g z
    · exact directOddLowFace6 h s p g z
    · exact directOddLowFace3 h s z
    · exact directOddLowFace7 h s p g z
    · exact directOddLowFace8 h s p g z
    · exact directOddLowFace9 h s p g z
    · exact directOddLowFace10 h g z
    · exact directOddLowFace11 h s g
    · exact directOddLowFace11 h s g
    · exact directOddLowFace12 h g z
    · exact directOddLowFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddLowFace13 h s p
    · exact directOddLowFace13 h s p
    · exact directOddLowFace14 h p z
    · exact directOddLowFace3 h s z
    · exact directOddLowFace15 h p g z
    · exact directOddLowFace13 h s p
    · exact directOddLowFace14 h p z
    · exact directOddLowFace3 h s z
    · exact directOddLowFace16 h p g
    · exact directOddLowFace16 h p g
    · exact directOddLowFace14 h p z
    · exact directOddLowFace10 h g z
    · exact directOddLowFace13 h s p
    · exact directOddLowFace13 h s p
    · exact directOddLowFace14 h p z
    · exact directOddLowFace3 h s z

private theorem directOddMiddleFace0 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact179 h; have f7 := fact180 h
  have f8 := fact181 h; have f9 := fact182 h; have f10 := fact183 g; have f11 := fact184 z
  have f12 := fact185 s; have f13 := fact186 s; have f14 := fact187 s; have f15 := fact188 s
  have f16 := fact189 s; have f17 := fact190 p; have f18 := fact191 p; have f19 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddMiddleFace1 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact174 h; have f1 := fact176 h; have f2 := fact177 h; have f3 := fact178 h
  have f4 := fact193 g; have f5 := fact194 z; have f6 := fact195 z; have f7 := fact196 s
  have f8 := fact189 s; have f9 := fact197 s; have f10 := fact191 p; have f11 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddMiddleFace2 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact178 h; have f5 := fact179 h; have f6 := fact180 h; have f7 := fact198 h
  have f8 := fact199 h; have f9 := fact183 g; have f10 := fact193 g; have f11 := fact200 z
  have f12 := fact201 z; have f13 := fact202 z; have f14 := fact196 s; have f15 := fact185 s
  have f16 := fact186 s; have f17 := fact187 s; have f18 := fact203 s; have f19 := fact189 s
  have f20 := fact190 p; have f21 := fact191 p; have f22 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directOddMiddleFace3 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (z : Outside true r 1 true 1 4 3) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact179 h; have f7 := fact204 z
  have f8 := fact188 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddMiddleFace4 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact179 h; have f7 := fact205 g
  have f8 := fact206 z; have f9 := fact191 p; have f10 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddMiddleFace5 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact174 h; have f1 := fact176 h; have f2 := fact177 h; have f3 := fact178 h
  have f4 := fact207 g; have f5 := fact194 z; have f6 := fact196 s; have f7 := fact203 s
  have f8 := fact189 s; have f9 := fact197 s; have f10 := fact208 p; have f11 := fact191 p
  have f12 := fact192 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddMiddleFace6 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact179 h; have f7 := fact180 h
  have f8 := fact181 h; have f9 := fact205 g; have f10 := fact207 g; have f11 := fact196 s
  have f12 := fact203 s; have f13 := fact197 s; have f14 := fact209 p; have f15 := fact208 p
  have f16 := fact191 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddMiddleFace7 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact174 h; have f1 := fact176 h; have f2 := fact177 h; have f3 := fact178 h
  have f4 := fact180 h; have f5 := fact181 h; have f6 := fact182 h; have f7 := fact210 g
  have f8 := fact184 z; have f9 := fact187 s; have f10 := fact189 s; have f11 := fact191 p
  have f12 := fact192 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddMiddleFace8 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact179 h; have f7 := fact199 h
  have f8 := fact211 g; have f9 := fact212 g; have f10 := fact194 z; have f11 := fact196 s
  have f12 := fact189 s; have f13 := fact197 s; have f14 := fact191 p; have f15 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace9 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact174 h; have f1 := fact176 h; have f2 := fact177 h; have f3 := fact178 h
  have f4 := fact180 h; have f5 := fact181 h; have f6 := fact199 h; have f7 := fact211 g
  have f8 := fact212 g; have f9 := fact200 z; have f10 := fact201 z; have f11 := fact187 s
  have f12 := fact189 s; have f13 := fact191 p; have f14 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddMiddleFace10 {r : Register}
    (h : Frame true r 1 true 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 3) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 h; have f6 := fact179 h; have f7 := fact210 g
  have f8 := fact204 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddMiddleFace11 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (g : Outside true r 1 true 1 3 3) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact178 h
  have f4 := fact179 h; have f5 := fact180 h; have f6 := fact213 g; have f7 := fact188 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace12 {r : Register}
    (h : Frame true r 1 true 1)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact178 h
  have f4 := fact179 h; have f5 := fact180 h; have f6 := fact213 g; have f7 := fact200 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace13 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact178 h; have f5 := fact179 h; have f6 := fact188 s; have f7 := fact214 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace14 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 2)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact178 h; have f5 := fact179 h; have f6 := fact200 z; have f7 := fact214 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace15 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 2) : False := by
  have f0 := fact173 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact178 h; have f5 := fact179 h; have f6 := fact210 g; have f7 := fact214 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame true r 1 true 1) :
    AltParentSharedFrame.Cover (fun i => (shape true r 1 i).contains r true 1) := by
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
    · exact directOddMiddleFace0 h s p g z
    · exact directOddMiddleFace1 h s p g z
    · exact directOddMiddleFace2 h s p g z
    · exact directOddMiddleFace3 h s z
    · exact directOddMiddleFace4 h p g z
    · exact directOddMiddleFace5 h s p g z
    · exact directOddMiddleFace6 h s p g
    · exact directOddMiddleFace3 h s z
    · exact directOddMiddleFace7 h s p g z
    · exact directOddMiddleFace8 h s p g z
    · exact directOddMiddleFace9 h s p g z
    · exact directOddMiddleFace10 h g z
    · exact directOddMiddleFace11 h s g
    · exact directOddMiddleFace11 h s g
    · exact directOddMiddleFace12 h g z
    · exact directOddMiddleFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace14 h p z
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace14 h p z
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace15 h p g
    · exact directOddMiddleFace15 h p g
    · exact directOddMiddleFace14 h p z
    · exact directOddMiddleFace15 h p g
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace13 h s p
    · exact directOddMiddleFace14 h p z
    · exact directOddMiddleFace13 h s p

private theorem directOddHighFace0 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact215 h; have f1 := fact216 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact219 h; have f5 := fact220 h; have f6 := fact221 g; have f7 := fact222 z
  have f8 := fact223 s; have f9 := fact224 s; have f10 := fact225 s; have f11 := fact226 s
  have f12 := fact227 s; have f13 := fact228 p; have f14 := fact229 p; have f15 := fact230 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddHighFace1 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact215 h; have f1 := fact216 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact231 g; have f5 := fact232 z; have f6 := fact226 s; have f7 := fact229 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddHighFace2 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact215 h; have f1 := fact233 h; have f2 := fact218 h; have f3 := fact234 h
  have f4 := fact235 h; have f5 := fact231 g; have f6 := fact236 z; have f7 := fact237 z
  have f8 := fact226 s; have f9 := fact238 p; have f10 := fact229 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddHighFace3 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (z : Outside true r 1 true 2 4 3) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact240 h; have f5 := fact241 z; have f6 := fact226 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace4 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact216 h; have f1 := fact217 h; have f2 := fact218 h; have f3 := fact242 g
  have f4 := fact243 z; have f5 := fact226 s; have f6 := fact229 p; have f7 := fact230 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddHighFace5 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1) : False := by
  have f0 := fact215 h; have f1 := fact216 h; have f2 := fact233 h; have f3 := fact218 h
  have f4 := fact219 h; have f5 := fact234 h; have f6 := fact244 h; have f7 := fact242 g
  have f8 := fact245 g; have f9 := fact246 s; have f10 := fact247 s; have f11 := fact228 p
  have f12 := fact238 p; have f13 := fact248 p; have f14 := fact229 p; have f15 := fact230 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddHighFace6 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact215 h; have f1 := fact216 h; have f2 := fact217 h; have f3 := fact233 h
  have f4 := fact218 h; have f5 := fact234 h; have f6 := fact244 h; have f7 := fact242 g
  have f8 := fact245 g; have f9 := fact249 z; have f10 := fact250 s; have f11 := fact251 s
  have f12 := fact252 s; have f13 := fact248 p; have f14 := fact229 p; have f15 := fact230 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddHighFace7 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact215 h; have f1 := fact216 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact219 h; have f5 := fact220 h; have f6 := fact253 g; have f7 := fact222 z
  have f8 := fact225 s; have f9 := fact226 s; have f10 := fact229 p; have f11 := fact230 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddHighFace8 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact240 h; have f5 := fact219 h; have f6 := fact254 h; have f7 := fact235 h
  have f8 := fact255 g; have f9 := fact256 g; have f10 := fact257 z; have f11 := fact258 s
  have f12 := fact226 s; have f13 := fact238 p; have f14 := fact229 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddHighFace9 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact216 h; have f1 := fact233 h; have f2 := fact218 h; have f3 := fact219 h
  have f4 := fact234 h; have f5 := fact235 h; have f6 := fact255 g; have f7 := fact236 z
  have f8 := fact237 z; have f9 := fact226 s; have f10 := fact247 s; have f11 := fact228 p
  have f12 := fact238 p; have f13 := fact248 p; have f14 := fact229 p; have f15 := fact230 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddHighFace10 {r : Register}
    (h : Frame true r 1 true 2)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 3) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact240 h; have f5 := fact253 g; have f6 := fact241 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace11 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (g : Outside true r 1 true 2 3 3) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact218 h; have f3 := fact240 h
  have f4 := fact219 h; have f5 := fact259 g; have f6 := fact226 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace12 {r : Register}
    (h : Frame true r 1 true 2)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact218 h; have f3 := fact240 h
  have f4 := fact219 h; have f5 := fact259 g; have f6 := fact249 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace13 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact240 h; have f5 := fact226 s; have f6 := fact260 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace14 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact240 h; have f5 := fact249 z; have f6 := fact260 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace15 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact240 h; have f5 := fact242 g; have f6 := fact243 z; have f7 := fact260 p
  have f8 := fact261 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddHighFace16 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 2) : False := by
  have f0 := fact216 h; have f1 := fact239 h; have f2 := fact217 h; have f3 := fact218 h
  have f4 := fact240 h; have f5 := fact253 g; have f6 := fact260 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame true r 1 true 2) :
    AltParentSharedFrame.Cover (fun i => (shape true r 1 i).contains r true 2) := by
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
    · exact directOddHighFace0 h s p g z
    · exact directOddHighFace1 h s p g z
    · exact directOddHighFace2 h s p g z
    · exact directOddHighFace3 h s z
    · exact directOddHighFace4 h s p g z
    · exact directOddHighFace5 h s p g
    · exact directOddHighFace6 h s p g z
    · exact directOddHighFace3 h s z
    · exact directOddHighFace7 h s p g z
    · exact directOddHighFace8 h s p g z
    · exact directOddHighFace9 h s p g z
    · exact directOddHighFace10 h g z
    · exact directOddHighFace11 h s g
    · exact directOddHighFace11 h s g
    · exact directOddHighFace12 h g z
    · exact directOddHighFace3 h s z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddHighFace13 h s p
    · exact directOddHighFace13 h s p
    · exact directOddHighFace14 h p z
    · exact directOddHighFace3 h s z
    · exact directOddHighFace15 h p g z
    · exact directOddHighFace13 h s p
    · exact directOddHighFace14 h p z
    · exact directOddHighFace3 h s z
    · exact directOddHighFace16 h p g
    · exact directOddHighFace16 h p g
    · exact directOddHighFace14 h p z
    · exact directOddHighFace10 h g z
    · exact directOddHighFace13 h s p
    · exact directOddHighFace13 h s p
    · exact directOddHighFace14 h p z
    · exact directOddHighFace3 h s z

private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact262 h; have f1 := fact263 h; have f2 := fact264 h; have f3 := fact265 h
  have f4 := fact266 h; have f5 := fact267 h; have f6 := fact268 g; have f7 := fact269 z
  have f8 := fact270 s; have f9 := fact271 s; have f10 := fact272 s; have f11 := fact273 p
  have f12 := fact274 p; have f13 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact276 h; have f1 := fact262 h; have f2 := fact277 h; have f3 := fact264 h
  have f4 := fact278 h; have f5 := fact265 h; have f6 := fact266 h; have f7 := fact279 g
  have f8 := fact280 z; have f9 := fact281 z; have f10 := fact282 s; have f11 := fact272 s
  have f12 := fact283 s; have f13 := fact284 p; have f14 := fact274 p; have f15 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenLowFace2 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (z : Outside true r (-1) false 0 4 2) : False := by
  have f0 := fact262 h; have f1 := fact277 h; have f2 := fact285 h; have f3 := fact265 h
  have f4 := fact267 h; have f5 := fact286 z; have f6 := fact271 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact276 h; have f1 := fact262 h; have f2 := fact277 h; have f3 := fact263 h
  have f4 := fact264 h; have f5 := fact278 h; have f6 := fact265 h; have f7 := fact266 h
  have f8 := fact267 h; have f9 := fact287 h; have f10 := fact288 h; have f11 := fact268 g
  have f12 := fact279 g; have f13 := fact289 z; have f14 := fact290 z; have f15 := fact270 s
  have f16 := fact271 s; have f17 := fact272 s; have f18 := fact273 p; have f19 := fact274 p
  have f20 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseEvenLowFace4 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact276 h; have f1 := fact277 h; have f2 := fact265 h; have f3 := fact267 h
  have f4 := fact291 g; have f5 := fact292 z; have f6 := fact274 p; have f7 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact276 h; have f1 := fact262 h; have f2 := fact277 h; have f3 := fact264 h
  have f4 := fact278 h; have f5 := fact265 h; have f6 := fact266 h; have f7 := fact293 g
  have f8 := fact280 z; have f9 := fact282 s; have f10 := fact272 s; have f11 := fact283 s
  have f12 := fact284 p; have f13 := fact294 p; have f14 := fact295 p; have f15 := fact274 p
  have f16 := fact275 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1) : False := by
  have f0 := fact276 h; have f1 := fact262 h; have f2 := fact277 h; have f3 := fact264 h
  have f4 := fact278 h; have f5 := fact265 h; have f6 := fact266 h; have f7 := fact296 h
  have f8 := fact291 g; have f9 := fact293 g; have f10 := fact297 s; have f11 := fact272 s
  have f12 := fact283 s; have f13 := fact295 p; have f14 := fact274 p; have f15 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (g : Outside true r (-1) false 0 3 2) : False := by
  have f0 := fact262 h; have f1 := fact285 h; have f2 := fact265 h; have f3 := fact266 h
  have f4 := fact267 h; have f5 := fact298 g; have f6 := fact271 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace8 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact262 h; have f1 := fact285 h; have f2 := fact265 h; have f3 := fact266 h
  have f4 := fact267 h; have f5 := fact298 g; have f6 := fact299 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace9 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact262 h; have f1 := fact277 h; have f2 := fact263 h; have f3 := fact264 h
  have f4 := fact265 h; have f5 := fact266 h; have f6 := fact267 h; have f7 := fact269 z
  have f8 := fact270 s; have f9 := fact271 s; have f10 := fact272 s; have f11 := fact273 p
  have f12 := fact274 p; have f13 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenLowFace10 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact276 h; have f1 := fact262 h; have f2 := fact277 h; have f3 := fact264 h
  have f4 := fact278 h; have f5 := fact265 h; have f6 := fact288 h; have f7 := fact300 g
  have f8 := fact301 g; have f9 := fact280 z; have f10 := fact281 z; have f11 := fact302 s
  have f12 := fact303 s; have f13 := fact272 s; have f14 := fact283 s; have f15 := fact274 p
  have f16 := fact275 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenLowFace11 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 2) : False := by
  have f0 := fact262 h; have f1 := fact277 h; have f2 := fact285 h; have f3 := fact265 h
  have f4 := fact267 h; have f5 := fact304 g; have f6 := fact286 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace12 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact277 h; have f1 := fact263 h; have f2 := fact264 h; have f3 := fact266 h
  have f4 := fact267 h; have f5 := fact288 h; have f6 := fact300 g; have f7 := fact301 g
  have f8 := fact289 z; have f9 := fact270 s; have f10 := fact271 s; have f11 := fact272 s
  have f12 := fact273 p; have f13 := fact274 p; have f14 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenLowFace13 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2) : False := by
  have f0 := fact262 h; have f1 := fact277 h; have f2 := fact285 h; have f3 := fact265 h
  have f4 := fact267 h; have f5 := fact271 s; have f6 := fact305 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace14 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact276 h; have f1 := fact277 h; have f2 := fact265 h; have f3 := fact267 h
  have f4 := fact268 g; have f5 := fact280 z; have f6 := fact271 s; have f7 := fact305 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLowFace15 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact262 h; have f1 := fact277 h; have f2 := fact285 h; have f3 := fact265 h
  have f4 := fact267 h; have f5 := fact299 z; have f6 := fact305 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace16 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact276 h; have f1 := fact277 h; have f2 := fact265 h; have f3 := fact267 h
  have f4 := fact291 g; have f5 := fact292 z; have f6 := fact306 p; have f7 := fact305 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLowFace17 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 3) : False := by
  have f0 := fact262 h; have f1 := fact277 h; have f2 := fact285 h; have f3 := fact265 h
  have f4 := fact267 h; have f5 := fact304 g; have f6 := fact305 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame true r (-1) false 0) :
    AltParentSharedFrame.Cover (fun i => (shape true r (-1) i).contains r false 0) := by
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
    · exact reverseEvenLowFace0 h s p g z
    · exact reverseEvenLowFace1 h s p g z
    · exact reverseEvenLowFace2 h s z
    · exact reverseEvenLowFace3 h s p g z
    · exact reverseEvenLowFace4 h p g z
    · exact reverseEvenLowFace5 h s p g z
    · exact reverseEvenLowFace2 h s z
    · exact reverseEvenLowFace6 h s p g
    · exact reverseEvenLowFace7 h s g
    · exact reverseEvenLowFace7 h s g
    · exact reverseEvenLowFace2 h s z
    · exact reverseEvenLowFace8 h g z
    · exact reverseEvenLowFace9 h s p z
    · exact reverseEvenLowFace10 h s p g z
    · exact reverseEvenLowFace11 h g z
    · exact reverseEvenLowFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenLowFace13 h s p
    · exact reverseEvenLowFace14 h s p g z
    · exact reverseEvenLowFace2 h s z
    · exact reverseEvenLowFace15 h p z
    · exact reverseEvenLowFace16 h p g z
    · exact reverseEvenLowFace13 h s p
    · exact reverseEvenLowFace2 h s z
    · exact reverseEvenLowFace15 h p z
    · exact reverseEvenLowFace13 h s p
    · exact reverseEvenLowFace13 h s p
    · exact reverseEvenLowFace2 h s z
    · exact reverseEvenLowFace15 h p z
    · exact reverseEvenLowFace17 h p g
    · exact reverseEvenLowFace17 h p g
    · exact reverseEvenLowFace11 h g z
    · exact reverseEvenLowFace15 h p z

private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact307 h; have f1 := fact308 h; have f2 := fact309 h; have f3 := fact310 h
  have f4 := fact311 h; have f5 := fact312 h; have f6 := fact313 h; have f7 := fact314 h
  have f8 := fact315 h; have f9 := fact316 h; have f10 := fact317 h; have f11 := fact318 g
  have f12 := fact319 z; have f13 := fact320 s; have f14 := fact321 s; have f15 := fact322 s
  have f16 := fact323 s; have f17 := fact324 s; have f18 := fact325 s; have f19 := fact326 p
  have f20 := fact327 p; have f21 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact309 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact314 h; have f5 := fact315 h; have f6 := fact329 g; have f7 := fact330 z
  have f8 := fact331 z; have f9 := fact332 s; have f10 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenMiddleFace2 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (z : Outside true r (-1) false 1 4 2) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact313 h; have f5 := fact314 h; have f6 := fact315 h; have f7 := fact333 z
  have f8 := fact324 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact307 h; have f1 := fact308 h; have f2 := fact309 h; have f3 := fact310 h
  have f4 := fact311 h; have f5 := fact312 h; have f6 := fact313 h; have f7 := fact314 h
  have f8 := fact315 h; have f9 := fact316 h; have f10 := fact334 h; have f11 := fact335 h
  have f12 := fact318 g; have f13 := fact329 g; have f14 := fact336 z; have f15 := fact337 z
  have f16 := fact338 z; have f17 := fact320 s; have f18 := fact321 s; have f19 := fact322 s
  have f20 := fact323 s; have f21 := fact325 s; have f22 := fact326 p; have f23 := fact327 p
  have f24 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact313 h; have f5 := fact314 h; have f6 := fact315 h; have f7 := fact339 g
  have f8 := fact340 z; have f9 := fact341 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact307 h; have f1 := fact308 h; have f2 := fact309 h; have f3 := fact310 h
  have f4 := fact311 h; have f5 := fact312 h; have f6 := fact313 h; have f7 := fact314 h
  have f8 := fact315 h; have f9 := fact342 g; have f10 := fact330 z; have f11 := fact341 s
  have f12 := fact332 s; have f13 := fact343 p; have f14 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 1) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact313 h; have f5 := fact314 h; have f6 := fact315 h; have f7 := fact316 h
  have f8 := fact339 g; have f9 := fact342 g; have f10 := fact332 s; have f11 := fact343 p
  have f12 := fact327 p; have f13 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenMiddleFace7 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (g : Outside true r (-1) false 1 3 2) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact314 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact344 g; have f7 := fact324 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace8 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact314 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact344 g; have f7 := fact336 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace9 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact307 h; have f1 := fact308 h; have f2 := fact309 h; have f3 := fact310 h
  have f4 := fact311 h; have f5 := fact312 h; have f6 := fact314 h; have f7 := fact315 h
  have f8 := fact316 h; have f9 := fact317 h; have f10 := fact335 h; have f11 := fact319 z
  have f12 := fact323 s; have f13 := fact324 s; have f14 := fact325 s; have f15 := fact345 p
  have f16 := fact327 p; have f17 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseEvenMiddleFace10 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact307 h; have f1 := fact308 h; have f2 := fact309 h; have f3 := fact310 h
  have f4 := fact311 h; have f5 := fact312 h; have f6 := fact313 h; have f7 := fact314 h
  have f8 := fact315 h; have f9 := fact335 h; have f10 := fact346 g; have f11 := fact347 g
  have f12 := fact330 z; have f13 := fact331 z; have f14 := fact332 s; have f15 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenMiddleFace11 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 2) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact313 h; have f5 := fact314 h; have f6 := fact315 h; have f7 := fact348 g
  have f8 := fact333 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenMiddleFace12 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact307 h; have f1 := fact309 h; have f2 := fact310 h; have f3 := fact311 h
  have f4 := fact312 h; have f5 := fact313 h; have f6 := fact314 h; have f7 := fact315 h
  have f8 := fact316 h; have f9 := fact335 h; have f10 := fact346 g; have f11 := fact347 g
  have f12 := fact337 z; have f13 := fact323 s; have f14 := fact324 s; have f15 := fact325 s
  have f16 := fact345 p; have f17 := fact327 p; have f18 := fact328 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseEvenMiddleFace13 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact314 h; have f5 := fact315 h; have f6 := fact324 s; have f7 := fact349 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace14 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 2)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact314 h; have f5 := fact315 h; have f6 := fact336 z; have f7 := fact349 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace15 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 3) : False := by
  have f0 := fact307 h; have f1 := fact310 h; have f2 := fact311 h; have f3 := fact312 h
  have f4 := fact314 h; have f5 := fact315 h; have f6 := fact348 g; have f7 := fact349 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame true r (-1) false 1) :
    AltParentSharedFrame.Cover (fun i => (shape true r (-1) i).contains r false 1) := by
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
    · exact reverseEvenMiddleFace0 h s p g z
    · exact reverseEvenMiddleFace1 h s p g z
    · exact reverseEvenMiddleFace2 h s z
    · exact reverseEvenMiddleFace3 h s p g z
    · exact reverseEvenMiddleFace4 h s g z
    · exact reverseEvenMiddleFace5 h s p g z
    · exact reverseEvenMiddleFace2 h s z
    · exact reverseEvenMiddleFace6 h s p g
    · exact reverseEvenMiddleFace7 h s g
    · exact reverseEvenMiddleFace7 h s g
    · exact reverseEvenMiddleFace2 h s z
    · exact reverseEvenMiddleFace8 h g z
    · exact reverseEvenMiddleFace9 h s p z
    · exact reverseEvenMiddleFace10 h s p g z
    · exact reverseEvenMiddleFace11 h g z
    · exact reverseEvenMiddleFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace14 h p z
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace14 h p z
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace13 h s p
    · exact reverseEvenMiddleFace14 h p z
    · exact reverseEvenMiddleFace15 h p g
    · exact reverseEvenMiddleFace15 h p g
    · exact reverseEvenMiddleFace15 h p g
    · exact reverseEvenMiddleFace14 h p z

private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact350 h; have f1 := fact351 h; have f2 := fact352 h; have f3 := fact353 h
  have f4 := fact354 h; have f5 := fact355 h; have f6 := fact356 h; have f7 := fact357 g
  have f8 := fact358 z; have f9 := fact359 s; have f10 := fact360 s; have f11 := fact361 s
  have f12 := fact362 s; have f13 := fact363 p; have f14 := fact364 p; have f15 := fact365 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact366 h; have f1 := fact350 h; have f2 := fact367 h; have f3 := fact351 h
  have f4 := fact352 h; have f5 := fact353 h; have f6 := fact368 h; have f7 := fact369 h
  have f8 := fact354 h; have f9 := fact355 h; have f10 := fact357 g; have f11 := fact370 g
  have f12 := fact371 z; have f13 := fact362 s; have f14 := fact372 s; have f15 := fact373 p
  have f16 := fact364 p; have f17 := fact365 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseEvenHighFace2 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (z : Outside true r (-1) false 2 4 2) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact374 z; have f6 := fact361 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact375 h; have f1 := fact350 h; have f2 := fact367 h; have f3 := fact351 h
  have f4 := fact352 h; have f5 := fact353 h; have f6 := fact369 h; have f7 := fact354 h
  have f8 := fact355 h; have f9 := fact376 h; have f10 := fact377 h; have f11 := fact370 g
  have f12 := fact378 z; have f13 := fact379 z; have f14 := fact360 s; have f15 := fact361 s
  have f16 := fact363 p; have f17 := fact364 p; have f18 := fact365 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact380 g; have f6 := fact381 z; have f7 := fact364 p
  have f8 := fact365 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact350 h; have f1 := fact351 h; have f2 := fact352 h; have f3 := fact353 h
  have f4 := fact354 h; have f5 := fact355 h; have f6 := fact382 g; have f7 := fact371 z
  have f8 := fact359 s; have f9 := fact383 s; have f10 := fact362 s; have f11 := fact372 s
  have f12 := fact363 p; have f13 := fact384 p; have f14 := fact365 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact352 h
  have f4 := fact353 h; have f5 := fact369 h; have f6 := fact354 h; have f7 := fact355 h
  have f8 := fact380 g; have f9 := fact382 g; have f10 := fact372 s; have f11 := fact384 p
  have f12 := fact364 p; have f13 := fact365 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenHighFace7 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (g : Outside true r (-1) false 2 3 2) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact353 h; have f3 := fact369 h
  have f4 := fact354 h; have f5 := fact385 g; have f6 := fact361 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace8 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Outside true r (-1) false 2 3 2)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact353 h; have f3 := fact369 h
  have f4 := fact354 h; have f5 := fact385 g; have f6 := fact386 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace9 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact375 h; have f1 := fact350 h; have f2 := fact351 h; have f3 := fact352 h
  have f4 := fact353 h; have f5 := fact354 h; have f6 := fact355 h; have f7 := fact356 h
  have f8 := fact377 h; have f9 := fact358 z; have f10 := fact359 s; have f11 := fact360 s
  have f12 := fact361 s; have f13 := fact362 s; have f14 := fact363 p; have f15 := fact364 p
  have f16 := fact365 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenHighFace10 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact377 h; have f6 := fact387 g; have f7 := fact388 g
  have f8 := fact371 z; have f9 := fact362 s; have f10 := fact373 p; have f11 := fact364 p
  have f12 := fact365 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenHighFace11 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 2) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact389 g; have f6 := fact374 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace12 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact375 h; have f1 := fact350 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact354 h; have f5 := fact377 h; have f6 := fact387 g; have f7 := fact388 g
  have f8 := fact378 z; have f9 := fact360 s; have f10 := fact361 s; have f11 := fact364 p
  have f12 := fact365 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenHighFace13 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact361 s; have f6 := fact390 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace14 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact386 z; have f6 := fact390 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace15 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact380 g; have f6 := fact381 z; have f7 := fact391 p
  have f8 := fact390 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace16 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 3) : False := by
  have f0 := fact350 h; have f1 := fact367 h; have f2 := fact351 h; have f3 := fact353 h
  have f4 := fact369 h; have f5 := fact389 g; have f6 := fact390 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame true r (-1) false 2) :
    AltParentSharedFrame.Cover (fun i => (shape true r (-1) i).contains r false 2) := by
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
    · exact reverseEvenHighFace0 h s p g z
    · exact reverseEvenHighFace1 h s p g z
    · exact reverseEvenHighFace2 h s z
    · exact reverseEvenHighFace3 h s p g z
    · exact reverseEvenHighFace4 h p g z
    · exact reverseEvenHighFace5 h s p g z
    · exact reverseEvenHighFace2 h s z
    · exact reverseEvenHighFace6 h s p g
    · exact reverseEvenHighFace7 h s g
    · exact reverseEvenHighFace7 h s g
    · exact reverseEvenHighFace2 h s z
    · exact reverseEvenHighFace8 h g z
    · exact reverseEvenHighFace9 h s p z
    · exact reverseEvenHighFace10 h s p g z
    · exact reverseEvenHighFace11 h g z
    · exact reverseEvenHighFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenHighFace13 h s p
    · exact reverseEvenHighFace13 h s p
    · exact reverseEvenHighFace2 h s z
    · exact reverseEvenHighFace14 h p z
    · exact reverseEvenHighFace15 h p g z
    · exact reverseEvenHighFace13 h s p
    · exact reverseEvenHighFace2 h s z
    · exact reverseEvenHighFace14 h p z
    · exact reverseEvenHighFace13 h s p
    · exact reverseEvenHighFace13 h s p
    · exact reverseEvenHighFace2 h s z
    · exact reverseEvenHighFace14 h p z
    · exact reverseEvenHighFace16 h p g
    · exact reverseEvenHighFace16 h p g
    · exact reverseEvenHighFace11 h g z
    · exact reverseEvenHighFace14 h p z

private theorem reverseOddLowFace0 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact392 h; have f1 := fact393 h; have f2 := fact394 h; have f3 := fact395 h
  have f4 := fact396 g; have f5 := fact397 z; have f6 := fact398 s; have f7 := fact399 s
  have f8 := fact400 s; have f9 := fact401 p; have f10 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddLowFace1 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact403 h; have f1 := fact404 h; have f2 := fact392 h; have f3 := fact405 h
  have f4 := fact406 h; have f5 := fact394 h; have f6 := fact395 h; have f7 := fact396 g
  have f8 := fact407 g; have f9 := fact408 z; have f10 := fact400 s; have f11 := fact409 p
  have f12 := fact402 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddLowFace2 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (z : Outside true r (-1) true 0 4 2) : False := by
  have f0 := fact410 h; have f1 := fact411 h; have f2 := fact392 h; have f3 := fact406 h
  have f4 := fact395 h; have f5 := fact412 z; have f6 := fact413 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace3 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact403 h; have f1 := fact392 h; have f2 := fact393 h; have f3 := fact414 h
  have f4 := fact406 h; have f5 := fact394 h; have f6 := fact395 h; have f7 := fact415 h
  have f8 := fact407 g; have f9 := fact416 z; have f10 := fact417 z; have f11 := fact418 z
  have f12 := fact419 s; have f13 := fact413 s; have f14 := fact420 s; have f15 := fact400 s
  have f16 := fact421 s; have f17 := fact422 p; have f18 := fact401 p; have f19 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddLowFace4 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 0) : False := by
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

private theorem reverseOddLowFace5 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact392 h; have f1 := fact393 h; have f2 := fact394 h; have f3 := fact395 h
  have f4 := fact423 h; have f5 := fact424 g; have f6 := fact425 g; have f7 := fact408 z
  have f8 := fact420 s; have f9 := fact400 s; have f10 := fact422 p; have f11 := fact426 p
  have f12 := fact427 p; have f13 := fact401 p; have f14 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddLowFace6 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 1) : False := by
  have f0 := fact392 h; have f1 := fact393 h; have f2 := fact394 h; have f3 := fact395 h
  have f4 := fact423 h; have f5 := fact424 g; have f6 := fact425 g; have f7 := fact420 s
  have f8 := fact427 p; have f9 := fact401 p; have f10 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddLowFace7 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (g : Outside true r (-1) true 0 3 2) : False := by
  have f0 := fact410 h; have f1 := fact392 h; have f2 := fact406 h; have f3 := fact394 h
  have f4 := fact395 h; have f5 := fact428 g; have f6 := fact413 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace8 {r : Register}
    (h : Frame true r (-1) true 0)
    (g : Outside true r (-1) true 0 3 2)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact410 h; have f1 := fact392 h; have f2 := fact406 h; have f3 := fact394 h
  have f4 := fact395 h; have f5 := fact428 g; have f6 := fact416 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace9 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact404 h; have f1 := fact392 h; have f2 := fact393 h; have f3 := fact405 h
  have f4 := fact395 h; have f5 := fact429 g; have f6 := fact397 z; have f7 := fact398 s
  have f8 := fact420 s; have f9 := fact400 s; have f10 := fact421 s; have f11 := fact401 p
  have f12 := fact402 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddLowFace10 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact403 h; have f1 := fact410 h; have f2 := fact411 h; have f3 := fact392 h
  have f4 := fact414 h; have f5 := fact406 h; have f6 := fact394 h; have f7 := fact395 h
  have f8 := fact430 h; have f9 := fact431 h; have f10 := fact415 h; have f11 := fact432 g
  have f12 := fact433 g; have f13 := fact408 z; have f14 := fact434 s; have f15 := fact413 s
  have f16 := fact422 p; have f17 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddLowFace11 {r : Register}
    (h : Frame true r (-1) true 0)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 2) : False := by
  have f0 := fact410 h; have f1 := fact411 h; have f2 := fact392 h; have f3 := fact406 h
  have f4 := fact395 h; have f5 := fact429 g; have f6 := fact412 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace12 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact403 h; have f1 := fact392 h; have f2 := fact393 h; have f3 := fact414 h
  have f4 := fact406 h; have f5 := fact395 h; have f6 := fact415 h; have f7 := fact432 g
  have f8 := fact416 z; have f9 := fact417 z; have f10 := fact418 z; have f11 := fact419 s
  have f12 := fact420 s; have f13 := fact400 s; have f14 := fact421 s; have f15 := fact427 p
  have f16 := fact401 p; have f17 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddLowFace13 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2) : False := by
  have f0 := fact410 h; have f1 := fact411 h; have f2 := fact392 h; have f3 := fact406 h
  have f4 := fact395 h; have f5 := fact413 s; have f6 := fact435 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace14 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact410 h; have f1 := fact411 h; have f2 := fact392 h; have f3 := fact406 h
  have f4 := fact395 h; have f5 := fact416 z; have f6 := fact435 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace15 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact410 h; have f1 := fact411 h; have f2 := fact392 h; have f3 := fact406 h
  have f4 := fact395 h; have f5 := fact424 g; have f6 := fact436 z; have f7 := fact437 p
  have f8 := fact435 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddLowFace16 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 3) : False := by
  have f0 := fact410 h; have f1 := fact411 h; have f2 := fact392 h; have f3 := fact406 h
  have f4 := fact395 h; have f5 := fact429 g; have f6 := fact435 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame true r (-1) true 0) :
    AltParentSharedFrame.Cover (fun i => (shape true r (-1) i).contains r true 0) := by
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
    · exact reverseOddLowFace0 h s p g z
    · exact reverseOddLowFace1 h s p g z
    · exact reverseOddLowFace2 h s z
    · exact reverseOddLowFace3 h s p g z
    · exact reverseOddLowFace4 h s p g z
    · exact reverseOddLowFace5 h s p g z
    · exact reverseOddLowFace2 h s z
    · exact reverseOddLowFace6 h s p g
    · exact reverseOddLowFace7 h s g
    · exact reverseOddLowFace7 h s g
    · exact reverseOddLowFace2 h s z
    · exact reverseOddLowFace8 h g z
    · exact reverseOddLowFace9 h s p g z
    · exact reverseOddLowFace10 h s p g z
    · exact reverseOddLowFace11 h g z
    · exact reverseOddLowFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddLowFace13 h s p
    · exact reverseOddLowFace13 h s p
    · exact reverseOddLowFace2 h s z
    · exact reverseOddLowFace14 h p z
    · exact reverseOddLowFace15 h p g z
    · exact reverseOddLowFace13 h s p
    · exact reverseOddLowFace2 h s z
    · exact reverseOddLowFace14 h p z
    · exact reverseOddLowFace13 h s p
    · exact reverseOddLowFace13 h s p
    · exact reverseOddLowFace2 h s z
    · exact reverseOddLowFace14 h p z
    · exact reverseOddLowFace16 h p g
    · exact reverseOddLowFace16 h p g
    · exact reverseOddLowFace11 h g z
    · exact reverseOddLowFace14 h p z

private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (z : Outside true r (-1) true 1 4 0) : False := by
  have f0 := fact438 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact441 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact444 z; have f7 := fact445 s
  have f8 := fact446 s; have f9 := fact447 s; have f10 := fact448 s; have f11 := fact449 p
  have f12 := fact450 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 0)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact441 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact452 h; have f7 := fact453 g
  have f8 := fact454 z; have f9 := fact455 s; have f10 := fact448 s; have f11 := fact450 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddMiddleFace2 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (z : Outside true r (-1) true 1 4 2) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact441 h; have f5 := fact442 h; have f6 := fact443 h; have f7 := fact457 z
  have f8 := fact458 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 0)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact438 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact441 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact452 h; have f7 := fact459 h
  have f8 := fact453 g; have f9 := fact460 z; have f10 := fact461 z; have f11 := fact445 s
  have f12 := fact446 s; have f13 := fact447 s; have f14 := fact448 s; have f15 := fact462 p
  have f16 := fact449 p; have f17 := fact450 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 0) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact441 h; have f5 := fact442 h; have f6 := fact443 h; have f7 := fact463 g
  have f8 := fact464 z; have f9 := fact449 p; have f10 := fact450 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact441 h; have f5 := fact442 h; have f6 := fact443 h; have f7 := fact452 h
  have f8 := fact465 g; have f9 := fact466 z; have f10 := fact455 s; have f11 := fact448 s
  have f12 := fact462 p; have f13 := fact467 p; have f14 := fact468 p; have f15 := fact450 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact441 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact452 h; have f7 := fact465 g
  have f8 := fact455 s; have f9 := fact448 s; have f10 := fact468 p; have f11 := fact450 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (g : Outside true r (-1) true 1 3 2) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact442 h
  have f4 := fact443 h; have f5 := fact452 h; have f6 := fact469 g; have f7 := fact458 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace8 {r : Register}
    (h : Frame true r (-1) true 1)
    (g : Outside true r (-1) true 1 3 2)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact442 h
  have f4 := fact443 h; have f5 := fact452 h; have f6 := fact469 g; have f7 := fact470 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace9 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact441 h; have f5 := fact442 h; have f6 := fact443 h; have f7 := fact452 h
  have f8 := fact471 h; have f9 := fact472 h; have f10 := fact459 h; have f11 := fact473 g
  have f12 := fact474 g; have f13 := fact466 z; have f14 := fact455 s; have f15 := fact446 s
  have f16 := fact447 s; have f17 := fact475 p; have f18 := fact462 p; have f19 := fact449 p
  have f20 := fact450 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddMiddleFace10 {r : Register}
    (h : Frame true r (-1) true 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 2) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact441 h; have f5 := fact442 h; have f6 := fact443 h; have f7 := fact476 g
  have f8 := fact457 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddleFace11 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact438 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact441 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact452 h; have f7 := fact459 h
  have f8 := fact473 g; have f9 := fact460 z; have f10 := fact461 z; have f11 := fact445 s
  have f12 := fact446 s; have f13 := fact447 s; have f14 := fact448 s; have f15 := fact462 p
  have f16 := fact467 p; have f17 := fact477 p; have f18 := fact449 p; have f19 := fact450 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddMiddleFace12 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact458 s; have f7 := fact478 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace13 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 2)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact470 z; have f7 := fact478 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace14 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 3) : False := by
  have f0 := fact451 h; have f1 := fact439 h; have f2 := fact440 h; have f3 := fact456 h
  have f4 := fact442 h; have f5 := fact443 h; have f6 := fact476 g; have f7 := fact478 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame true r (-1) true 1) :
    AltParentSharedFrame.Cover (fun i => (shape true r (-1) i).contains r true 1) := by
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
    · exact reverseOddMiddleFace0 h s p z
    · exact reverseOddMiddleFace1 h s p g z
    · exact reverseOddMiddleFace2 h s z
    · exact reverseOddMiddleFace3 h s p g z
    · exact reverseOddMiddleFace4 h p g z
    · exact reverseOddMiddleFace5 h s p g z
    · exact reverseOddMiddleFace2 h s z
    · exact reverseOddMiddleFace6 h s p g
    · exact reverseOddMiddleFace7 h s g
    · exact reverseOddMiddleFace7 h s g
    · exact reverseOddMiddleFace2 h s z
    · exact reverseOddMiddleFace8 h g z
    · exact reverseOddMiddleFace0 h s p z
    · exact reverseOddMiddleFace9 h s p g z
    · exact reverseOddMiddleFace10 h g z
    · exact reverseOddMiddleFace11 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace12 h s p
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace14 h p g
    · exact reverseOddMiddleFace14 h p g
    · exact reverseOddMiddleFace14 h p g
    · exact reverseOddMiddleFace13 h p z

private theorem reverseOddHighFace0 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact479 h; have f1 := fact480 h; have f2 := fact481 h; have f3 := fact482 h
  have f4 := fact483 g; have f5 := fact484 z; have f6 := fact485 s; have f7 := fact486 s
  have f8 := fact487 s; have f9 := fact488 s; have f10 := fact489 s; have f11 := fact490 p
  have f12 := fact491 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddHighFace1 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact479 h; have f1 := fact480 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact482 h; have f5 := fact483 g; have f6 := fact493 g; have f7 := fact494 z
  have f8 := fact495 z; have f9 := fact486 s; have f10 := fact487 s; have f11 := fact488 s
  have f12 := fact489 s; have f13 := fact496 s; have f14 := fact497 p; have f15 := fact498 p
  have f16 := fact490 p; have f17 := fact491 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddHighFace2 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (z : Outside true r (-1) true 2 4 2) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact500 h; have f5 := fact501 z; have f6 := fact502 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace3 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact479 h; have f1 := fact480 h; have f2 := fact499 h; have f3 := fact492 h
  have f4 := fact481 h; have f5 := fact503 h; have f6 := fact500 h; have f7 := fact482 h
  have f8 := fact504 h; have f9 := fact505 h; have f10 := fact483 g; have f11 := fact493 g
  have f12 := fact506 z; have f13 := fact507 z; have f14 := fact485 s; have f15 := fact508 s
  have f16 := fact502 s; have f17 := fact489 s; have f18 := fact497 p; have f19 := fact490 p
  have f20 := fact491 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddHighFace4 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact480 h; have f1 := fact492 h; have f2 := fact481 h; have f3 := fact482 h
  have f4 := fact509 g; have f5 := fact510 z; have f6 := fact502 s; have f7 := fact491 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace5 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact479 h; have f1 := fact480 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact482 h; have f5 := fact511 h; have f6 := fact512 g; have f7 := fact494 z
  have f8 := fact486 s; have f9 := fact489 s; have f10 := fact496 s; have f11 := fact498 p
  have f12 := fact513 p; have f13 := fact514 p; have f14 := fact490 p; have f15 := fact491 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddHighFace6 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1) : False := by
  have f0 := fact479 h; have f1 := fact480 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact482 h; have f5 := fact509 g; have f6 := fact512 g; have f7 := fact508 s
  have f8 := fact488 s; have f9 := fact489 s; have f10 := fact496 s; have f11 := fact514 p
  have f12 := fact490 p; have f13 := fact491 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddHighFace7 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (g : Outside true r (-1) true 2 3 2) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact481 h; have f3 := fact500 h
  have f4 := fact482 h; have f5 := fact515 g; have f6 := fact502 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace8 {r : Register}
    (h : Frame true r (-1) true 2)
    (g : Outside true r (-1) true 2 3 2)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact481 h; have f3 := fact500 h
  have f4 := fact482 h; have f5 := fact515 g; have f6 := fact516 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace9 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact479 h; have f1 := fact480 h; have f2 := fact517 h; have f3 := fact481 h
  have f4 := fact482 h; have f5 := fact518 h; have f6 := fact519 g; have f7 := fact484 z
  have f8 := fact485 s; have f9 := fact486 s; have f10 := fact487 s; have f11 := fact488 s
  have f12 := fact489 s; have f13 := fact498 p; have f14 := fact490 p; have f15 := fact491 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddHighFace10 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact517 h; have f3 := fact481 h
  have f4 := fact500 h; have f5 := fact518 h; have f6 := fact505 h; have f7 := fact520 g
  have f8 := fact521 g; have f9 := fact494 z; have f10 := fact522 s; have f11 := fact491 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddHighFace11 {r : Register}
    (h : Frame true r (-1) true 2)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 2) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact500 h; have f5 := fact519 g; have f6 := fact501 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace12 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact481 h; have f3 := fact500 h
  have f4 := fact505 h; have f5 := fact520 g; have f6 := fact521 g; have f7 := fact506 z
  have f8 := fact522 s; have f9 := fact491 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddHighFace13 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact500 h; have f5 := fact502 s; have f6 := fact523 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace14 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact500 h; have f5 := fact516 z; have f6 := fact523 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace15 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact500 h; have f5 := fact509 g; have f6 := fact510 z; have f7 := fact524 p
  have f8 := fact523 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddHighFace16 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 3) : False := by
  have f0 := fact480 h; have f1 := fact499 h; have f2 := fact492 h; have f3 := fact481 h
  have f4 := fact500 h; have f5 := fact519 g; have f6 := fact523 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame true r (-1) true 2) :
    AltParentSharedFrame.Cover (fun i => (shape true r (-1) i).contains r true 2) := by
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
    · exact reverseOddHighFace0 h s p g z
    · exact reverseOddHighFace1 h s p g z
    · exact reverseOddHighFace2 h s z
    · exact reverseOddHighFace3 h s p g z
    · exact reverseOddHighFace4 h s p g z
    · exact reverseOddHighFace5 h s p g z
    · exact reverseOddHighFace2 h s z
    · exact reverseOddHighFace6 h s p g
    · exact reverseOddHighFace7 h s g
    · exact reverseOddHighFace7 h s g
    · exact reverseOddHighFace2 h s z
    · exact reverseOddHighFace8 h g z
    · exact reverseOddHighFace9 h s p g z
    · exact reverseOddHighFace10 h s p g z
    · exact reverseOddHighFace11 h g z
    · exact reverseOddHighFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddHighFace13 h s p
    · exact reverseOddHighFace13 h s p
    · exact reverseOddHighFace2 h s z
    · exact reverseOddHighFace14 h p z
    · exact reverseOddHighFace15 h p g z
    · exact reverseOddHighFace13 h s p
    · exact reverseOddHighFace2 h s z
    · exact reverseOddHighFace14 h p z
    · exact reverseOddHighFace13 h s p
    · exact reverseOddHighFace13 h s p
    · exact reverseOddHighFace2 h s z
    · exact reverseOddHighFace14 h p z
    · exact reverseOddHighFace16 h p g
    · exact reverseOddHighFace16 h p g
    · exact reverseOddHighFace11 h g z
    · exact reverseOddHighFace14 h p z

/-- The standard copy and both head polygons have only the two common grandparents on their intersection. -/
theorem cover (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (reg : Regular r true sec)
    (sg : prev=1 ∨ prev= -1) (m : r.M ∣ r.S)
    (lat : ∀ i : Fin 7, (shape true r prev i.val).lattice r (orientation true prev) par sec) :
    AltParentSharedFrame.Cover (fun i => (shape true r prev i).contains r par sec) := by
  have h : Frame true r prev par sec := ⟨reg,m,lat⟩
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentMinusOneBounds
