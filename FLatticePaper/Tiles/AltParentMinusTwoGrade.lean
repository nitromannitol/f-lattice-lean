import FLatticePaper.Tiles.AltParentMinusBounds

/-! The odd subtile of the negative even interface lies on its selected vertical side. -/

namespace FLatticePaper.Tiles.AltParentMinusTwoGrade

open CorrectedRegisterDiagram CorrectedLevelTests AltParentMinusFrame AltParentMinusBounds
open scoped AltParentMinusBounds

private theorem of_levels {w u W : ℤ} (pos : 0≤W)
    (neg : w≤ -3 → False)
    (a : w≤ -2 → (-2)*W≤u → -2≤w → False)
    (b : w≤ -1 → (-1)*W≤u → -1≤w → False)
    (c : w≤0 → 0*W≤u → 0≤w → False)
    (d : w≤1 → 1*W≤u → 1≤w → False)
    (e : 2*W≤u → 2≤w → False) : u<w*W := by
  by_contra! bad
  have hw : -2≤w := by
    by_contra hw
    exact neg (by omega)
  rcases (show w= -2 ∨ w= -1 ∨ w=0 ∨ w=1 ∨ 2≤w by omega) with h|h|h|h|h
  · exact a h.le (h ▸ bad) h.ge
  · exact b h.le (h ▸ bad) h.ge
  · exact c h.le (h ▸ bad) h.ge
  · exact d h.le (h ▸ bad) h.ge
  · exact e ((mul_le_mul_of_nonneg_right h pos).trans bad) h

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace0 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (b0 : level false r 1 false≤ -3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace1 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (b0 : level false r 1 false≤(-2)) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace2 {r : Register}
    (b0 : level false r 1 false≤(-1))
    (b2 : (-1)≤level false r 1 false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace3 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (b0 : level false r 1 false≤0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddSector.1, h.regular.oddY, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace4 {r : Register}
    (b0 : level false r 1 false≤1)
    (b2 : 1≤level false r 1 false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace5 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Inside false r 1 false 0 3)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  minus_bounds [h.regular.den, h.regular.num, b0, g 0 0]

private theorem directEvenLow {r : Register} (h : Frame false r 1 false 0) :
    let P := fun i => (shape false r 1 i).contains r false 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 false<(level false r 1 false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenLowFace0 h s b0
    · intro b0 _ _; exact directEvenLowFace1 h s b0
    · intro b0 _ b2; exact directEvenLowFace2 b0 b2
    · intro b0 _ _; exact directEvenLowFace3 h s b0
    · intro b0 _ b2; exact directEvenLowFace4 b0 b2
    · intro b0 _; exact directEvenLowFace5 h g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenLowFace0 h s b0
    · intro b0 _ _; exact directEvenLowFace1 h s b0
    · intro b0 _ b2; exact directEvenLowFace2 b0 b2
    · intro b0 _ _; exact directEvenLowFace3 h s b0
    · intro b0 _ b2; exact directEvenLowFace4 b0 b2
    · intro b0 _; exact directEvenLowFace5 h g b0

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (b0 : level false r 1 false≤ -3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (b0 : level false r 1 false≤(-2)) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace2 {r : Register}
    (b0 : level false r 1 false≤(-1))
    (b2 : (-1)≤level false r 1 false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace4 {r : Register}
    (b0 : level false r 1 false≤1)
    (b2 : 1≤level false r 1 false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, s 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (b0 : level false r 1 false≤0)
    (b2 : 0≤level false r 1 false) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenDiff
  have bd2 := h.regular.evenSector.1
  have bd3 := h.regular.evenSector.2
  have bd4 := h.regular.evenSize
  have bd5 := h.regular.oddParity
  have bd6 := h.regular.oddSector.1
  have bd7 := h.regular.oddSector.2
  have bd8 := b0
  have bd9 := b2
  have bd10 := s 0 4
  have bd11 := s 1 0
  have bd12 := s 1 1
  have bd13 := s 1 2
  have bd14 := s 1 3
  have bd15 := s 1 4
  have bd16 := s 2 0
  have bd17 := s 2 1
  have bd18 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12 bd13 bd14 bd15 bd16 bd17 bd18
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12 bd13 bd14 bd15 bd16 bd17 bd18
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Inside false r 1 false 1 3)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, b0, g 0 0]

private theorem directEvenMiddle {r : Register} (h : Frame false r 1 false 1) :
    let P := fun i => (shape false r 1 i).contains r false 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 false<(level false r 1 false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenMiddleFace0 h s b0
    · intro b0 _ _; exact directEvenMiddleFace1 h s b0
    · intro b0 _ b2; exact directEvenMiddleFace2 b0 b2
    · intro _ _ _; exact directEvenMiddleFace3 h s p
    · intro b0 _ b2; exact directEvenMiddleFace4 b0 b2
    · intro b0 _; exact directEvenMiddleFace5 h s b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenMiddleFace0 h s b0
    · intro b0 _ _; exact directEvenMiddleFace1 h s b0
    · intro b0 _ b2; exact directEvenMiddleFace2 b0 b2
    · intro b0 _ b2; exact directEvenMiddleFace6 h s p b0 b2
    · intro b0 _ b2; exact directEvenMiddleFace4 b0 b2
    · intro b0 _; exact directEvenMiddleFace7 h g b0

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace0 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : level false r 1 false≤ -3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace1 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : level false r 1 false≤(-2)) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace2 {r : Register}
    (b0 : level false r 1 false≤(-1))
    (b2 : (-1)≤level false r 1 false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace3 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace4 {r : Register}
    (b0 : level false r 1 false≤1)
    (b2 : 1≤level false r 1 false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace5 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace6 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : level false r 1 false≤0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, b0, s 0 0, s 0 4, s 1 0, s 1 1, s 2 0, s 2 1]

private theorem directEvenHigh {r : Register} (h : Frame false r 1 false 2) :
    let P := fun i => (shape false r 1 i).contains r false 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 false<(level false r 1 false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenHighFace0 h s b0
    · intro b0 _ _; exact directEvenHighFace1 h s b0
    · intro b0 _ b2; exact directEvenHighFace2 b0 b2
    · intro _ _ _; exact directEvenHighFace3 h s p
    · intro b0 _ b2; exact directEvenHighFace4 b0 b2
    · intro b0 _; exact directEvenHighFace5 h s b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenHighFace0 h s b0
    · intro b0 _ _; exact directEvenHighFace1 h s b0
    · intro b0 _ b2; exact directEvenHighFace2 b0 b2
    · intro b0 _ _; exact directEvenHighFace6 h s b0
    · intro b0 _ b2; exact directEvenHighFace4 b0 b2
    · intro b0 _; exact directEvenHighFace5 h s b0

set_option maxHeartbeats 400000 in
private theorem directOddLowFace0 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (b0 : level false r 1 true≤ -3) : False := by
  minus_bounds [h.regular.evenY, h.regular.oddY, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace1 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace2 {r : Register}
    (b0 : level false r 1 true≤(-1))
    (b2 : (-1)≤level false r 1 true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace3 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (b2 : 0≤level false r 1 true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b2, s 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace4 {r : Register}
    (b0 : level false r 1 true≤1)
    (b2 : 1≤level false r 1 true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace5 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (b1 : 2≤level false r 1 true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b1, s 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace6 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (b0 : level false r 1 true≤(-2)) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, b0, s 0 4, s 1 5, s 2 0, s 2 1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace7 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (b0 : level false r 1 true≤0)
    (b2 : 0≤level false r 1 true) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, b0, b2, s 0 4, s 1 5, s 2 2, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace8 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Inside false r 1 true 0 3)
    (b0 : 2*(width false r)≤signed false r 1 true)
    (b1 : 2≤level false r 1 true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, b1, s 0 4, s 0 5, s 2 0, s 2 1, s 2 2, s 2 3, p 3 0, g 0 0]

private theorem directOddLow {r : Register} (h : Frame false r 1 true 0) :
    let P := fun i => (shape false r 1 i).contains r true 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 true<(level false r 1 true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddLowFace0 h s b0
    · intro _ _ _; exact directOddLowFace1 h s p
    · intro b0 _ b2; exact directOddLowFace2 b0 b2
    · intro _ _ b2; exact directOddLowFace3 h s p b2
    · intro b0 _ b2; exact directOddLowFace4 b0 b2
    · intro _ b1; exact directOddLowFace5 h s p b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddLowFace0 h s b0
    · intro b0 _ _; exact directOddLowFace6 h s p b0
    · intro b0 _ b2; exact directOddLowFace2 b0 b2
    · intro b0 _ b2; exact directOddLowFace7 h s p b0 b2
    · intro b0 _ b2; exact directOddLowFace4 b0 b2
    · intro b0 b1; exact directOddLowFace8 h s p g b0 b1

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace0 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (b0 : level false r 1 true≤ -3) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := s 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace1 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace2 {r : Register}
    (b0 : level false r 1 true≤(-1))
    (b2 : (-1)≤level false r 1 true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace3 {r : Register}
    (b0 : level false r 1 true≤1)
    (b2 : 1≤level false r 1 true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace4 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (b0 : level false r 1 true≤(-2))
    (b2 : (-2)≤level false r 1 true) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, b2, s 0 4, s 1 5, s 2 0, s 2 1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace5 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (b0 : level false r 1 true≤0)
    (b2 : 0≤level false r 1 true) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, b2, s 0 4, s 1 5, s 2 0, s 2 2, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace6 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Inside false r 1 true 1 3)
    (b0 : 2*(width false r)≤signed false r 1 true)
    (b1 : 2≤level false r 1 true) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := b1
  have bd9 := s 0 5
  have bd10 := s 2 3
  have bd11 := p 3 0
  have bd12 := g 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddle {r : Register} (h : Frame false r 1 true 1) :
    let P := fun i => (shape false r 1 i).contains r true 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 true<(level false r 1 true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddMiddleFace0 h s b0
    · intro _ _ _; exact directOddMiddleFace1 h s p
    · intro b0 _ b2; exact directOddMiddleFace2 b0 b2
    · intro _ _ _; exact directOddMiddleFace1 h s p
    · intro b0 _ b2; exact directOddMiddleFace3 b0 b2
    · intro _ _; exact directOddMiddleFace1 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddMiddleFace0 h s b0
    · intro b0 _ b2; exact directOddMiddleFace4 h s p b0 b2
    · intro b0 _ b2; exact directOddMiddleFace2 b0 b2
    · intro b0 _ b2; exact directOddMiddleFace5 h s p b0 b2
    · intro b0 _ b2; exact directOddMiddleFace3 b0 b2
    · intro b0 b1; exact directOddMiddleFace6 h s p g b0 b1

set_option maxHeartbeats 400000 in
private theorem directOddHighFace0 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (b0 : level false r 1 true≤ -3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace1 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (b0 : level false r 1 true≤(-2)) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace2 {r : Register}
    (b0 : level false r 1 true≤(-1))
    (b2 : (-1)≤level false r 1 true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace3 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace4 {r : Register}
    (b0 : level false r 1 true≤1)
    (b2 : 1≤level false r 1 true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace5 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (b1 : 2≤level false r 1 true) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, s 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace6 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (b0 : level false r 1 true≤0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, b0, s 0 4, s 1 5, s 2 0, s 2 1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace7 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Inside false r 1 true 2 3)
    (b0 : 2*(width false r)≤signed false r 1 true) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, s 0 5, s 2 0, s 2 2, p 3 0, g 0 0]

private theorem directOddHigh {r : Register} (h : Frame false r 1 true 2) :
    let P := fun i => (shape false r 1 i).contains r true 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 true<(level false r 1 true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddHighFace0 h s b0
    · intro b0 _ _; exact directOddHighFace1 h s b0
    · intro b0 _ b2; exact directOddHighFace2 b0 b2
    · intro _ _ _; exact directOddHighFace3 h s p
    · intro b0 _ b2; exact directOddHighFace4 b0 b2
    · intro _ b1; exact directOddHighFace5 h s p b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddHighFace0 h s b0
    · intro b0 _ _; exact directOddHighFace1 h s b0
    · intro b0 _ b2; exact directOddHighFace2 b0 b2
    · intro b0 _ _; exact directOddHighFace6 h s p b0
    · intro b0 _ b2; exact directOddHighFace4 b0 b2
    · intro b0 _; exact directOddHighFace7 h s p g b0

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (b0 : level false r (-1) false≤ -3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (b0 : level false r (-1) false≤(-2)) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddSector.1, h.regular.oddY, b0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace2 {r : Register}
    (b0 : level false r (-1) false≤(-1))
    (b2 : (-1)≤level false r (-1) false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (b2 : 0≤level false r (-1) false) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b2, s 0 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace4 {r : Register}
    (b0 : level false r (-1) false≤1)
    (b2 : 1≤level false r (-1) false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Inside false r (-1) false 0 3)
    (b1 : 2≤level false r (-1) false) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b1, p 1 0, p 2 0, g 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (b0 : level false r (-1) false≤0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, b0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Inside false r (-1) false 0 3)
    (b0 : 2*(width false r)≤signed false r (-1) false) : False := by
  minus_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b0, p 0 0, g 1 0]

private theorem reverseEvenLow {r : Register} (h : Frame false r (-1) false 0) :
    let P := fun i => (shape false r (-1) i).contains r false 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) false<(level false r (-1) false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenLowFace0 h s b0
    · intro b0 _ _; exact reverseEvenLowFace1 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace2 b0 b2
    · intro _ _ b2; exact reverseEvenLowFace3 h s p b2
    · intro b0 _ b2; exact reverseEvenLowFace4 b0 b2
    · intro _ b1; exact reverseEvenLowFace5 h p g b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenLowFace0 h s b0
    · intro b0 _ _; exact reverseEvenLowFace1 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace2 b0 b2
    · intro b0 _ _; exact reverseEvenLowFace6 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace4 b0 b2
    · intro b0 _; exact reverseEvenLowFace7 h p g b0

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (b0 : level false r (-1) false≤ -3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace2 {r : Register}
    (b0 : level false r (-1) false≤(-1))
    (b2 : (-1)≤level false r (-1) false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace3 {r : Register}
    (b0 : level false r (-1) false≤1)
    (b2 : 1≤level false r (-1) false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (b0 : level false r (-1) false≤(-2)) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := s 0 4
  have bd9 := s 1 6
  have bd10 := s 3 0
  have bd11 := s 3 1
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (b0 : level false r (-1) false≤0)
    (b1 : 0*(width false r)≤signed false r (-1) false)
    (b2 : 0≤level false r (-1) false) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, b1, b2, s 0 4, s 3 2, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (b0 : 2*(width false r)≤signed false r (-1) false) : False := by
  minus_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b0, s 0 0]

private theorem reverseEvenMiddle {r : Register} (h : Frame false r (-1) false 1) :
    let P := fun i => (shape false r (-1) i).contains r false 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) false<(level false r (-1) false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenMiddleFace0 h s b0
    · intro _ _ _; exact reverseEvenMiddleFace1 h s p
    · intro b0 _ b2; exact reverseEvenMiddleFace2 b0 b2
    · intro _ _ _; exact reverseEvenMiddleFace1 h s p
    · intro b0 _ b2; exact reverseEvenMiddleFace3 b0 b2
    · intro _ _; exact reverseEvenMiddleFace1 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenMiddleFace0 h s b0
    · intro b0 _ _; exact reverseEvenMiddleFace4 h s b0
    · intro b0 _ b2; exact reverseEvenMiddleFace2 b0 b2
    · intro b0 b1 b2; exact reverseEvenMiddleFace5 h s p b0 b1 b2
    · intro b0 _ b2; exact reverseEvenMiddleFace3 b0 b2
    · intro b0 _; exact reverseEvenMiddleFace6 h s b0

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (b0 : level false r (-1) false≤ -3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace2 {r : Register}
    (b0 : level false r (-1) false≤(-1))
    (b2 : (-1)≤level false r (-1) false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace3 {r : Register}
    (b0 : level false r (-1) false≤1)
    (b2 : 1≤level false r (-1) false) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (b0 : level false r (-1) false≤(-2)) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, b0, s 0 4, s 1 6, s 3 0, s 3 1]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (b0 : level false r (-1) false≤0)
    (b1 : 0*(width false r)≤signed false r (-1) false)
    (b2 : 0≤level false r (-1) false) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, b0, b1, b2, s 0 4, s 3 2, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (b0 : 2*(width false r)≤signed false r (-1) false) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, b0, s 0 0]

private theorem reverseEvenHigh {r : Register} (h : Frame false r (-1) false 2) :
    let P := fun i => (shape false r (-1) i).contains r false 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) false<(level false r (-1) false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenHighFace0 h s b0
    · intro _ _ _; exact reverseEvenHighFace1 h s p
    · intro b0 _ b2; exact reverseEvenHighFace2 b0 b2
    · intro _ _ _; exact reverseEvenHighFace1 h s p
    · intro b0 _ b2; exact reverseEvenHighFace3 b0 b2
    · intro _ _; exact reverseEvenHighFace1 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenHighFace0 h s b0
    · intro b0 _ _; exact reverseEvenHighFace4 h s b0
    · intro b0 _ b2; exact reverseEvenHighFace2 b0 b2
    · intro b0 b1 b2; exact reverseEvenHighFace5 h s p b0 b1 b2
    · intro b0 _ b2; exact reverseEvenHighFace3 b0 b2
    · intro b0 _; exact reverseEvenHighFace6 h s b0

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace0 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace1 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Inside false r (-1) true 0 3)
    (b2 : (-2)≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b2, p 1 0, p 2 0, g 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace2 {r : Register}
    (b0 : level false r (-1) true≤(-1))
    (b2 : (-1)≤level false r (-1) true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace3 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Inside false r (-1) true 0 3)
    (b2 : 0≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b2, p 2 0, g 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace4 {r : Register}
    (b0 : level false r (-1) true≤1)
    (b2 : 1≤level false r (-1) true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace5 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Inside false r (-1) true 0 3)
    (b1 : 2≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b1, p 2 0, g 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace6 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : level false r (-1) true≤ -3) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddY, b0, s 0 3, s 1 1, s 3 0, s 3 1, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace7 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : level false r (-1) true≤(-2))
    (b2 : (-2)≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, b2, s 0 3, s 1 1, s 3 0, s 3 2, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace8 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : level false r (-1) true≤0)
    (b2 : 0≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, b2, s 0 3, s 2 0, s 3 0, s 3 1, s 3 2, s 3 3, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace9 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : 2*(width false r)≤signed false r (-1) true) : False := by
  minus_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, b0, s 3 0, p 0 0, p 2 0]

private theorem reverseOddLow {r : Register} (h : Frame false r (-1) true 0) :
    let P := fun i => (shape false r (-1) i).contains r true 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) true<(level false r (-1) true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro _; exact reverseOddLowFace0 h s p
    · intro _ _ b2; exact reverseOddLowFace1 h p g b2
    · intro b0 _ b2; exact reverseOddLowFace2 b0 b2
    · intro _ _ b2; exact reverseOddLowFace3 h p g b2
    · intro b0 _ b2; exact reverseOddLowFace4 b0 b2
    · intro _ b1; exact reverseOddLowFace5 h p g b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseOddLowFace6 h s p b0
    · intro b0 _ b2; exact reverseOddLowFace7 h s p b0 b2
    · intro b0 _ b2; exact reverseOddLowFace2 b0 b2
    · intro b0 _ b2; exact reverseOddLowFace8 h s p b0 b2
    · intro b0 _ b2; exact reverseOddLowFace4 b0 b2
    · intro b0 _; exact reverseOddLowFace9 h s p b0

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace1 {r : Register}
    (b0 : level false r (-1) true≤(-1))
    (b2 : (-1)≤level false r (-1) true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace2 {r : Register}
    (b0 : level false r (-1) true≤1)
    (b2 : 1≤level false r (-1) true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.scaleParity, b0, b1, s 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (b0 : level false r (-1) true≤ -3) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := s 0 3
  have bd9 := s 1 6
  have bd10 := s 3 0
  have bd11 := s 3 1
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (b0 : level false r (-1) true≤(-2))
    (b2 : (-2)≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, b2, s 0 3, s 1 6, s 3 2]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (b0 : level false r (-1) true≤0)
    (b2 : 0≤level false r (-1) true) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := b2
  have bd9 := s 0 3
  have bd10 := s 3 3
  have bd11 := p 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.oddSector.1, h.regular.oddSize, b0, b1, p 0 0, p 2 0]

private theorem reverseOddMiddle {r : Register} (h : Frame false r (-1) true 1) :
    let P := fun i => (shape false r (-1) i).contains r true 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) true<(level false r (-1) true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro _; exact reverseOddMiddleFace0 h s p
    · intro _ _ _; exact reverseOddMiddleFace0 h s p
    · intro b0 _ b2; exact reverseOddMiddleFace1 b0 b2
    · intro _ _ _; exact reverseOddMiddleFace0 h s p
    · intro b0 _ b2; exact reverseOddMiddleFace2 b0 b2
    · intro b0 b1; exact reverseOddMiddleFace3 h s p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseOddMiddleFace4 h s b0
    · intro b0 _ b2; exact reverseOddMiddleFace5 h s b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace1 b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace6 h s p b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace2 b0 b2
    · intro b0 b1; exact reverseOddMiddleFace7 h p b0 b1

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace0 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (b0 : level false r (-1) true≤ -3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace1 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace2 {r : Register}
    (b0 : level false r (-1) true≤(-1))
    (b2 : (-1)≤level false r (-1) true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace3 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (b2 : 0≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b2, s 2 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace4 {r : Register}
    (b0 : level false r (-1) true≤1)
    (b2 : 1≤level false r (-1) true) : False := by
  minus_bounds [b0, b2]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace5 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (g : Inside false r (-1) true 2 3)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, b1, p 2 0, p 3 0, g 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace6 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (b0 : level false r (-1) true≤(-2)) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, b0, s 0 3, s 1 6, s 3 0, s 3 1]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace7 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (b0 : level false r (-1) true≤0)
    (b1 : 0*(width false r)≤signed false r (-1) true)
    (b2 : 0≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, b0, b1, b2, s 0 3, s 3 2, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace8 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b0, b1, p 0 0, p 2 0]

private theorem reverseOddHigh {r : Register} (h : Frame false r (-1) true 2) :
    let P := fun i => (shape false r (-1) i).contains r true 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) true<(level false r (-1) true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseOddHighFace0 h s b0
    · intro _ _ _; exact reverseOddHighFace1 h s p
    · intro b0 _ b2; exact reverseOddHighFace2 b0 b2
    · intro _ _ b2; exact reverseOddHighFace3 h s p b2
    · intro b0 _ b2; exact reverseOddHighFace4 b0 b2
    · intro b0 b1; exact reverseOddHighFace5 h p g b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseOddHighFace0 h s b0
    · intro b0 _ _; exact reverseOddHighFace6 h s b0
    · intro b0 _ b2; exact reverseOddHighFace2 b0 b2
    · intro b0 b1 b2; exact reverseOddHighFace7 h s p b0 b1 b2
    · intro b0 _ b2; exact reverseOddHighFace4 b0 b2
    · intro b0 b1; exact reverseOddHighFace8 h p b0 b1

/-- The parity-dependent cutoff for either forward or reversed vertical marks. -/
theorem bound (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Frame false r e par sec)
    (sg : e=1 ∨ e= -1) :
    let P := fun i => (shape false r e i).contains r par sec
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r e par<level false r e par*width false r := by
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentMinusTwoGrade
