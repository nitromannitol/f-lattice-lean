import FLatticePaper.Tiles.AltParentMinusBounds

/-! A point of the negative even interface at a one exit belongs to one of its two common grandparents. -/

namespace FLatticePaper.Tiles.AltParentMinusOneBounds

open CorrectedRegisterDiagram CorrectedLevelTests AltParentMinusFrame AltParentMinusBounds
open scoped AltParentMinusBounds

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace0 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, gap h 4 0 0 0, g 0, z 6, s 0 3, s 3 0, s 3 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace1 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.scale, g 5, z 0, z 6, s 3 4, s 3 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace2 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, gap h 4 2 0 0, g 5, z 5, z 6, s 0 3, s 1 0, s 3 0, s 3 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace3 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (z : Outside true r 1 false 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace4 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace5 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.scale, h.regular.scaleParity, g 5, z 0, s 1 0, s 3 4, s 3 5, p 1 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace6 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scale, g 0, g 5, s 1 0, s 3 4, s 3 5, p 1 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace7 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, gap h 4 0 0 0, z 6, s 0 3, s 3 0, s 3 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace8 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.scale, h.regular.scaleParity, gap h 3 2 0 (-1), gap h 4 2 0 0, g 5, g 6, z 0, z 6, s 0 0, s 1 0, s 3 4, s 3 5, p 1 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace9 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scaleParity, gap h 4 2 0 0, g 5, z 5, z 6, s 0 3, s 1 0, s 3 0, s 3 5, p 1 0, p 1 1, p 1 2, p 1 3, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace10 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace11 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (g : Outside true r 1 false 0 3 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace12 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace13 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace14 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, g 0, z 0, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace15 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (z : Outside true r 1 false 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace16 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace17 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, p 2 0]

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

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (z : Outside true r 1 false 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, z 5, s 0 4, s 3 0, s 3 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 0)
    (z : Outside true r 1 false 1 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 6, z 0, z 5, s 3 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace2 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 0)
    (z : Outside true r 1 false 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, gap h 4 2 0 0, g 0, g 6, z 5, z 6, s 0 4, s 1 0, s 3 0, s 3 4, s 3 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (z : Outside true r 1 false 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, z 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace4 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 6, z 0, s 3 5, p 1 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, g 6, s 3 5, p 1 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (z : Outside true r 1 false 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, z 5, s 0 4, s 3 0, s 3 4, s 3 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace8 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 3 2 0 (-1), gap h 4 2 0 0, g 5, g 6, z 0, z 5, s 0 0, s 3 5, p 1 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace9 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 4 2 0 0, g 5, z 5, z 6, s 0 4, s 3 0, s 3 4, s 3 5, p 1 0, p 1 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace10 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace11 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (g : Outside true r 1 false 1 3 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace12 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Outside true r 1 false 1 3 3)
    (z : Outside true r 1 false 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace13 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace14 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 2)
    (z : Outside true r 1 false 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace15 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, g 0, p 2 0]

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

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace0 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (z : Outside true r 1 false 2 4 0) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, z 5, s 0 4, s 3 0, s 3 5]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace1 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 0)
    (z : Outside true r 1 false 2 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 6, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace2 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 0)
    (z : Outside true r 1 false 2 4 2) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, gap h 4 2 0 0, g 6, z 0, z 5, z 6, s 0 4, s 1 0, s 3 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace3 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (z : Outside true r 1 false 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace4 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace5 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, h.regular.scale, g 0, g 6, s 3 4, s 3 5, p 1 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace6 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenX, h.regular.num, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, h.regular.scale, g 0, g 6, s 3 5, p 1 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace7 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 0) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, g 0, z 5, s 0 4, s 3 5]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace8 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, h.regular.scale, gap h 3 2 0 (-1), gap h 4 2 0 0, g 5, g 6, z 0, s 0 0, s 3 0, s 3 4, s 3 5, p 1 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace9 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 2) : False := by
  minus_bounds [h.regular.den, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, gap h 4 2 0 0, g 5, z 5, z 6, p 1 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace10 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace11 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (g : Outside true r 1 false 2 3 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace12 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Outside true r 1 false 2 3 3)
    (z : Outside true r 1 false 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace13 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace14 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (z : Outside true r 1 false 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace15 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace16 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, p 2 0]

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

set_option maxHeartbeats 400000 in
private theorem directOddLowFace0 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 0) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddSize, h.regular.oddY, gap h 4 0 0 0, g 0, z 6, s 0 1, s 0 2, s 0 3, s 3 0, s 3 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace1 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.num, h.regular.oddSector.1, h.regular.oddY, g 5, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace2 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, gap h 3 2 0 0, gap h 4 2 0 0, g 0, g 5, z 6, z 7, s 0 1, s 1 0, s 3 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace3 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (z : Outside true r 1 true 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, s 3 0]

set_option maxHeartbeats 400000 in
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

set_option maxHeartbeats 400000 in
private theorem directOddLowFace5 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 1) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, g 5, z 0, s 3 3, s 3 4, s 3 5, p 1 0, p 1 1, p 1 2, p 1 3, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace6 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 2) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, g 0, g 5, z 0, s 1 0, s 3 4, s 3 5, p 0 0, p 1 3, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace7 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 0) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, gap h 4 0 0 0, g 0, z 6, s 0 3, s 3 3, s 3 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace8 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 1) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, gap h 4 2 0 0, g 4, g 5, z 0, s 0 0, s 3 3, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace9 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 2) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddSize, h.regular.oddY, gap h 4 2 0 0, g 4, g 5, z 0, z 6, s 0 3, s 3 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace10 {r : Register}
    (h : Frame true r 1 true 0)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace11 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (g : Outside true r 1 true 0 3 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace12 {r : Register}
    (h : Frame true r 1 true 0)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace13 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace14 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (z : Outside true r 1 true 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace15 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 0) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace16 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, p 2 0]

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

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace0 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, gap h 4 0 0 0, g 0, z 6, s 0 1, s 0 2, s 0 3, s 3 0, s 3 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace1 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 1) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, g 5, z 0, z 6, s 0 0, s 3 4, s 3 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace2 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 3 2 0 0, gap h 4 2 0 0, g 0, g 5, z 0, z 6, z 7, s 0 0, s 0 1, s 0 2, s 0 3, s 1 0, s 3 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace3 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (z : Outside true r 1 true 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, z 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace4 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace5 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 1) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, g 5, z 0, s 0 0, s 1 0, s 3 4, s 3 5, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace6 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, g 0, g 5, s 0 0, s 1 0, s 3 5, p 1 3, p 1 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace7 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 0) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scaleParity, gap h 4 0 0 0, g 0, z 6, s 0 3, s 3 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace8 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, gap h 4 2 0 0, g 4, g 5, z 0, s 0 0, s 3 4, s 3 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace9 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scaleParity, gap h 4 2 0 0, g 4, g 5, z 0, z 6, s 0 3, s 3 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace10 {r : Register}
    (h : Frame true r 1 true 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace11 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (g : Outside true r 1 true 1 3 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace12 {r : Register}
    (h : Frame true r 1 true 1)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace13 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace14 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 2)
    (z : Outside true r 1 true 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace15 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, g 0, p 2 0]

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

set_option maxHeartbeats 400000 in
private theorem directOddHighFace0 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 0) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, gap h 4 0 0 0, g 0, z 6, s 0 1, s 0 2, s 0 3, s 3 0, s 3 1, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace1 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, g 5, z 6, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace2 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 2) : False := by
  minus_bounds [h.regular.den, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, gap h 4 2 0 0, g 5, z 5, z 6, s 3 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace3 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (z : Outside true r 1 true 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace4 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, g 0, z 0, s 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace5 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, h.regular.scale, g 0, g 5, s 3 4, s 3 5, p 0 0, p 1 0, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace6 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 2) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, h.regular.scale, g 0, g 5, z 0, s 1 0, s 3 2, s 3 3, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace7 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 0) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, gap h 4 0 0 0, g 0, z 6, s 0 3, s 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace8 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, gap h 3 2 0 (-1), gap h 4 2 0 0, g 5, g 6, z 0, s 0 0, s 3 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace9 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, gap h 4 2 0 0, g 5, z 5, z 6, s 3 0, s 3 5, p 0 0, p 1 0, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace10 {r : Register}
    (h : Frame true r 1 true 2)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace11 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (g : Outside true r 1 true 2 3 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, s 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace12 {r : Register}
    (h : Frame true r 1 true 2)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace13 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace14 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (z : Outside true r 1 true 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace15 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace16 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, p 2 0]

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

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 0) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 4, s 0 5, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, g 8, z 0, z 6, s 2 1, s 2 4, s 2 5, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace2 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (z : Outside true r (-1) false 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, gap h 3 3 0 0, gap h 4 3 0 0, g 0, g 8, z 6, z 7, s 0 5, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace4 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, g 4, z 0, s 2 1, s 2 4, s 2 5, p 0 0, p 1 1, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scaleParity, g 0, g 4, s 1 0, s 2 4, s 2 5, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (g : Outside true r (-1) false 0 3 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace8 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace9 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (z : Outside true r (-1) false 0 4 0) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, z 4, s 0 5, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace10 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, gap h 4 3 0 0, g 4, g 5, z 0, z 6, s 0 0, s 2 3, s 2 4, s 2 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace11 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace12 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 3) : False := by
  minus_bounds [h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, gap h 4 3 0 0, g 4, g 5, z 6, s 0 5, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace13 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace14 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, g 0, z 0, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace15 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (z : Outside true r (-1) false 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace16 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace17 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, p 3 0]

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

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 0 0 0 (-1), g 0, z 5, s 0 1, s 0 2, s 0 3, s 0 4, s 2 0, s 2 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 1) : False := by
  minus_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, g 7, z 0, z 7, s 2 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace2 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (z : Outside true r (-1) false 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, z 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 3 3 0 0, gap h 4 3 0 0, g 0, g 7, z 0, z 6, z 7, s 0 1, s 0 2, s 0 3, s 0 4, s 2 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0, s 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 3, z 0, s 1 0, s 2 5, p 1 3, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, g 3, s 2 5, p 1 3, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace7 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (g : Outside true r (-1) false 1 3 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace8 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace9 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (z : Outside true r (-1) false 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 0 0 0 (-1), gap h 4 3 0 0, z 5, s 0 4, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace10 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, gap h 4 3 0 0, g 4, g 5, z 0, z 7, s 2 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace11 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace12 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 4 3 0 0, g 4, g 5, z 6, s 0 4, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace13 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace14 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 2)
    (z : Outside true r (-1) false 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, z 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace15 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, g 0, p 3 0]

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

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, gap h 0 0 0 (-1), g 0, z 5, s 0 0, s 0 4, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, g 0, g 7, z 0, s 2 4, s 2 5, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace2 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (z : Outside true r (-1) false 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 3) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, gap h 3 3 0 0, gap h 4 3 0 0, g 7, z 6, z 7, s 0 4, s 2 0, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, g 3, z 0, s 0 0, s 1 0, s 2 4, s 2 5, p 1 0, p 1 3, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, g 0, g 3, s 2 5, p 1 3, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace7 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (g : Outside true r (-1) false 2 3 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace8 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Outside true r (-1) false 2 3 2)
    (z : Outside true r (-1) false 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace9 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (z : Outside true r (-1) false 2 4 0) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, gap h 0 0 0 (-1), gap h 4 3 0 0, z 5, s 0 0, s 0 4, s 2 0, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace10 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, gap h 4 3 0 0, g 4, g 5, z 0, s 2 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace11 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace12 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 3) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, gap h 4 3 0 0, g 4, g 5, z 6, s 0 4, s 2 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace13 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace14 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (z : Outside true r (-1) false 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace15 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace16 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, p 3 0]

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

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace0 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 0) : False := by
  minus_bounds [h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, g 0, z 4, s 0 4, s 2 1, s 2 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace1 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, g 8, z 0, s 2 5, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace2 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (z : Outside true r (-1) true 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace3 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenY, h.regular.num, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, gap h 4 3 0 0, g 8, z 0, z 5, z 6, s 0 5, s 2 0, s 2 4, s 2 5, s 3 0, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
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

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace5 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 1) : False := by
  minus_bounds [h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, h.regular.scale, g 0, g 4, z 0, s 2 4, s 2 5, p 1 0, p 1 1, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace6 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 1) : False := by
  minus_bounds [h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, h.regular.scale, g 0, g 4, s 2 4, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace7 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (g : Outside true r (-1) true 0 3 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace8 {r : Register}
    (h : Frame true r (-1) true 0)
    (g : Outside true r (-1) true 0 3 2)
    (z : Outside true r (-1) true 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace9 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 0) : False := by
  minus_bounds [h.regular.evenX, h.regular.evenY, h.regular.num, h.regular.oddDiff, h.regular.oddY, g 0, z 4, s 0 4, s 2 4, s 2 5, s 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace10 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, gap h 3 3 0 (-1), gap h 4 3 0 0, g 5, g 6, z 0, s 0 0, s 2 0, p 1 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace11 {r : Register}
    (h : Frame true r (-1) true 0)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace12 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenY, h.regular.num, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, gap h 4 3 0 0, g 5, z 0, z 5, z 6, s 0 5, s 2 4, s 2 5, s 3 0, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace13 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace14 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (z : Outside true r (-1) true 0 4 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, z 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace15 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 0) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace16 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 3) : False := by
  minus_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, g 0, p 3 0]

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

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (z : Outside true r (-1) true 1 4 0) : False := by
  minus_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, z 4, s 0 4, s 2 3, s 2 4, s 2 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 0)
    (z : Outside true r (-1) true 1 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 8, z 6, s 0 0, s 2 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace2 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (z : Outside true r (-1) true 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, z 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 0)
    (z : Outside true r (-1) true 1 4 3) : False := by
  minus_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 4 3 0 0, g 8, z 5, z 6, s 0 4, s 2 3, s 2 4, s 2 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 0) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 4, z 0, s 0 0, s 2 5, p 1 0, p 1 1, p 1 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 4, s 0 0, s 2 5, p 1 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (g : Outside true r (-1) true 1 3 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace8 {r : Register}
    (h : Frame true r (-1) true 1)
    (g : Outside true r (-1) true 1 3 2)
    (z : Outside true r (-1) true 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace9 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 1) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, gap h 3 3 0 (-1), gap h 4 3 0 0, g 5, g 6, z 0, s 0 0, s 2 3, s 2 4, p 0 0, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace10 {r : Register}
    (h : Frame true r (-1) true 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace11 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 3) : False := by
  minus_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 4 3 0 0, g 5, z 5, z 6, s 0 4, s 2 3, s 2 4, s 2 5, p 1 0, p 1 1, p 1 2, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace12 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace13 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 2)
    (z : Outside true r (-1) true 1 4 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, z 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace14 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 3) : False := by
  minus_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, g 0, p 3 0]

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

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace0 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 0) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, g 0, z 4, s 0 4, s 2 1, s 2 2, s 2 3, s 2 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace1 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, g 0, g 8, z 0, z 6, s 2 1, s 2 2, s 2 3, s 2 4, s 2 5, p 0 0, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace2 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (z : Outside true r (-1) true 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace3 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 3) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.2, h.regular.oddSize, gap h 3 3 0 0, gap h 4 3 0 0, g 0, g 8, z 6, z 7, s 0 4, s 1 0, s 2 0, s 2 4, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace4 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, g 0, z 0, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace5 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, h.regular.scale, g 4, z 0, s 2 1, s 2 4, s 2 5, p 1 0, p 1 1, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace6 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, g 0, g 4, s 1 0, s 2 3, s 2 4, s 2 5, p 1 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace7 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (g : Outside true r (-1) true 2 3 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, s 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace8 {r : Register}
    (h : Frame true r (-1) true 2)
    (g : Outside true r (-1) true 2 3 2)
    (z : Outside true r (-1) true 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace9 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 0) : False := by
  minus_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, g 0, z 4, s 0 4, s 2 1, s 2 2, s 2 3, s 2 4, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace10 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 1) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, gap h 4 3 0 0, g 4, g 5, z 0, s 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace11 {r : Register}
    (h : Frame true r (-1) true 2)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace12 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, gap h 4 3 0 0, g 4, g 5, z 6, s 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace13 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, s 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace14 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (z : Outside true r (-1) true 2 4 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, z 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace15 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 0) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, z 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace16 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 3) : False := by
  minus_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, g 0, p 3 0]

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
