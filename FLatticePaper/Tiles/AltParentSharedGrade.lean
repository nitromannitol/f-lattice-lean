import FLatticePaper.Tiles.AltParentSharedBounds

/-! The reflected horizontal grade on the part of the even grandparent outside the odd one. -/

namespace FLatticePaper.Tiles.AltParentSharedGrade

open CorrectedRegisterDiagram CorrectedLevelTests AltParentSharedFrame AltParentSharedBounds
open scoped AltParentSharedBounds

private theorem positive_of_levels {w u T : ℤ} (nonneg : 0≤T)
    (hn : w≤ -1 → False) (h₀ : w≤0 → 0≤u → 0≤w → False)
    (h₁ : w≤1 → 2*T≤u → 1≤w → False) (h₂ : 4*T≤u → 2≤w → False) : u<2*T*w := by
  by_contra! bad
  have h : 0≤w := by
    by_contra hw
    exact hn (by omega)
  rcases (show w=0 ∨ w=1 ∨ 2≤w by omega) with hw|hw|hw
  · subst w; simp only [mul_zero] at bad; exact h₀ le_rfl bad le_rfl
  · subst w; simp only [mul_one] at bad; exact h₁ le_rfl bad le_rfl
  · have m := mul_le_mul_of_nonneg_left hw (show 0≤2*T by omega)
    exact h₂ (by linarith only [m,bad]) hw

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace0 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 0)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, h.regular.scaleParity, b0, g 3, p 0 0, p 0 1, p 0 2, p 0 3, p 2 0, p 3 0, z 0 0, z 0 5, z 1 0, z 2 0, z 2 3, z 2 4]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace1 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 0)
    (b2 : 0≤height r 1 false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, b2, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace2 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0)
    (b1 : 2*r.T≤horizontal r 1 false)
    (b2 : 1≤height r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace3 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, b1, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace4 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 1)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace5 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 1)
    (b0 : height r 1 false≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace6 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 1)
    (b0 : height r 1 false≤1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddSector.1, h.regular.oddY, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace7 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, b1, p 3 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace8 {r : Register}
    (h : Frame false r 1 false 0)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 2) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace9 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 2)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.num, h.regular.scale, b1, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace10 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 2)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.num, h.regular.scale, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace11 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 3)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddY, h.regular.scaleParity, gap h 3 3 0 0, b0, g 6, p 0 0, p 0 1, p 0 2, p 0 3, p 2 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace12 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 3)
    (b0 : height r 1 false≤0) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, gap h 3 3 0 0, b0, g 6, p 0 0, p 3 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace13 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, b1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace14 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.num, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace15 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (b0 : height r 1 false≤0) : False := by
  common_bounds [h.regular.evenY, h.regular.oddY, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace16 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (b0 : height r 1 false≤1) : False := by
  common_bounds [h.regular.evenY, h.regular.oddY, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace17 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 0)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, b1, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFace18 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (z : Inside false r 1 false 0 4)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, p 0 0, p 3 0, z 1 0]

private theorem directEvenLow {r : Register} (h : Frame false r 1 false 0) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r false 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 false<2*r.T*(height r 1 false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenLowFace0 h p z g b0
    · intro _ _ b2; exact directEvenLowFace1 h g b2
    · intro _ b1 b2; exact directEvenLowFace2 h p g b1 b2
    · intro b0 b1; exact directEvenLowFace3 h p g b0 b1
    · intro b0; exact directEvenLowFace4 h g b0
    · intro b0 _ _; exact directEvenLowFace5 h g b0
    · intro b0 _ _; exact directEvenLowFace6 h g b0
    · intro b0 b1; exact directEvenLowFace7 h p z b0 b1
    · intro _; exact directEvenLowFace8 h z g
    · intro _ _ _; exact directEvenLowFace8 h z g
    · intro _ b1 _; exact directEvenLowFace9 h p g b1
    · intro b0 _; exact directEvenLowFace10 h g b0
    · intro b0; exact directEvenLowFace11 h p z g b0
    · intro b0 _ _; exact directEvenLowFace12 h p z g b0
    · intro _ b1 _; exact directEvenLowFace13 h p b1
    · intro b0 b1; exact directEvenLowFace7 h p z b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace15 h p b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 b1; exact directEvenLowFace17 h p g b0 b1
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace5 h g b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 _; exact directEvenLowFace18 h p z b0
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace15 h p b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 _; exact directEvenLowFace10 h g b0
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace15 h p b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 _; exact directEvenLowFace18 h p z b0

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (z : Inside false r 1 false 1 4)
    (g : Outside false r 1 false 1 3 0)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b0, g 4, p 0 4, p 3 0, z 0 4, z 2 0, z 2 4, z 2 5]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 0)
    (b2 : 0≤height r 1 false) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b2, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace2 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, b1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame false r 1 false 1)
    (z : Inside false r 1 false 1 4)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace4 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (b0 : height r 1 false≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := g 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (b0 : height r 1 false≤1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := g 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame false r 1 false 1)
    (z : Inside false r 1 false 1 4)
    (g : Outside false r 1 false 1 3 2) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace8 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (z : Inside false r 1 false 1 4)
    (g : Outside false r 1 false 1 3 3)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, gap h 3 3 0 0, b0, g 6, p 0 4, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace9 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 3)
    (b0 : height r 1 false≤0)
    (b2 : 0≤height r 1 false) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.scaleParity, gap h 3 3 0 0, b0, b2, g 6, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace10 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace11 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (b0 : height r 1 false≤0) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace12 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 0)
    (b2 : 1≤height r 1 false) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b2, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFace13 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (z : Inside false r 1 false 1 4)
    (b0 : height r 1 false≤1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b0, p 0 1, p 1 0, p 2 0, p 3 0, z 0 0]

private theorem directEvenMiddle {r : Register} (h : Frame false r 1 false 1) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r false 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 false<2*r.T*(height r 1 false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenMiddleFace0 h p z g b0
    · intro _ _ b2; exact directEvenMiddleFace1 h g b2
    · intro _ b1 _; exact directEvenMiddleFace2 h p b1
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace4 h g b0
    · intro b0 _ _; exact directEvenMiddleFace5 h g b0
    · intro b0 _ _; exact directEvenMiddleFace6 h g b0
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro _; exact directEvenMiddleFace7 h z g
    · intro _ _ _; exact directEvenMiddleFace7 h z g
    · intro _ b1 _; exact directEvenMiddleFace2 h p b1
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace8 h p z g b0
    · intro b0 _ b2; exact directEvenMiddleFace9 h p g b0 b2
    · intro _ b1 _; exact directEvenMiddleFace2 h p b1
    · intro b0 _; exact directEvenMiddleFace3 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro _ _ b2; exact directEvenMiddleFace12 h g b2
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro b0 _ _; exact directEvenMiddleFace6 h g b0
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro _ _ _; exact directEvenMiddleFace7 h z g
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro b0 _ _; exact directEvenMiddleFace13 h p z b0
    · intro b0 _; exact directEvenMiddleFace3 h z b0

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace0 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 0) : False := by
  common_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, g 4, p 0 4, p 3 0, z 0 4, z 1 0, z 2 0, z 2 4, z 2 5]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace1 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 0)
    (b2 : 0≤height r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, b2, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace2 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (b1 : 2*r.T≤horizontal r 1 false)
    (b2 : 1≤height r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, b2, p 3 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace3 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, b1, p 1 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace4 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 1)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.num, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace5 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 1)
    (b0 : height r 1 false≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace6 {r : Register}
    (h : Frame false r 1 false 2)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 2) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace7 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 2)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.num, h.regular.scale, b1, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace8 {r : Register}
    (h : Frame false r 1 false 2)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 2)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  common_bounds [h.regular.scale, b0, b1, g 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace9 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 3)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.oddSector.2, gap h 3 3 0 0, b0, g 0, g 6, p 0 4, p 3 0, z 0 4]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace10 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 3)
    (b0 : height r 1 false≤0)
    (b2 : 0≤height r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.scaleParity, gap h 3 3 0 0, b0, b2, g 6, p 0 0, p 3 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace11 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (b0 : height r 1 false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace12 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (b0 : height r 1 false≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace13 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace14 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (z : Inside false r 1 false 2 4)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, p 0 0, p 3 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace15 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 1)
    (b0 : height r 1 false≤1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace16 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 2)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 0 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFace17 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (z : Inside false r 1 false 2 4)
    (b0 : height r 1 false≤1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b0, p 0 1, p 1 0, p 2 0, p 3 0, z 0 0]

private theorem directEvenHigh {r : Register} (h : Frame false r 1 false 2) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r false 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 false<2*r.T*(height r 1 false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact directEvenHighFace0 h p z g
    · intro _ _ b2; exact directEvenHighFace1 h g b2
    · intro _ b1 b2; exact directEvenHighFace2 h p z b1 b2
    · intro b0 b1; exact directEvenHighFace3 h p b0 b1
    · intro b0; exact directEvenHighFace4 h g b0
    · intro b0 _ _; exact directEvenHighFace5 h g b0
    · intro _ b1 b2; exact directEvenHighFace2 h p z b1 b2
    · intro b0 b1; exact directEvenHighFace3 h p b0 b1
    · intro _; exact directEvenHighFace6 h z g
    · intro _ _ _; exact directEvenHighFace6 h z g
    · intro _ b1 _; exact directEvenHighFace7 h p g b1
    · intro b0 b1; exact directEvenHighFace8 h z g b0 b1
    · intro b0; exact directEvenHighFace9 h p z g b0
    · intro b0 _ b2; exact directEvenHighFace10 h p z g b0 b2
    · intro _ b1 b2; exact directEvenHighFace2 h p z b1 b2
    · intro b0 b1; exact directEvenHighFace3 h p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenHighFace11 h p b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro _ _ _; exact directEvenHighFace13 h p g
    · intro b0 _; exact directEvenHighFace14 h p z b0
    · intro b0; exact directEvenHighFace4 h g b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro b0 _ _; exact directEvenHighFace15 h g b0
    · intro b0 _; exact directEvenHighFace14 h p z b0
    · intro b0; exact directEvenHighFace11 h p b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro _ b1 _; exact directEvenHighFace16 h p z g b1
    · intro b0 b1; exact directEvenHighFace8 h z g b0 b1
    · intro b0; exact directEvenHighFace11 h p b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro b0 _ _; exact directEvenHighFace17 h p z b0
    · intro b0 _; exact directEvenHighFace14 h p z b0

set_option maxHeartbeats 400000 in
private theorem directOddLowFace0 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 0)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, b0, g 3, p 0 3, p 1 0, p 2 0, p 3 0, z 0 0, z 0 4, z 1 0, z 2 0, z 2 1, z 2 5]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace1 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 0)
    (b1 : 0≤horizontal r 1 true)
    (b2 : 0≤height r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b1, b2, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace2 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 0)
    (b0 : height r 1 true≤1)
    (b1 : 2*r.T≤horizontal r 1 true)
    (b2 : 1≤height r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b0, b1, b2, g 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace3 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, p 1 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace4 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.den, h.regular.num, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace5 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤0)
    (b1 : 0≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddY, b0, b1, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace6 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b1, p 1 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace7 {r : Register}
    (h : Frame false r 1 true 0)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace8 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 2)
    (b1 : 0≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b1, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace9 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.num, h.regular.scale, b1, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace10 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2)
    (b0 : 4*r.T≤horizontal r 1 true)
    (b1 : 2≤height r 1 true) : False := by
  common_bounds [h.regular.scale, b0, b1, g 0, p 3 0, z 1 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace11 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 3)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddY, gap h 3 3 0 0, b0, g 5, g 6, p 3 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace12 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 3)
    (b0 : height r 1 true≤0)
    (b1 : 0≤horizontal r 1 true)
    (b2 : 0≤height r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, gap h 3 3 0 0, b0, b1, b2, g 6, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace13 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenY, h.regular.oddY, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace14 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace15 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b1, g 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace16 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, p 3 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace17 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤0) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace18 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤1)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddY, b0, b1, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace19 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b1, g 0, p 3 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace20 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2)
    (b0 : 4*r.T≤horizontal r 1 true)
    (b1 : 2≤height r 1 true) : False := by
  common_bounds [h.regular.scale, b0, b1, g 0, p 3 0, z 1 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace21 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (b0 : height r 1 true≤0) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b0, p 0 1, p 1 0, p 2 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace22 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (b0 : height r 1 true≤1) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b0, p 0 2, p 2 0, p 3 0, z 0 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFace23 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 3)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, g 0, p 3 0]

private theorem directOddLow {r : Register} (h : Frame false r 1 true 0) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r true 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 true<2*r.T*(height r 1 true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddLowFace0 h p z g b0
    · intro _ b1 b2; exact directOddLowFace1 h p g b1 b2
    · intro b0 b1 b2; exact directOddLowFace2 h p z g b0 b1 b2
    · intro b0 _; exact directOddLowFace3 h p z b0
    · intro b0; exact directOddLowFace4 h g b0
    · intro b0 b1 _; exact directOddLowFace5 h p g b0 b1
    · intro _ b1 _; exact directOddLowFace6 h p z b1
    · intro b0 _; exact directOddLowFace3 h p z b0
    · intro _; exact directOddLowFace7 h z g
    · intro _ b1 _; exact directOddLowFace8 h p g b1
    · intro _ b1 _; exact directOddLowFace9 h p g b1
    · intro b0 b1; exact directOddLowFace10 h p z g b0 b1
    · intro b0; exact directOddLowFace11 h p z g b0
    · intro b0 b1 b2; exact directOddLowFace12 h p z g b0 b1 b2
    · intro _ b1 _; exact directOddLowFace6 h p z b1
    · intro b0 _; exact directOddLowFace3 h p z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddLowFace13 h p b0
    · intro _ _ _; exact directOddLowFace14 h p g
    · intro _ b1 _; exact directOddLowFace15 h p g b1
    · intro b0 _; exact directOddLowFace16 h p z b0
    · intro b0; exact directOddLowFace4 h g b0
    · intro b0 _ _; exact directOddLowFace17 h g b0
    · intro b0 b1 _; exact directOddLowFace18 h p g b0 b1
    · intro b0 _; exact directOddLowFace16 h p z b0
    · intro b0; exact directOddLowFace13 h p b0
    · intro _ _ _; exact directOddLowFace7 h z g
    · intro _ b1 _; exact directOddLowFace19 h p z g b1
    · intro b0 b1; exact directOddLowFace20 h p z g b0 b1
    · intro b0; exact directOddLowFace13 h p b0
    · intro b0 _ _; exact directOddLowFace21 h p z b0
    · intro b0 _ _; exact directOddLowFace22 h p z b0
    · intro b0 _; exact directOddLowFace23 h p g b0

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace0 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (z : Inside false r 1 true 1 4)
    (g : Outside false r 1 true 1 3 0)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.scaleParity, b0, g 3, p 0 0, p 0 1, p 0 2, p 0 3, p 2 0, p 3 0, z 0 4, z 2 0, z 2 5]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace1 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 0)
    (b2 : 0≤height r 1 true) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b2, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace2 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, b1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace3 {r : Register}
    (h : Frame false r 1 true 1)
    (z : Inside false r 1 true 1 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace4 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace5 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (b0 : height r 1 true≤0) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace6 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (b0 : height r 1 true≤1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace7 {r : Register}
    (h : Frame false r 1 true 1)
    (z : Inside false r 1 true 1 4)
    (g : Outside false r 1 true 1 3 2) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace8 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 3)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, gap h 3 3 0 0, b0, g 5, g 6, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace9 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (b1 : 0≤horizontal r 1 true)
    (b2 : 0≤height r 1 true) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := h.regular.scaleParity
  have bd8 := gap h 3 3 0 0
  have bd9 := b1
  have bd10 := b2
  have bd11 := p 1 0
  have bd12 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace10 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (b0 : height r 1 true≤ -1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := p 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace11 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 0) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace12 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.oddParity, h.regular.oddSector.1, b1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFace13 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (z : Inside false r 1 true 1 4)
    (b0 : height r 1 true≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 1
  have bd9 := p 1 0
  have bd10 := p 2 0
  have bd11 := p 3 0
  have bd12 := z 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddle {r : Register} (h : Frame false r 1 true 1) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r true 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 true<2*r.T*(height r 1 true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddMiddleFace0 h p z g b0
    · intro _ _ b2; exact directOddMiddleFace1 h g b2
    · intro _ b1 _; exact directOddMiddleFace2 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace4 h g b0
    · intro b0 _ _; exact directOddMiddleFace5 h g b0
    · intro b0 _ _; exact directOddMiddleFace6 h g b0
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro _; exact directOddMiddleFace7 h z g
    · intro _ _ _; exact directOddMiddleFace7 h z g
    · intro _ b1 _; exact directOddMiddleFace2 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace8 h p g b0
    · intro _ b1 b2; exact directOddMiddleFace9 h p b1 b2
    · intro _ b1 _; exact directOddMiddleFace2 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro _ _ _; exact directOddMiddleFace11 h p g
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro b0 _ _; exact directOddMiddleFace5 h g b0
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro _ _ _; exact directOddMiddleFace7 h z g
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro b0 _ _; exact directOddMiddleFace13 h p z b0
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0

set_option maxHeartbeats 400000 in
private theorem directOddHighFace0 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 0)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, h.regular.scale, b0, g 3, p 0 0, p 0 1, p 0 2, p 0 3, p 3 0, z 0 0, z 0 1, z 0 2, z 0 3, z 0 4, z 1 0, z 2 0, z 2 4]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace1 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (b1 : 0≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, b1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace2 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 0)
    (b1 : 2*r.T≤horizontal r 1 true)
    (b2 : 1≤height r 1 true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace3 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 0)
    (b0 : 4*r.T≤horizontal r 1 true)
    (b1 : 2≤height r 1 true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, b1, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace4 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 1)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.den, h.regular.num, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace5 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 1)
    (b0 : height r 1 true≤1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace6 {r : Register}
    (h : Frame false r 1 true 2)
    (z : Inside false r 1 true 2 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, b0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace7 {r : Register}
    (h : Frame false r 1 true 2)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 2) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace8 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.num, h.regular.scale, b1, g 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace9 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 2)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.num, h.regular.oddParity, h.regular.scale, b0, g 0, p 3 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace10 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 3)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, h.regular.scale, gap h 3 3 (-1) 1, gap h 3 3 0 0, b0, g 0, g 6, g 7, p 0 0, p 0 1, p 0 2, p 0 3, p 3 0, z 0 0, z 0 5, z 1 0, z 2 0, z 2 4]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace11 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (b0 : height r 1 true≤1)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, b1, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace12 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (b0 : height r 1 true≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace13 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (b0 : height r 1 true≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace14 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.den, b1, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace15 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 0)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.den, h.regular.scale, b0, g 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace16 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (z : Inside false r 1 true 2 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, p 3 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFace17 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 2)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  common_bounds [h.regular.num, h.regular.scale, b0, g 0, p 3 0, z 2 0]

private theorem directOddHigh {r : Register} (h : Frame false r 1 true 2) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r true 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 true<2*r.T*(height r 1 true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddHighFace0 h p z g b0
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro _ b1 b2; exact directOddHighFace2 h p g b1 b2
    · intro b0 b1; exact directOddHighFace3 h p g b0 b1
    · intro b0; exact directOddHighFace4 h g b0
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro b0 _ _; exact directOddHighFace5 h g b0
    · intro b0 _; exact directOddHighFace6 h z b0
    · intro _; exact directOddHighFace7 h z g
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro _ b1 _; exact directOddHighFace8 h p g b1
    · intro b0 _; exact directOddHighFace9 h p z g b0
    · intro b0; exact directOddHighFace10 h p z g b0
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro b0 b1 _; exact directOddHighFace11 h p z b0 b1
    · intro b0 _; exact directOddHighFace6 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddHighFace12 h p b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace15 h p z g b0
    · intro b0; exact directOddHighFace4 h g b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace16 h p z b0
    · intro b0; exact directOddHighFace12 h p b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace17 h p z g b0
    · intro b0; exact directOddHighFace12 h p b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace16 h p z b0

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 6, p 0 5, p 2 0, z 0 3, z 3 0, z 3 5]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 0≤horizontal r (-1) false)
    (b2 : 0≤height r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace2 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) false)
    (b2 : 1≤height r (-1) false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, b0, b1, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace4 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 1)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Inside false r (-1) false 0 4)
    (b1 : 0≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, b1, p 2 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame false r (-1) false 0)
    (z : Inside false r (-1) false 0 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, b1, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Inside false r (-1) false 0 4)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, b1, p 2 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace8 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, gap h 3 2 0 0, b0, g 5, g 6, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace9 {r : Register}
    (h : Frame false r (-1) false 0)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 3) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace10 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 3)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.scale, b1, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace11 {r : Register}
    (h : Frame false r (-1) false 0)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 3)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.scale, b0, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace12 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenY, h.regular.oddY, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace13 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 0≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace14 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) false)
    (b2 : 1≤height r (-1) false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace15 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, b0, b1, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace16 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (b0 : height r (-1) false≤0) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, b0, p 0 1, p 1 0, p 2 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace17 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, p 2 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace18 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, b0, p 2 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFace19 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 3)
    (b0 : height r (-1) false≤0)
    (b1 : 0≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b0, b1, g 0, p 2 0, z 0 0]

private theorem reverseEvenLow {r : Register} (h : Frame false r (-1) false 0) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r false 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) false<2*r.T*(height r (-1) false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseEvenLowFace0 h p z g
    · intro _ b1 b2; exact reverseEvenLowFace1 h p g b1 b2
    · intro _ b1 b2; exact reverseEvenLowFace2 h p g b1 b2
    · intro b0 b1; exact reverseEvenLowFace3 h p g b0 b1
    · intro b0; exact reverseEvenLowFace4 h g b0
    · intro _ b1 _; exact reverseEvenLowFace5 h p z b1
    · intro _ b1 _; exact reverseEvenLowFace6 h z b1
    · intro b0 b1; exact reverseEvenLowFace7 h p z b0 b1
    · intro b0; exact reverseEvenLowFace8 h p g b0
    · intro _ b1 _; exact reverseEvenLowFace5 h p z b1
    · intro _ b1 _; exact reverseEvenLowFace6 h z b1
    · intro b0 b1; exact reverseEvenLowFace7 h p z b0 b1
    · intro _; exact reverseEvenLowFace9 h z g
    · intro _ b1 _; exact reverseEvenLowFace5 h p z b1
    · intro _ b1 _; exact reverseEvenLowFace10 h g b1
    · intro b0 _; exact reverseEvenLowFace11 h z g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro _ b1 _; exact reverseEvenLowFace13 h p g b1
    · intro _ b1 b2; exact reverseEvenLowFace14 h p g b1 b2
    · intro b0 b1; exact reverseEvenLowFace15 h p g b0 b1
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro b0 _ _; exact reverseEvenLowFace16 h p z b0
    · intro _ b1 _; exact reverseEvenLowFace17 h p z b1
    · intro b0 _; exact reverseEvenLowFace18 h p z b0
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro b0 _ _; exact reverseEvenLowFace16 h p z b0
    · intro _ b1 _; exact reverseEvenLowFace17 h p z b1
    · intro b0 _; exact reverseEvenLowFace18 h p z b0
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro b0 b1 _; exact reverseEvenLowFace19 h p z g b0 b1
    · intro _ b1 _; exact reverseEvenLowFace10 h g b1
    · intro b0 _; exact reverseEvenLowFace11 h z g b0

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (z : Inside false r (-1) false 1 4)
    (g : Outside false r (-1) false 1 3 0)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.scaleParity, b0, g 5, p 0 0, p 0 1, p 0 2, p 0 3, p 0 4, p 2 0, p 3 0, z 0 4, z 3 0, z 3 5]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (b1 : 0≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, b1, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace2 {r : Register}
    (h : Frame false r (-1) false 1)
    (z : Inside false r (-1) false 1 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, b1, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  common_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.2, b0, b1, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 1)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, b0, g 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (z : Inside false r (-1) false 1 4)
    (g : Outside false r (-1) false 1 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, gap h 3 2 0 0, b0, g 0, g 5, g 6, p 2 0, z 0 4, z 3 5]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame false r (-1) false 1)
    (z : Inside false r (-1) false 1 4)
    (g : Outside false r (-1) false 1 3 3) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace7 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace8 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 0)
    (b2 : 0≤height r (-1) false) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b2, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace9 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  common_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.2, h.regular.scaleParity, b0, b1, g 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace10 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (z : Inside false r (-1) false 1 4)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b0, p 0 1, p 1 0, p 2 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace11 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (z : Inside false r (-1) false 1 4)
    (b0 : height r (-1) false≤0) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, b0, p 0 2, p 1 0, p 2 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFace12 {r : Register}
    (h : Frame false r (-1) false 1)
    (z : Inside false r (-1) false 1 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, z 2 0]

private theorem reverseEvenMiddle {r : Register} (h : Frame false r (-1) false 1) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r false 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) false<2*r.T*(height r (-1) false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseEvenMiddleFace0 h p z g b0
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
    · intro b0; exact reverseEvenMiddleFace4 h p g b0
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
    · intro b0; exact reverseEvenMiddleFace5 h p z g b0
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
    · intro _; exact reverseEvenMiddleFace6 h z g
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseEvenMiddleFace7 h p g
    · intro _ _ b2; exact reverseEvenMiddleFace8 h g b2
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace9 h p g b0 b1
    · intro b0; exact reverseEvenMiddleFace10 h p z b0
    · intro b0 _ _; exact reverseEvenMiddleFace11 h p z b0
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 _; exact reverseEvenMiddleFace12 h z b0
    · intro b0; exact reverseEvenMiddleFace10 h p z b0
    · intro b0 _ _; exact reverseEvenMiddleFace11 h p z b0
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 _; exact reverseEvenMiddleFace12 h z b0
    · intro _; exact reverseEvenMiddleFace6 h z g
    · intro _ _ _; exact reverseEvenMiddleFace6 h z g
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 _; exact reverseEvenMiddleFace12 h z b0

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 0)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, b0, g 5, p 0 0, p 0 1, p 0 2, p 0 3, p 0 4, p 2 0, p 3 0, z 0 0, z 0 4, z 1 0, z 2 0, z 3 0, z 3 5]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (b1 : 0≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, p 1 0, p 2 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace2 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, p 1 0, p 2 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  common_bounds [h.regular.oddParity, h.regular.oddSize, h.regular.scaleParity, b0, b1, g 0, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 1)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, p 1 0, p 2 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, gap h 3 2 0 0, b0, g 5, g 6, p 2 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace7 {r : Register}
    (h : Frame false r (-1) false 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 3) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace8 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 3)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.scale, b1, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace9 {r : Register}
    (h : Frame false r (-1) false 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 3)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.scale, b0, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace10 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace11 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 0)
    (b1 : 0≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace12 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, p 2 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace13 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  common_bounds [h.regular.oddParity, h.regular.oddSize, h.regular.scaleParity, b0, b1, g 0, p 2 0, p 3 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace14 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 1)
    (b0 : height r (-1) false≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace15 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, p 2 0, z 0 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace16 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b0, g 0, p 0 1, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace17 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (b0 : height r (-1) false≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b0, p 0 2, p 1 0, p 2 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFace18 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 3)
    (b1 : 0≤horizontal r (-1) false) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 2 0, z 0 0, z 1 0]

private theorem reverseEvenHigh {r : Register} (h : Frame false r (-1) false 2) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r false 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) false<2*r.T*(height r (-1) false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseEvenHighFace0 h p z g b0
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace2 h p z b1
    · intro b0 b1; exact reverseEvenHighFace3 h p g b0 b1
    · intro b0; exact reverseEvenHighFace4 h g b0
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace2 h p z b1
    · intro b0 _; exact reverseEvenHighFace5 h p z b0
    · intro b0; exact reverseEvenHighFace6 h p z g b0
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace2 h p z b1
    · intro b0 _; exact reverseEvenHighFace5 h p z b0
    · intro _; exact reverseEvenHighFace7 h z g
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace8 h g b1
    · intro b0 _; exact reverseEvenHighFace9 h z g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseEvenHighFace10 h p g
    · intro _ b1 _; exact reverseEvenHighFace11 h p g b1
    · intro _ b1 _; exact reverseEvenHighFace12 h p z b1
    · intro b0 b1; exact reverseEvenHighFace13 h p z g b0 b1
    · intro b0; exact reverseEvenHighFace4 h g b0
    · intro b0 _ _; exact reverseEvenHighFace14 h g b0
    · intro _ b1 _; exact reverseEvenHighFace12 h p z b1
    · intro b0 _; exact reverseEvenHighFace15 h p z b0
    · intro b0; exact reverseEvenHighFace16 h p g b0
    · intro b0 _ _; exact reverseEvenHighFace17 h p z b0
    · intro _ b1 _; exact reverseEvenHighFace12 h p z b1
    · intro b0 _; exact reverseEvenHighFace15 h p z b0
    · intro _; exact reverseEvenHighFace7 h z g
    · intro _ b1 _; exact reverseEvenHighFace18 h p z g b1
    · intro _ b1 _; exact reverseEvenHighFace8 h g b1
    · intro b0 _; exact reverseEvenHighFace9 h z g b0

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace0 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 0) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 6, p 0 5, p 2 0, z 0 3, z 1 0, z 2 0, z 3 0, z 3 2, z 3 3, z 3 4]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace1 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b1, p 1 0, p 2 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace2 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace3 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, p 1 0, p 2 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace4 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 1)
    (b0 : height r (-1) true≤ -1) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace5 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b1, p 1 0, p 2 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace6 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 2)
    (b0 : height r (-1) true≤ -1) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, gap h 3 2 0 0, gap h 3 2 1 1, b0, g 6, g 7, p 0 0, p 0 5, p 2 0, z 0 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace7 {r : Register}
    (h : Frame false r (-1) true 0)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 3) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace8 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, g 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace9 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b1, g 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace10 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace11 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (b0 : 4*r.T≤horizontal r (-1) true)
    (b1 : 2≤height r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSize, h.regular.scaleParity, b0, b1, g 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace12 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 1)
    (b0 : height r (-1) true≤0) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace13 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b1, p 2 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace14 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, b0, p 2 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace15 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b0 : height r (-1) true≤ -1) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b0, p 0 2, p 2 0, p 3 0, z 0 0, z 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace16 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b0 : height r (-1) true≤0) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, b0, p 0 3, p 3 0, z 0 0, z 1 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFace17 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 3)
    (b0 : height r (-1) true≤0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, b0, b1, g 0, p 2 0, z 0 0]

private theorem reverseOddLow {r : Register} (h : Frame false r (-1) true 0) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r true 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) true<2*r.T*(height r (-1) true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddLowFace0 h p z g
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 b2; exact reverseOddLowFace2 h p g b1 b2
    · intro b0 _; exact reverseOddLowFace3 h p z b0
    · intro b0; exact reverseOddLowFace4 h g b0
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 _; exact reverseOddLowFace5 h p z b1
    · intro b0 _; exact reverseOddLowFace3 h p z b0
    · intro b0; exact reverseOddLowFace6 h p z g b0
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 _; exact reverseOddLowFace5 h p z b1
    · intro b0 _; exact reverseOddLowFace3 h p z b0
    · intro _; exact reverseOddLowFace7 h z g
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 _; exact reverseOddLowFace5 h p z b1
    · intro b0 _; exact reverseOddLowFace3 h p z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddLowFace8 h p g
    · intro _ b1 _; exact reverseOddLowFace9 h p g b1
    · intro _ b1 b2; exact reverseOddLowFace10 h p g b1 b2
    · intro b0 b1; exact reverseOddLowFace11 h p g b0 b1
    · intro b0; exact reverseOddLowFace4 h g b0
    · intro b0 _ _; exact reverseOddLowFace12 h g b0
    · intro _ b1 _; exact reverseOddLowFace13 h p z b1
    · intro b0 _; exact reverseOddLowFace14 h p z b0
    · intro b0; exact reverseOddLowFace15 h p z b0
    · intro b0 _ _; exact reverseOddLowFace16 h p z b0
    · intro _ b1 _; exact reverseOddLowFace13 h p z b1
    · intro b0 _; exact reverseOddLowFace14 h p z b0
    · intro _; exact reverseOddLowFace7 h z g
    · intro b0 b1 _; exact reverseOddLowFace17 h p z g b0 b1
    · intro _ b1 _; exact reverseOddLowFace13 h p z b1
    · intro b0 _; exact reverseOddLowFace14 h p z b0

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 0) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 6, p 0 5, p 1 0, p 2 0, z 0 3, z 3 0, z 3 4]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, b1, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace2 {r : Register}
    (h : Frame false r (-1) true 1)
    (z : Inside false r (-1) true 1 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, b1, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame false r (-1) true 1)
    (z : Inside false r (-1) true 1 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, b0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 1)
    (b0 : height r (-1) true≤ -1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := g 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 2)
    (b0 : height r (-1) true≤ -1) : False := by
  common_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, gap h 3 2 0 0, gap h 3 2 1 1, b0, g 0, g 6, g 7, p 0 5, p 2 0, z 0 3]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame false r (-1) true 1)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 3) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0) : False := by
  common_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, g 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace8 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0)
    (b1 : 0≤horizontal r (-1) true)
    (b2 : 0≤height r (-1) true) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, b1, b2, g 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace9 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.scaleParity, b1, b2, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace10 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0)
    (b0 : 4*r.T≤horizontal r (-1) true)
    (b1 : 2≤height r (-1) true) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, b0, b1, g 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace11 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (b0 : height r (-1) true≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 3
  have bd9 := p 1 0
  have bd10 := p 2 0
  have bd11 := p 3 0
  have bd12 := z 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace12 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (b0 : height r (-1) true≤ -1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 2
  have bd9 := p 2 0
  have bd10 := p 3 0
  have bd11 := z 0 0
  have bd12 := z 1 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace13 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (b0 : height r (-1) true≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 3
  have bd9 := p 2 0
  have bd10 := p 3 0
  have bd11 := z 0 0
  have bd12 := z 1 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFace14 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 3)
    (b0 : height r (-1) true≤0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenSector.1, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, b0, b1, g 0, p 2 0, z 0 0]

private theorem reverseOddMiddle {r : Register} (h : Frame false r (-1) true 1) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r true 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) true<2*r.T*(height r (-1) true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddMiddleFace0 h p z g
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro b0; exact reverseOddMiddleFace4 h g b0
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro b0; exact reverseOddMiddleFace5 h p z g b0
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro _; exact reverseOddMiddleFace6 h z g
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddMiddleFace7 h p g
    · intro _ b1 b2; exact reverseOddMiddleFace8 h p g b1 b2
    · intro _ b1 b2; exact reverseOddMiddleFace9 h p g b1 b2
    · intro b0 b1; exact reverseOddMiddleFace10 h p g b0 b1
    · intro b0; exact reverseOddMiddleFace4 h g b0
    · intro b0 _ _; exact reverseOddMiddleFace11 h p z b0
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro b0; exact reverseOddMiddleFace12 h p z b0
    · intro b0 _ _; exact reverseOddMiddleFace13 h p z b0
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro _; exact reverseOddMiddleFace6 h z g
    · intro b0 b1 _; exact reverseOddMiddleFace14 h p z g b0 b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace0 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0) : False := by
  common_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, g 0, g 6, p 0 5, p 1 0, p 2 0, p 3 0, z 0 3, z 1 0, z 2 0, z 3 0, z 3 3, z 3 4, z 3 5]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace1 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 2 0, z 0 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace2 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, b2, g 0, p 3 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace3 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, g 0, p 3 0, z 0 0, z 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace4 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 1)
    (b0 : height r (-1) true≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace5 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, p 1 0, p 2 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace6 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, b2, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace7 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (b0 : 4*r.T≤horizontal r (-1) true)
    (b1 : 2≤height r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, b1, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace8 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 2)
    (b0 : height r (-1) true≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, gap h 3 2 0 0, b0, g 5, g 6, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace9 {r : Register}
    (h : Frame false r (-1) true 2)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 3) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, g 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace10 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (b0 : height r (-1) true≤ -1) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace11 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace12 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 2 0, z 0 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace13 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b0, p 2 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace14 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 1)
    (b0 : height r (-1) true≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, b0, g 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace15 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, p 2 0, z 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace16 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (b0 : height r (-1) true≤0) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, b0, p 0 1, p 1 0, p 2 0, p 3 0, z 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace17 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 2)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, b1, g 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFace18 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 3)
    (b1 : 0≤horizontal r (-1) true) : False := by
  common_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, b1, g 0, p 2 0, z 3 0]

private theorem reverseOddHigh {r : Register} (h : Frame false r (-1) true 2) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r true 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) true<2*r.T*(height r (-1) true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddHighFace0 h p z g
    · intro _ b1 _; exact reverseOddHighFace1 h p z g b1
    · intro _ b1 b2; exact reverseOddHighFace2 h p z g b1 b2
    · intro b0 _; exact reverseOddHighFace3 h p z g b0
    · intro b0; exact reverseOddHighFace4 h g b0
    · intro _ b1 _; exact reverseOddHighFace5 h p z b1
    · intro _ b1 b2; exact reverseOddHighFace6 h p b1 b2
    · intro b0 b1; exact reverseOddHighFace7 h p b0 b1
    · intro b0; exact reverseOddHighFace8 h p g b0
    · intro _ b1 _; exact reverseOddHighFace5 h p z b1
    · intro _ b1 b2; exact reverseOddHighFace6 h p b1 b2
    · intro b0 b1; exact reverseOddHighFace7 h p b0 b1
    · intro _; exact reverseOddHighFace9 h z g
    · intro _ b1 _; exact reverseOddHighFace5 h p z b1
    · intro _ b1 b2; exact reverseOddHighFace6 h p b1 b2
    · intro b0 b1; exact reverseOddHighFace7 h p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro _ b1 _; exact reverseOddHighFace11 h p g b1
    · intro _ b1 _; exact reverseOddHighFace12 h p z g b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro b0 _ _; exact reverseOddHighFace14 h g b0
    · intro _ b1 _; exact reverseOddHighFace15 h p z b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro b0 _ _; exact reverseOddHighFace16 h p z b0
    · intro _ b1 _; exact reverseOddHighFace17 h p g b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro _ b1 _; exact reverseOddHighFace18 h p z g b1
    · intro _ b1 _; exact reverseOddHighFace15 h p z b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0

/-- The sign holds for all denominators and both checkerboards. -/
theorem positive (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Frame false r e par sec)
    (sg : e=1 ∨ e= -1) :
    let P := fun i => (shape false r e i).contains r par sec
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r e par<2*r.T*height r e par := by
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentSharedGrade
