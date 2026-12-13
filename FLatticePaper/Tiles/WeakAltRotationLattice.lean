import FLatticePaper.Tiles.JointAltV1
import FLatticePaper.Tiles.LPiecesGeneric

/-! Lattice compatibility under alternate rotation. -/

namespace FLatticePaper.Tiles.JointAltV1

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily
open JointRot (RawRot rotR dotS_add dotS_mulI)

/-- A period comparison on a field transports along its raw quarter-turn. -/
theorem lattice_of_raw_turn {o oR : PartialOdometer} {c γ u a : Site}
    (hrot : RawRot o oR c γ)
    (he : (u.1 + u.2) % 2 = 0)
    (hstep : LatticeSelfCompatible o (mulI u) a) :
    LatticeSelfCompatible oR u (rotR a - CornerValues.ellOf u) := by
  obtain ⟨k, hk⟩ := hrot
  obtain ⟨b, hb⟩ := hstep
  refine ⟨b + dotS a c - h0 u + dotS γ u, ?_⟩
  intro x hx hxu
  obtain ⟨hy, hv⟩ := hk x hx
  obtain ⟨hyu, hvu⟩ := hk (x + u) hxu
  have hlin : mulI (x + u) + c = (mulI x + c) + mulI u := by
    ext <;> simp [mulI] <;> ring
  rw [hlin] at hyu hvu
  have ho := hb (mulI x + c) hy hyu
  have hquad := CornerValues.h0_shift x u he
  change h0 (x + u) = h0 x + (CornerValues.ellOf u).1 * x.1 +
    (CornerValues.ellOf u).2 * x.2 + h0 u at hquad
  rw [dotS_add, dotS_mulI] at ho
  rw [dotS_add] at hvu
  simp only [dotS, Prod.fst_sub, Prod.snd_sub] at ho hv hvu ⊢
  linarith

/-- Rotation exchanges the two lattice comparisons of the even weak alternate
with those of the odd weak alternate at the swapped word. -/
theorem odd_lattice_of_even_raw_rotation (w : Word) (o oR : PartialOdometer) (c γ : Site)
    (hrot : RawRot o oR c γ) (h : AltLatticeEven w o) :
    AltLatticeOdd (Standard.swapW w) oR := by
  let q := (parentsAt w).current .even
  let p := (parentsAt (Standard.swapW w)).current .odd
  have hq := (parentsAt_valid w).current_even_parity
  have hp : p = ⟨(q.den - q.num) / 2, (q.den + q.num) / 2⟩ := by
    change q.Even at hq
    exact (SeamSymm.current_swap w).2.trans (Standard.rotate_eq_of_even hq)
  change (q.num + q.den) % 2 = 0 at hq
  have hv1 : mulI (texV1Odd p) = texV2 q := by
    rw [hp]
    ext <;> simp [texV1Odd, texV2, mulI] <;> omega
  have hv2 : mulI (texV2 p) = -texV1Even q := by
    rw [hp]
    ext <;> simp [texV2, texV1Even, mulI] <;> omega
  have ha1 : rotR (offsetA q.num q.den true) - CornerValues.ellOf (texV1Odd p) = 0 := by
    rw [hp]
    ext <;> simp [rotR, offsetA, CornerValues.ellOf, texV1Odd] <;> omega
  have ha2 : rotR (0 : Site) - CornerValues.ellOf (texV2 p) = offsetA p.num p.den true := by
    ext <;> simp [rotR, offsetA, CornerValues.ellOf, texV2] <;> omega
  obtain ⟨h1, h2⟩ := h
  change LatticeSelfCompatible o (texV1Even q) 0 at h1
  change LatticeSelfCompatible o (texV2 q) (offsetA q.num q.den true) at h2
  have h2forward : LatticeSelfCompatible o (mulI (texV1Odd p)) (offsetA q.num q.den true) := by
    rwa [hv1]
  have h1back : LatticeSelfCompatible o (mulI (texV2 p)) 0 := by
    rw [hv2]
    obtain ⟨b, hb⟩ := h1
    exact ⟨_, by simpa only [neg_zero] using LPiecesGeneric.compat_neg o (texV1Even q) 0 b hb⟩
  have hpv1 : ((texV1Odd p).1 + (texV1Odd p).2) % 2 = 0 := by
    simp [texV1Odd]
  have hpv2 : ((texV2 p).1 + (texV2 p).2) % 2 = 0 := by
    simp [texV2]
    omega
  change LatticeSelfCompatible oR (texV1Odd p) 0 ∧
    LatticeSelfCompatible oR (texV2 p) (offsetA p.num p.den true)
  exact ⟨ha1 ▸ lattice_of_raw_turn hrot hpv1 h2forward,
    ha2 ▸ lattice_of_raw_turn hrot hpv2 h1back⟩

end FLatticePaper.Tiles.JointAltV1
