import FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSites
import FLatticePaper.Tiles.CorrectedRegisterFaces

/-! Physical determinant inequalities for every polygon of the pure corrected comparison. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSitesPolygons

open CorrectedRegisterDiagram CorrectedRegisterFaces CorrectedLevelTests CorrectedFiniteFaces
open BaseCorrectedTwoTwoLongEvenSites (Frame test contains)

private theorem probe_ext {u v : Probe} (w : u.w=v.w) (q : u.v=v.v) (a : u.width=v.width) (k : u.slope=v.slope) : u=v := by
  cases u; cases v; simp_all

private theorem agrees {l v : Line} (eq : l=v) : l.holds ↔ (Test.line 4 v).holds := by
  subst v; cases l <;> rfl

def measured (r : Register) : ℕ → ℕ → Probe
  | 0, 0 => ⟨(2*r.n+r.Y),(-r.d-r.n+r.X),(r.M+r.T+r.S),1⟩
  | 0, 1 => ⟨(-r.M-2*r.T-2*r.S+r.d-r.n+r.Y),(r.d+r.X-1),(r.M+r.T+r.S),1⟩
  | 0, 2 => ⟨(r.X),(r.Y),(r.M+2*r.T+2*r.S),1⟩
  | 0, 3 => ⟨(-r.M-r.T-r.S-r.n+r.X),(r.d+r.n+r.Y-1),(r.M+2*r.T+2*r.S),1⟩
  | 9, 0 => ⟨(-r.M+2*r.n+r.Y+1),(r.T+r.S-r.d-r.n+r.X),(r.M+r.T+r.S),1⟩
  | 9, 1 => ⟨(-2*r.M-2*r.T-2*r.S+r.d-r.n+r.Y+1),(r.T+r.S+r.d+r.X-1),(r.M+r.T+r.S),1⟩
  | 9, 2 => ⟨(r.T+r.S+r.X),(-r.M+r.Y+1),(r.M+2*r.T+2*r.S),1⟩
  | 9, 3 => ⟨(-r.M-r.n+r.X),(-r.M+r.d+r.n+r.Y),(r.M+2*r.T+2*r.S),1⟩
  | 1, 0 => ⟨(-r.M+2*r.n+r.Y),(-r.M-r.d-r.n+r.X),(r.T+r.S),1⟩
  | 1, 1 => ⟨(-r.M-2*r.T-2*r.S+r.d-r.n+r.Y),(-r.M+r.d+r.X-1),(r.T+r.S),1⟩
  | 1, 2 => ⟨(-r.M+r.X),(-r.M+r.Y),(2*r.T+2*r.S),1⟩
  | 1, 3 => ⟨(-r.M-r.T-r.S-r.n+r.X),(-r.M+r.d+r.n+r.Y-1),(2*r.T+2*r.S),1⟩
  | 2, 0 => ⟨(-r.M+2*r.n+r.Y+1),(r.T+r.S-r.d-r.n+r.X),(r.T+r.S),1⟩
  | 2, 1 => ⟨(-r.M-2*r.T-2*r.S+r.d-r.n+r.Y+1),(r.T+r.S+r.d+r.X-1),(r.T+r.S),1⟩
  | 2, 2 => ⟨(r.T+r.S+r.X),(-r.M+r.Y+1),(2*r.T+2*r.S),1⟩
  | 2, 3 => ⟨(-r.n+r.X),(-r.M+r.d+r.n+r.Y),(2*r.T+2*r.S),1⟩
  | 3, 0 => ⟨(2*r.n+r.Y-1),(-r.T-r.d-r.n+r.X),(r.M),0⟩
  | 3, 1 => ⟨(-r.M+r.d-r.n+r.Y-1),(-r.T+r.d+r.X),(r.M),0⟩
  | 3, 2 => ⟨(-r.T+r.X),(r.Y-1),(r.M),0⟩
  | 3, 3 => ⟨(-r.M-r.T-r.S-r.n+r.X),(r.d+r.n+r.Y-1),(r.M),0⟩
  | 4, 0 => ⟨(-r.M-2*r.T-2*r.S+2*r.n+r.Y+1),(r.T+r.S-r.d-r.n+r.X-1),(r.M),0⟩
  | 4, 1 => ⟨(-2*r.M-2*r.T-2*r.S+r.d-r.n+r.Y+1),(r.T+r.S+r.d+r.X-1),(r.M),0⟩
  | 4, 2 => ⟨(r.T+r.S+r.X-1),(-r.M-2*r.T-2*r.S+r.Y+1),(r.M),0⟩
  | 4, 3 => ⟨(-r.M+r.T-r.n+r.X-1),(-r.M-2*r.T-2*r.S+r.d+r.n+r.Y+1),(r.M),0⟩
  | 7, 0 => ⟨(-2*r.T+2*r.n+r.Y),(-r.d-r.n+r.X-1),(r.M-r.T),-1⟩
  | 7, 1 => ⟨(-r.M-2*r.T-2*r.S+r.d-r.n+r.Y),(r.d+r.X-1),(r.M-r.T),-1⟩
  | 7, 2 => ⟨(r.X-1),(-2*r.T+r.Y),(r.M),0⟩
  | 7, 3 => ⟨(-r.M+r.T-r.n+r.X-1),(-2*r.T+r.d+r.n+r.Y+1),(r.M),0⟩
  | 8, 0 => ⟨(-r.M+2*r.n+r.Y-1),(-r.T-r.d-r.n+r.X),(r.M-r.T),-1⟩
  | 8, 1 => ⟨(-2*r.M-2*r.S+r.d-r.n+r.Y-1),(-r.T+r.d+r.X),(r.M-r.T),-1⟩
  | 8, 2 => ⟨(-r.T+r.X),(-r.M+r.Y-1),(r.M),0⟩
  | 8, 3 => ⟨(-r.M-r.n+r.X),(-r.M+r.d+r.n+r.Y),(r.M),0⟩
  | _, _ => ⟨0,0,0,0⟩

private theorem valid0 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 0 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 0 3).w≤(measured r 0 2).w+8
    norm_num [measured]; omega
  · change (measured r 0 1).w≤(measured r 0 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon0 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 0).probe r false 2) ↔
      ∀ j : Fin 4, (test r 0 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 0).probe r false 2 j = measured r 0 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid0 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

private theorem valid9 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 9 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 9 3).w≤(measured r 9 2).w+8
    norm_num [measured]; omega
  · change (measured r 9 1).w≤(measured r 9 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon9 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 9).probe r false 2) ↔
      ∀ j : Fin 4, (test r 9 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 9).probe r false 2 j = measured r 9 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid9 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

private theorem valid1 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 1 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 1 3).w≤(measured r 1 2).w+8
    norm_num [measured]; omega
  · change (measured r 1 1).w≤(measured r 1 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon1 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 1).probe r false 2) ↔
      ∀ j : Fin 4, (test r 1 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 1).probe r false 2 j = measured r 1 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid1 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

private theorem valid2 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 2 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 2 3).w≤(measured r 2 2).w+8
    norm_num [measured]; omega
  · change (measured r 2 1).w≤(measured r 2 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon2 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 2).probe r false 2) ↔
      ∀ j : Fin 4, (test r 2 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 2).probe r false 2 j = measured r 2 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid2 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

private theorem valid3 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 3 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 3 3).w≤(measured r 3 2).w+8
    norm_num [measured]; omega
  · change (measured r 3 1).w≤(measured r 3 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon3 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 3).probe r false 2) ↔
      ∀ j : Fin 4, (test r 3 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 3).probe r false 2 j = measured r 3 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid3 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

private theorem valid4 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 4 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 4 3).w≤(measured r 4 2).w+8
    norm_num [measured]; omega
  · change (measured r 4 1).w≤(measured r 4 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon4 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 4).probe r false 2) ↔
      ∀ j : Fin 4, (test r 4 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 4).probe r false 2 j = measured r 4 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid4 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

private theorem valid7 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 7 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 7 3).w≤(measured r 7 2).w+8
    norm_num [measured]; omega
  · change (measured r 7 1).w≤(measured r 7 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon7 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 7).probe r false 2) ↔
      ∀ j : Fin 4, (test r 7 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 7).probe r false 2 j = measured r 7 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid7 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

private theorem valid8 (r : Register) (h : Frame r) :
    Fits (fun j : Fin 4 => measured r 8 j.val) := by
  have f0 := h.f0
  have f1 := h.f1
  have f2 := h.f2
  have f3 := h.f3
  have f4 := h.f4
  have f5 := h.f5
  have f6 := h.f6
  have f7 := h.f7
  have f8 := h.f8
  have f9 := h.f9
  have f10 := h.f10
  have f11 := h.f11
  constructor
  · change (measured r 8 3).w≤(measured r 8 2).w+8
    norm_num [measured]; omega
  · change (measured r 8 1).w≤(measured r 8 0).w+8
    norm_num [measured]; omega
  · intro j; fin_cases j <;> norm_num [measured] <;> omega
  · intro j; fin_cases j <;> norm_num [measured,low,high] <;> omega

theorem polygon8 (r : Register) (h : Frame r) :
    CorrectedRegisterFaces.exact ((corrected r false 1 true 8).probe r false 2) ↔
      ∀ j : Fin 4, (test r 8 j.val).holds := by
  have desc (j : Fin 4) : (corrected r false 1 true 8).probe r false 2 j = measured r 8 j.val := by
    fin_cases j <;> apply probe_ext <;>
      norm_num [corrected,Shape.probe,orientation,bias,displacement,FLatticePaper.Farey.mulI,measured,Prod.smul_mk,Fin.ext_iff] <;> ring
  rw [funext desc,exact_iff _ (valid8 r h)]
  apply forall_congr'; intro j
  fin_cases j <;> apply agrees <;> norm_num [measured,Probe.line] <;> omega

theorem part0 (r : Register) (h : Frame r) : contains r 0 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 0).probe r false 2) := by
  rw [polygon0 r h]
  rfl

theorem part9 (r : Register) (h : Frame r) : contains r 9 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 9).probe r false 2) := by
  rw [polygon9 r h]
  rfl

theorem part1 (r : Register) (h : Frame r) : contains r 1 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 1).probe r false 2) := by
  rw [polygon1 r h]
  rfl

theorem part2 (r : Register) (h : Frame r) : contains r 2 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 2).probe r false 2) := by
  rw [polygon2 r h]
  rfl

theorem part3 (r : Register) (h : Frame r) : contains r 3 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 3).probe r false 2) := by
  rw [polygon3 r h]
  rfl

theorem part4 (r : Register) (h : Frame r) : contains r 4 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 4).probe r false 2) := by
  rw [polygon4 r h]
  rfl

theorem part7 (r : Register) (h : Frame r) : contains r 7 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 7).probe r false 2) := by
  rw [polygon7 r h]
  rfl

theorem part8 (r : Register) (h : Frame r) : contains r 8 ↔ CorrectedRegisterFaces.exact ((corrected r false 1 true 8).probe r false 2) := by
  rw [polygon8 r h]
  rfl

theorem part10 (r : Register)  : contains r 10 ↔ 0 ≤ (r.X-1) ∧ 0 ≤ (r.d-r.X) ∧ 0 ≤ (-r.M-2*r.T+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-r.Y-1) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 10 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (r.X-1) at c0
    have c1 := h 1
    change 0 ≤ (r.d-r.X) at c1
    have c2 := h 2
    change 0 ≤ (-r.M-2*r.T+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.M+2*r.T+2*r.S-r.Y-1) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part11 (r : Register)  : contains r 11 ↔ 0 ≤ (-r.M+r.d-r.n+r.X-1) ∧ 0 ≤ (r.M+r.n-r.X) ∧ 0 ≤ (-2*r.T+2*r.d+r.Y) ∧ 0 ≤ (r.M+2*r.T+2*r.S-2*r.d-r.Y-1) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 11 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.M+r.d-r.n+r.X-1) at c0
    have c1 := h 1
    change 0 ≤ (r.M+r.n-r.X) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.T+2*r.d+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (r.M+2*r.T+2*r.S-2*r.d-r.Y-1) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part12 (r : Register)  : contains r 12 ↔ 0 ≤ (r.X) ∧ 0 ≤ (-r.X) ∧ 0 ≤ (r.Y) ∧ 0 ≤ (-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 12 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (r.X) at c0
    have c1 := h 1
    change 0 ≤ (-r.X) at c1
    have c2 := h 2
    change 0 ≤ (r.Y) at c2
    have c3 := h 3
    change 0 ≤ (-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part13 (r : Register)  : contains r 13 ↔ 0 ≤ (-r.d+r.n+r.X) ∧ 0 ≤ (r.d-r.n-r.X) ∧ 0 ≤ (-2*r.d+r.Y) ∧ 0 ≤ (2*r.d-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 13 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.d+r.n+r.X) at c0
    have c1 := h 1
    change 0 ≤ (r.d-r.n-r.X) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.d+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.d-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part14 (r : Register)  : contains r 14 ↔ 0 ≤ (-r.d+r.X) ∧ 0 ≤ (r.d-r.X) ∧ 0 ≤ (-r.d+r.n+r.Y) ∧ 0 ≤ (r.d-r.n-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 14 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.d+r.X) at c0
    have c1 := h 1
    change 0 ≤ (r.d-r.X) at c1
    have c2 := h 2
    change 0 ≤ (-r.d+r.n+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (r.d-r.n-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part15 (r : Register)  : contains r 15 ↔ 0 ≤ (-r.d-r.n+r.X) ∧ 0 ≤ (r.d+r.n-r.X) ∧ 0 ≤ (2*r.n+r.Y) ∧ 0 ≤ (-2*r.n-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 15 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.d-r.n+r.X) at c0
    have c1 := h 1
    change 0 ≤ (r.d+r.n-r.X) at c1
    have c2 := h 2
    change 0 ≤ (2*r.n+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (-2*r.n-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part16 (r : Register)  : contains r 16 ↔ 0 ≤ (-2*r.d+r.X) ∧ 0 ≤ (2*r.d-r.X) ∧ 0 ≤ (-2*r.d+2*r.n+r.Y) ∧ 0 ≤ (2*r.d-2*r.n-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 16 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-2*r.d+r.X) at c0
    have c1 := h 1
    change 0 ≤ (2*r.d-r.X) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.d+2*r.n+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.d-2*r.n-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part17 (r : Register)  : contains r 17 ↔ 0 ≤ (-r.M+2*r.d-r.n+r.X-1) ∧ 0 ≤ (r.M-2*r.d+r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d-r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d+r.n-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 17 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.M+2*r.d-r.n+r.X-1) at c0
    have c1 := h 1
    change 0 ≤ (r.M-2*r.d+r.n-r.X+1) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d-r.n+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d+r.n-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part18 (r : Register)  : contains r 18 ↔ 0 ≤ (-r.M+r.d+r.X-1) ∧ 0 ≤ (r.M-r.d-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+r.d-r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-r.d+r.n-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 18 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.M+r.d+r.X-1) at c0
    have c1 := h 1
    change 0 ≤ (r.M-r.d-r.X+1) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.M-2*r.T-2*r.S+r.d-r.n+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.M+2*r.T+2*r.S-r.d+r.n-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part19 (r : Register)  : contains r 19 ↔ 0 ≤ (-r.M+r.d-r.n+r.X-1) ∧ 0 ≤ (r.M-r.d+r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+2*r.d+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-2*r.d-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 19 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.M+r.d-r.n+r.X-1) at c0
    have c1 := h 1
    change 0 ≤ (r.M-r.d+r.n-r.X+1) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.M-2*r.T-2*r.S+2*r.d+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.M+2*r.T+2*r.S-2*r.d-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part20 (r : Register)  : contains r 20 ↔ 0 ≤ (-r.M+r.d-2*r.n+r.X-1) ∧ 0 ≤ (r.M-r.d+2*r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d+r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d-r.n-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 20 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.M+r.d-2*r.n+r.X-1) at c0
    have c1 := h 1
    change 0 ≤ (r.M-r.d+2*r.n-r.X+1) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d+r.n+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d-r.n-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem part21 (r : Register)  : contains r 21 ↔ 0 ≤ (-r.M-r.n+r.X-1) ∧ 0 ≤ (r.M+r.n-r.X+1) ∧ 0 ≤ (-2*r.M-2*r.T-2*r.S+r.d+r.n+r.Y) ∧ 0 ≤ (2*r.M+2*r.T+2*r.S-r.d-r.n-r.Y) := by
  constructor
  · intro h
    change ∀ j : Fin 4, (test r 21 j.val).holds at h
    have c0 := h 0
    change 0 ≤ (-r.M-r.n+r.X-1) at c0
    have c1 := h 1
    change 0 ≤ (r.M+r.n-r.X+1) at c1
    have c2 := h 2
    change 0 ≤ (-2*r.M-2*r.T-2*r.S+r.d+r.n+r.Y) at c2
    have c3 := h 3
    change 0 ≤ (2*r.M+2*r.T+2*r.S-r.d-r.n-r.Y) at c3
    exact ⟨c0, c1, c2, c3⟩
  · intro h j
    change Fin 4 at j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

end FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSitesPolygons
