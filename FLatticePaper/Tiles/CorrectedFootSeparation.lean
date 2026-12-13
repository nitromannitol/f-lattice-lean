import FLatticePaper.Tiles.CorrectedPhysicalCoverage

/-! Separation of the two completed stem rows and their bridges in a corrected child. -/

namespace FLatticePaper.Tiles.CorrectedFootSeparation

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedLevelTests CorrectedRegisterDiagram CorrectedDomainLattice CorrectedRegisterWords
open CorrectedWordCoverage CorrectedPlacedDiagram CorrectedEvenPlacement CorrectedPlacementFrames

private theorem signed_distance (q : Probe) (rev : Bool) (h : (q.line rev).holds) :
    -4 ≤ (if rev then -q.w else q.w) := by
  cases rev <;> by_cases hs : q.slope=0 <;>
    simp only [Probe.line,hs,↓reduceIte,Bool.false_eq_true,Line.holds] at h ⊢
  all_goals omega

private theorem upper (s : Shape) (r : Register) (par : Bool) (sec : Fin 3) (h : s.contains r par sec) :
    r.Y + (displacement r (bias par sec 1)).2 ≤ s.corner.2+s.b.2+s.extraB.2+4 := by
  have H := signed_distance (s.probe r par sec 1) true (h 1)
  change -4 ≤ -(r.Y-s.corner.2+(displacement r (bias par sec 1)).2-s.b.2-s.extraB.2) at H
  omega

private theorem lower (s : Shape) (r : Register) (par : Bool) (sec : Fin 3) (h : s.contains r par sec) :
    s.corner.2-4 ≤ r.Y+(displacement r (bias par sec 0)).2 := by
  have H := signed_distance (s.probe r par sec 0) false (h 0)
  change -4 ≤ r.Y-s.corner.2+(displacement r (bias par sec 0)).2 at H
  omega

private theorem bias_diff (r : Register) (one par : Bool) (sec : Fin 3) (h : Regular r one sec) :
    (displacement r (bias par sec 0)).2-(displacement r (bias par sec 1)).2 ≤ 2*r.d := by
  have n := h.num
  have d := h.den
  cases par <;> fin_cases sec <;> norm_num [bias,displacement] <;> omega

private abbrev positive (i : ℕ) := i=3 ∨ i=5
private abbrev negative (j : ℕ) := j=4 ∨ j=6

private theorem separated {r : Register} {one par : Bool} {sec : Fin 3} (h : Regular r one sec)
    (a b : Shape) (gap : a.corner.2+a.b.2+a.extraB.2+2*r.d+8 < b.corner.2)
    (ha : a.contains r par sec) (hb : b.contains r par sec) : False := by
  have top := upper _ _ _ _ ha
  have bottom := lower _ _ _ _ hb
  have step := bias_diff r one par sec h
  omega

private theorem clearance (r : Register) (one long : Bool) (e : ℤ) (sec : Fin 3) (h : Regular r one sec)
    (sign : e=1 ∨ e= -1) (i j : ℕ) (hi : positive i) (hj : negative j) :
    let a := CorrectedRegisterDiagram.corrected r one e long i
    let b := CorrectedRegisterDiagram.corrected r one e long j
    a.corner.2+a.b.2+a.extraB.2+2*r.d+8 < b.corner.2 := by
  have n := h.num
  have d := h.den
  have scale := h.scale
  have run := h.run
  have p := h.oddSize
  have q := h.evenSize
  cases one <;> cases long <;> rcases sign with rfl|rfl <;> rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  all_goals (norm_num [CorrectedRegisterDiagram.corrected,orientation] at p q ⊢; omega)

/-- No standard subtile on the positive side can meet a standard subtile on the negative
side in an ordinary register. This includes the exterior full odd copy attached to each stem row. -/
theorem disjoint (r : Register) (one long par : Bool) (e : ℤ) (sec : Fin 3) (h : Regular r one sec)
    (sign : e=1 ∨ e= -1) (i j : ℕ) (hi : positive i) (hj : negative j) :
    (CorrectedRegisterDiagram.corrected r one e long i).contains r par sec →
      ¬(CorrectedRegisterDiagram.corrected r one e long j).contains r par sec := by
  exact separated h _ _ (clearance r one long e sec h sign i j hi hj)

private def terminal (s : Shape) (high : Bool) : Shape :=
  {s with corner := if high then s.corner+s.extraB else s.corner, extraB := 0}

/-- A single end head in physical coordinates. -/
def endBlock (s : Block) (high : Bool) : Block :=
  {s with c := if high then s.c+(s.v : ℤ) • s.b else s.c, v := 0}

private theorem end_projects (p : Fraction) (b : Block) (s : Shape) (h : Projects p b s) (high : Bool) :
    Projects p (endBlock b high) (terminal s high) := by
  constructor
  · cases high
    · exact h.corner
    · exact h.corner.add h.extraV
  · exact h.horizontal
  · exact h.vertical
  · exact h.extraH
  · change CorrectedPlacementFrames.Image p (((0 : ℕ) : ℤ) • b.b) 0
    simpa using CorrectedPlacementFrames.Image.zero p

private theorem end_fits {r : Register} {one : Bool} {sec : Fin 3} (h : Regular r one sec)
    (long par high : Bool) (e : ℤ) (sign : e=1 ∨ e= -1) (j : ℕ) (hj : j=7 ∨ j=8) :
    CorrectedRegisterFaces.Fits ((terminal (corrected r one e long j) high).probe r par sec) := by
  have hn := h.num
  have hd := h.den
  obtain ⟨t,c⟩ := CorrectedRegisterWidths.register_widths h
  refine CorrectedRegisterWidths.fits _ _ hn (by omega) ?_ par sec
  cases one <;> rcases sign with rfl|rfl <;> rcases hj with rfl|rfl <;> constructor
  all_goals norm_num [terminal,CorrectedRegisterDiagram.corrected,orientation] <;> omega

set_option maxHeartbeats 400000 in
private theorem end_clearance {r : Register} {one : Bool} {sec : Fin 3} (h : Regular r one sec)
    (long : Bool) (e : ℤ) (sign : e=1 ∨ e= -1) (i j : ℕ) (hi : positive i) (hj : j=7 ∨ j=8) :
    let a := corrected r one e long i
    let b := corrected r one e long (i+1)
    let low := terminal (corrected r one e long j) false
    let high := terminal (corrected r one e long j) true
    a.corner.2+a.b.2+a.extraB.2+2*r.d+8 < high.corner.2 ∧
      low.corner.2+low.b.2+low.extraB.2+2*r.d+8 < b.corner.2 := by
  have n := h.num
  have d := h.den
  have s := h.scale
  have run := h.run
  have p := h.oddSize
  have q := h.evenSize
  have px := h.oddX
  have py := h.oddY
  have qx := h.evenX
  have qy := h.evenY
  cases one <;> simp only [oldEven,oldOdd,Bool.false_eq_true,if_false,if_true] at px py qx qy p q
  all_goals rcases sign with rfl|rfl <;> cases long <;> rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  all_goals constructor <;> norm_num [terminal,CorrectedRegisterDiagram.corrected,orientation] <;> omega

/-- The two unions of standard subtiles are disjoint at their physical placements for every
non-base ancestor, either exit, and either length of the correction. -/
theorem at_word (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (one long : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (z : Site) :
    let e := -(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even
    let B := diagram (periods v) (length v) one e long
    ((B 3).mem z ∨ (B 5).mem z) → ¬((B 4).mem z ∨ (B 6).mem z) := by
  intro e B
  let P := parentsAt (x::xs)
  let p := P.current .odd
  let r := register P one (length v) (chart p (representative z))
  let sec := firstSector x
  let par := CorrectedCellsBands.oddSite z
  have N : 0<length v := Nat.succ_pos _
  have hr : Regular r one sec := regular x xs base one (length v) N _
  have hm : 0 < scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) hr.scale
  have sign : e=1 ∨ e= -1 := by
    rcases (parentsAt_valid (x::xs)).unit_det with h|h <;> simp [e,h]
  have F := CorrectedPlacementFrames.word v (x::xs) one pre (chart p (representative z))
  have convertSite (i : Fin 10) (hz : (B i.val).mem z) :
      (CorrectedRegisterDiagram.corrected r one e long i.val).contains r par sec := by
    have pr := projects one long e F N (show r.S=(length v : ℤ)*r.M from rfl) i
    have eq := Projects.band_iff (r := r) z sec pr (CorrectedPlacedSectors.word x xs v one long e pre i) hm rfl
    exact (CorrectedRegisterFaces.shape_iff _ _ _ _ (CorrectedDiagramWidths.corrected_fits r one long par e sec hr sign i)).mp (eq.mp hz)
  rintro (hp|hp) (hn|hn)
  · exact disjoint r one long par e sec hr sign 3 4 (Or.inl rfl) (Or.inl rfl) (convertSite 3 hp) (convertSite 4 hn)
  · exact disjoint r one long par e sec hr sign 3 6 (Or.inl rfl) (Or.inr rfl) (convertSite 3 hp) (convertSite 6 hn)
  · exact disjoint r one long par e sec hr sign 5 4 (Or.inr rfl) (Or.inl rfl) (convertSite 5 hp) (convertSite 4 hn)
  · exact disjoint r one long par e sec hr sign 5 6 (Or.inr rfl) (Or.inr rfl) (convertSite 5 hp) (convertSite 6 hn)

/-- The top terminal head misses the positive standard side. The bottom terminal head
misses the negative standard side, including the bridge in each statement. -/
theorem ends_at_word (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (one long : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (z : Site) (i j : Fin 10)
    (hi : i.val=3 ∨ i.val=5) (hj : j.val=7 ∨ j.val=8) :
    let e := -(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even
    let B := diagram (periods v) (length v) one e long
    ((B i.val).mem z → ¬(endBlock (B j.val) true).mem z) ∧
      ((endBlock (B j.val) false).mem z → ¬(B (i.val+1)).mem z) := by
  intro e B
  let P := parentsAt (x::xs)
  let p := P.current .odd
  let r := register P one (length v) (chart p (representative z))
  let sec := firstSector x
  let par := CorrectedCellsBands.oddSite z
  let T := corrected r one e long
  have N : 0<length v := Nat.succ_pos _
  have hr : Regular r one sec := regular x xs base one (length v) N _
  have hm : 0<scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) hr.scale
  have sign : e=1 ∨ e= -1 := by rcases (parentsAt_valid (x::xs)).unit_det with h|h <;> simp [e,h]
  have F := CorrectedPlacementFrames.word v (x::xs) one pre (chart p (representative z))
  have project (k : Fin 10) : Projects p (B k.val) (T k.val) :=
    projects one long e F N (show r.S=(length v : ℤ)*r.M from rfl) k
  have band (k : Fin 10) : (B k.val).mem z → (T k.val).contains r par sec :=
    fun h => (CorrectedRegisterFaces.shape_iff _ _ _ _ (CorrectedDiagramWidths.corrected_fits
      r one long par e sec hr sign k)).mp ((Projects.band_iff (r := r) z sec (project k)
        (CorrectedPlacedSectors.word x xs v one long e pre k) hm rfl).mp h)
  have end_band (high : Bool) : (endBlock (B j.val) high).mem z → (terminal (T j.val) high).contains r par sec :=
    fun h => (CorrectedRegisterFaces.shape_iff _ _ _ _ (end_fits hr long par high e sign j.val hj)).mp
      ((Projects.band_iff (r := r) (s := endBlock (B j.val) high) z sec (end_projects p _ _ (project j) high)
        (CorrectedPlacedSectors.word x xs v one long e pre j) hm rfl).mp h)
  have gap := end_clearance hr long e sign i.val j.val hi hj
  let next : Fin 10 := ⟨i.val+1,by omega⟩
  exact ⟨fun l h => separated hr _ _ gap.1 (band i l) (end_band true h),
    fun l h => separated hr _ _ gap.2 (end_band false l) (band next h)⟩

end FLatticePaper.Tiles.CorrectedFootSeparation
