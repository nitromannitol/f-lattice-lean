import FLatticePaper.Tiles.CellConnectivity

namespace FLatticePaper.Tiles.SolBoundedComplement

open FLatticePaper Relation

def OutsideStep (T : CellTile) (u v : GInt) : Prop :=
  u ∉ T ∧ v ∉ T ∧ CellAdj u v

private theorem outsideStep_symm (T : CellTile) (u v : GInt) (h : OutsideStep T u v) :
    OutsideStep T v u :=
  ⟨h.2.1, h.1, cellAdj_symm h.2.2⟩

private theorem line_path (T : CellTile) (f : ℤ → GInt)
    (hadj : ∀ z, CellAdj (f z) (f (z + 1))) (a b : ℤ)
    (hfree : ∀ z, min a b ≤ z → z ≤ max a b → f z ∉ T) :
    ReflTransGen (OutsideStep T) (f a) (f b) := by
  have forward (p q : ℤ) (hpq : p ≤ q)
      (h : ∀ z, p ≤ z → z ≤ q → f z ∉ T) :
      ReflTransGen (OutsideStep T) (f p) (f q) := by
    have path (n : ℕ) (hn : p + (n : ℤ) ≤ q) :
        ReflTransGen (OutsideStep T) (f p) (f (p + (n : ℤ))) := by
      induction n with
      | zero => simpa using (ReflTransGen.refl : ReflTransGen (OutsideStep T) (f p) (f p))
      | succ n ih =>
        have hq : p + (n : ℤ) + 1 ≤ q := by simpa only [Nat.cast_succ, add_assoc] using hn
        have hstep : OutsideStep T (f (p + (n : ℤ))) (f (p + (n : ℤ) + 1)) :=
          ⟨h _ (by omega) (by omega), h _ (by omega) hq, hadj _⟩
        simpa only [Nat.cast_succ, add_assoc] using (ih (by omega)).tail hstep
    have hdist : p + ((q - p).toNat : ℤ) = q := by omega
    simpa only [hdist] using path (q - p).toNat hdist.le
  rcases le_total a b with hab | hba
  · exact forward a b hab (by simpa only [min_eq_left hab, max_eq_right hab] using hfree)
  · exact cellRel_rtg_symm (outsideStep_symm T)
      (forward b a hba (by simpa only [min_eq_right hba, max_eq_left hba] using hfree))

/-- A connected complement inside a box with free boundary gives connectivity of the entire complement. -/
theorem complement_connected_of_box {T U : CellTile} {lx ux ly uy : ℤ}
    (hbox : ∀ z ∈ T, lx < z.1 ∧ z.1 < ux ∧ ly < z.2 ∧ z.2 < uy)
    (hx : lx ≤ ux) (hy : ly ≤ uy)
    (hU : ∀ z : GInt, z ∈ U ↔ lx ≤ z.1 ∧ z.1 ≤ ux ∧ ly ≤ z.2 ∧ z.2 ≤ uy ∧ z ∉ T)
    (hconn : EdgeConnected U) :
    ∀ a ∉ T, ∀ b ∉ T, ReflTransGen (OutsideStep T) a b := by
  have horizontal (y a b : ℤ) (hout : y ≤ ly ∨ uy ≤ y) :
      ReflTransGen (OutsideStep T) (a, y) (b, y) := by
    apply line_path T (fun x => (x, y)) (fun x => Or.inl (by simp [gOne]))
    intro z _ _ hz
    have h := hbox (z, y) hz
    change lx < z ∧ z < ux ∧ ly < y ∧ y < uy at h
    omega
  have vertical (x a b : ℤ) (hout : x ≤ lx ∨ ux ≤ x) :
      ReflTransGen (OutsideStep T) (x, a) (x, b) := by
    apply line_path T (fun y => (x, y)) (fun y => Or.inr (Or.inr (Or.inl (by simp [gI]))))
    intro z _ _ hz
    have h := hbox (x, z) hz
    change lx < x ∧ x < ux ∧ ly < z ∧ z < uy at h
    omega
  have corner : (lx, ly) ∈ U := (hU _).mpr ⟨le_rfl, hx, le_rfl, hy, fun hz =>
    (lt_irrefl lx) (hbox (lx, ly) hz).1⟩
  have toCorner (z : GInt) (hz : z ∉ T) : ReflTransGen (OutsideStep T) z (lx, ly) := by
    rcases z with ⟨x, y⟩
    by_cases houty : y ≤ ly ∨ uy ≤ y
    · exact (horizontal y x lx houty).trans (vertical lx y ly (Or.inl le_rfl))
    by_cases houtx : x ≤ lx ∨ ux ≤ x
    · exact (vertical x y ly houtx).trans (horizontal ly x lx (Or.inl le_rfl))
    have hzU : (x, y) ∈ U := (hU _).mpr ⟨by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, hz⟩
    exact rtg_mono' (fun a b hab => ⟨((hU a).mp hab.1).2.2.2.2,
      ((hU b).mp hab.2.1).2.2.2.2, hab.2.2⟩) (hconn _ hzU _ corner)
  intro a ha b hb
  exact (toCorner a ha).trans (cellRel_rtg_symm (outsideStep_symm T) (toCorner b hb))

#print axioms complement_connected_of_box

end FLatticePaper.Tiles.SolBoundedComplement
