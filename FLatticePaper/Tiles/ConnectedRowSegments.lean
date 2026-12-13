import FLatticePaper.Tiles.RowChain

/-! Edge-connected unions of horizontal row segments with an explicit attachment order. -/
namespace FLatticePaper.Tiles.ConnectedRowSegments
open FLatticePaper FLatticePaper.Tiles

/-- A closed integer interval of cells in one horizontal row. -/
structure Segment where
  row : ℤ
  left : ℤ
  right : ℤ
  deriving DecidableEq, Repr

noncomputable def cells (s : Segment) : CellTile :=
  (Finset.Icc s.left s.right).image (fun x => (x,s.row))

/-- Membership in a row segment is its stated coordinate interval. -/
theorem mem_cells (s : Segment) (x y : ℤ) :
    (x,y) ∈ cells s ↔ y = s.row ∧ s.left ≤ x ∧ x ≤ s.right := by
  simp only [cells,Finset.mem_image,Finset.mem_Icc,Prod.mk.injEq]
  constructor
  · rintro ⟨a,⟨ha,hb⟩,rfl,rfl⟩
    exact ⟨rfl,ha,hb⟩
  · rintro ⟨rfl,ha,hb⟩
    exact ⟨x,⟨ha,hb⟩,rfl,rfl⟩

private theorem cells_row_convex (s : Segment) : CellRowConvex (cells s) := by
  intro y x₁ x₂ x₃ h₁ h₃ h₁₂ h₂₃
  rw [mem_cells] at h₁ h₃ ⊢
  exact ⟨h₁.1,h₁.2.1.trans h₁₂,h₂₃.trans h₃.2.2⟩

/-- Every horizontal interval is edge-connected. -/
theorem cells_connected (s : Segment) : EdgeConnected (cells s) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hv
  have hy := (mem_cells s x y).mp hx
  have hv' := (mem_cells s u v).mp hv
  have he : v = y := by omega
  subst v
  exact cellRow_horiz_chain' (cells_row_convex s) hx hv

/-- Neighboring nonempty row intervals share a column. -/
def Touch (s t : Segment) : Prop :=
  (s.row + 1 = t.row ∨ t.row + 1 = s.row) ∧
  s.left ≤ t.right ∧ t.left ≤ s.right ∧ s.left ≤ s.right ∧ t.left ≤ t.right

instance (s t : Segment) : Decidable (Touch s t) := by
  unfold Touch
  infer_instance

private theorem touch_cells (s t : Segment) (h : Touch s t) :
    ∃ a ∈ cells s, ∃ b ∈ cells t, CellAdj a b := by
  rcases h with ⟨hrows,hst,hts,hss,htt⟩
  let x := max s.left t.left
  have hs : (x,s.row) ∈ cells s := (mem_cells s x s.row).mpr ⟨rfl,by dsimp [x]; omega,by dsimp [x]; omega⟩
  have ht : (x,t.row) ∈ cells t := (mem_cells t x t.row).mpr ⟨rfl,by dsimp [x]; omega,by dsimp [x]; omega⟩
  refine ⟨(x,s.row),hs,(x,t.row),ht,?_⟩
  rcases hrows with h | h
  · right; right; left
    apply Prod.ext <;> simp [gI]; omega
  · right; right; right
    apply Prod.ext <;> simp [gI]; omega

private theorem union_of_adjacent {S T : CellTile} (hS : EdgeConnected S) (hT : EdgeConnected T)
    {a b : GInt} (ha : a ∈ S) (hb : b ∈ T) (hab : CellAdj a b) : EdgeConnected (S ∪ T) := by
  have hs : EdgeConnectedIn (insert b S) := by
    apply edgeConnectedIn_of_core hS (Finset.subset_insert b S)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨a,ha,hab⟩
    · exact Or.inl hx
  have hu := edgeConnectedIn_union hs hT (by simp) hb
  have he : insert b S ∪ T = S ∪ T := by
    ext x
    simp only [Finset.mem_union,Finset.mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inr hb
      · exact Or.inl hx
      · exact Or.inr hx
    · intro hx
      exact hx.elim (fun hx => Or.inl (Or.inr hx)) Or.inr
  exact (edgeConnected_iff _).mpr (by simpa only [he] using hu)

/-- The cell union of a list of row segments. -/
noncomputable def rowUnion : List Segment → CellTile
  | [] => ∅
  | s :: rest => cells s ∪ rowUnion rest

private theorem cells_subset_union (s : Segment) : ∀ (ss : List Segment), s ∈ ss → cells s ⊆ rowUnion ss := by
  intro ss hs
  induction ss with
  | nil => simp at hs
  | cons a rest ih =>
    simp only [List.mem_cons] at hs
    change cells s ⊆ cells a ∪ rowUnion rest
    rcases hs with rfl | hs
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih hs) Finset.subset_union_right

/-- Each segment before the last touches a later segment. -/
def attached : List Segment → Bool
  | [] => true
  | [_] => true
  | s :: t :: rest => (t :: rest).any (fun a => decide (Touch a s)) && attached (t :: rest)

/-- The finite attachment certificate implies edge connectivity of the row union. -/
theorem rowUnion_connected : ∀ (ss : List Segment), attached ss = true → EdgeConnected (rowUnion ss)
  | [], _ => by simp [rowUnion,EdgeConnected]
  | [s], _ => by simpa [rowUnion] using cells_connected s
  | s :: t :: rest, h => by
      simp only [attached,Bool.and_eq_true] at h
      obtain ⟨a,ha,htouch⟩ := List.any_eq_true.mp h.1
      have hc := rowUnion_connected (t :: rest) h.2
      obtain ⟨u,hu,v,hv,huv⟩ := touch_cells a s (of_decide_eq_true htouch)
      have hu' : u ∈ rowUnion (t :: rest) := cells_subset_union a (t :: rest) ha hu
      have hout := union_of_adjacent hc (cells_connected s) hu' hv huv
      simpa only [rowUnion,Finset.union_comm] using hout

end FLatticePaper.Tiles.ConnectedRowSegments
