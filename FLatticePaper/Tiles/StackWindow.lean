import FLatticePaper.Tiles.StackLocal

/-! A finite Boolean summary of the top of the local union, and its transition.

The window: rows `dy ∈ [-4, 3]` relative to the last plus position, columns `c ∈ [-2, 3]`. For each row: whether it is
nonempty, and which window columns it meets; for each pair of rows `dy, dy+1` with `dy ∈ [-4, 2]`: whether they share a
column. The transition `trans` computes the summary of the union after one more plus tile (and its shadow) from the summary
and the new letter. `okS` is the Boolean check that the new rows are convex and the pairs are linked; `reachList` is the
set of summaries reachable from the summaries of the words of length two, found by a bounded search and checked by
`decide`. -/

namespace FLatticePaper.Tiles

/-- The summary of a local union. Lists are indexed by rows `i ↦ dy = i - 4` (`i < 8`), columns `j ↦ c = j - 2`
(`j < 6`), and pairs `k ↦ (dy, dy+1)` with `dy = k - 4` (`k < 7`). -/
structure WS where
  lastL : Letter
  secondL : Letter
  ne : List Bool
  bits : List (List Bool)
  sh : List Bool
  deriving DecidableEq, Repr

/-- The row index of `dy`, when it lies in the window. -/
def rowIdx (dy : ℤ) : Option ℕ := if -4 ≤ dy ∧ dy ≤ 3 then some (dy + 4).toNat else none

/-- The column index of `c`, when it lies in the window. -/
def colIdx (c : ℤ) : Option ℕ := if -2 ≤ c ∧ c ≤ 3 then some (c + 2).toNat else none

/-- The pair index of `dy`, when `(dy, dy+1)` lies in the window. -/
def pairIdx (dy : ℤ) : Option ℕ := if -4 ≤ dy ∧ dy ≤ 2 then some (dy + 4).toNat else none

/-- The relative cells of a new plus tile and its shadow, relative to the new anchor. -/
def relCells (o : Orientation) (a : Letter) (ep : Bool) : List Site :=
  tileSitesOf a ep ++ (tileSitesOf a ep).map (fun c => c + shadowO o a)

/-- Whether the new tile is enlarged (horizontal, one-tile after one-tile). -/
def enlargeNew (o : Orientation) (s : WS) (a : Letter) : Bool :=
  decide (o = Orientation.horizontal) && decide (s.lastL = Letter.q) && decide (a = Letter.q)

/-- The new nonempty flag of row `i`. -/
def newNe (o : Orientation) (s : WS) (a : Letter) (i : ℕ) : Bool :=
  let sy := (plusStepO o a).2
  let dy2 : ℤ := (i : ℤ) - 4
  let oldNe : Bool := match rowIdx (dy2 + sy) with
    | some k => s.ne.getD k false
    | none => false
  let nN : Bool := (relCells o a (enlargeNew o s a)).any (fun c => decide (c.2 = dy2))
  oldNe || nN

/-- The new window bit of row `i`, column `j`. -/
def newBit (o : Orientation) (s : WS) (a : Letter) (i j : ℕ) : Bool :=
  let sx := (plusStepO o a).1
  let sy := (plusStepO o a).2
  let dy2 : ℤ := (i : ℤ) - 4
  let c : ℤ := (j : ℤ) - 2
  let oldB : Bool := match rowIdx (dy2 + sy), colIdx (c + sx) with
    | some k, some l => (s.bits.getD k []).getD l false
    | _, _ => false
  oldB || (relCells o a (enlargeNew o s a)).any (fun p => decide (p = (c, dy2)))

/-- The new window bits of row `i`. -/
def newRowBits (o : Orientation) (s : WS) (a : Letter) (i : ℕ) : List Bool :=
  (List.range 6).map (fun j => newBit o s a i j)

/-- The new share flag of the pair with index `k`. -/
def newSh (o : Orientation) (s : WS) (a : Letter) (k : ℕ) : Bool :=
  let sy := (plusStepO o a).2
  let dy : ℤ := (k : ℤ) - 4
  let oldS : Bool := match pairIdx (dy + sy) with
    | some q => s.sh.getD q false
    | none => false
  oldS || (List.range 6).any (fun j => newBit o s a k j && newBit o s a (k + 1) j)

/-- The transition of the summary by one letter. -/
def transWS (o : Orientation) (s : WS) (a : Letter) : WS :=
  { lastL := a
    secondL := s.secondL
    ne := (List.range 8).map (fun i => newNe o s a i)
    bits := (List.range 8).map (fun i => newRowBits o s a i)
    sh := (List.range 7).map (fun k => newSh o s a k) }

/-- No gap in a window row: the true columns form an interval. -/
def gapFree (l : List Bool) : Bool :=
  (List.range 6).all fun j1 => (List.range 6).all fun j2 => (List.range 6).all fun j3 =>
    !(decide (j1 < j2) && decide (j2 < j3) && l.getD j1 false && l.getD j3 false && !(l.getD j2 false))

/-- The old row (before the step) has window cells. -/
def oldRowHasBits (o : Orientation) (s : WS) (a : Letter) (i : ℕ) : Bool :=
  let sy := (plusStepO o a).2
  let dy2 : ℤ := (i : ℤ) - 4
  match rowIdx (dy2 + sy) with
  | some k => (s.bits.getD k []).any id
  | none => false

/-- The check of a new row: a far-only old row cannot receive new cells, and the window cells form an interval. -/
def rowOk (o : Orientation) (s : WS) (a : Letter) (i : ℕ) : Bool :=
  let sy := (plusStepO o a).2
  let dy2 : ℤ := (i : ℤ) - 4
  let oldNe : Bool := match rowIdx (dy2 + sy) with
    | some k => s.ne.getD k false
    | none => false
  let nN : Bool := (relCells o a (enlargeNew o s a)).any (fun c => decide (c.2 = dy2))
  !(oldNe && !(oldRowHasBits o s a i) && nN) && gapFree (newRowBits o s a i)

/-- The check of a pair: if both rows are nonempty, they share a column. -/
def pairOk (o : Orientation) (s : WS) (a : Letter) (k : ℕ) : Bool :=
  let nk := newNe o s a k
  let nk1 := newNe o s a (k + 1)
  !(nk && nk1) || newSh o s a k

/-- All checks for one step. -/
def okS (o : Orientation) (s : WS) (a : Letter) : Bool :=
  (List.range 8).all (fun i => rowOk o s a i) && (List.range 7).all (fun k => pairOk o s a k)

/-- The summary of the union of the first `m` letters (`m ≥ 2`), with anchor `posO (m-1)`. -/
def stateOf (o : Orientation) (ℓ : ℕ → Letter) (m : ℕ) : WS :=
  { lastL := ℓ (m - 1)
    secondL := ℓ 1
    ne := (List.range 8).map (fun (i : ℕ) => decide
      ((lamO o ℓ m).filter (fun p => p.2 = (posO o ℓ (m - 1)).2 + ((i : ℤ) - 4))).Nonempty)
    bits := (List.range 8).map (fun (i : ℕ) => (List.range 6).map (fun (j : ℕ) => decide
      (((posO o ℓ (m - 1)).1 + ((j : ℤ) - 2), (posO o ℓ (m - 1)).2 + ((i : ℤ) - 4)) ∈ lamO o ℓ m)))
    sh := (List.range 7).map (fun (k : ℕ) => decide
      (((lamO o ℓ m).image Prod.fst).filter (fun x =>
        (x, (posO o ℓ (m - 1)).2 + ((k : ℤ) - 4)) ∈ lamO o ℓ m ∧
        (x, (posO o ℓ (m - 1)).2 + ((k : ℤ) - 4) + 1) ∈ lamO o ℓ m)).Nonempty) }

/-- The letter sequence with first letters `a b` (only the first two letters matter for the summary of length two). -/
def ell2 (a b : Letter) : ℕ → Letter := fun k => if k = 0 then a else b

/-- Breadth-first closure of the summaries under `transWS`, with a fuel bound. -/
def bfs (o : Orientation) : ℕ → List WS → List WS → List WS
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, s :: rest =>
    let nexts := ([transWS o s Letter.p, transWS o s Letter.q].filter (fun t => !seen.contains t)).eraseDups
    bfs o n (seen ++ nexts) (rest ++ nexts)

/-- The summaries of the words of length two. -/
def baseWS (o : Orientation) : List WS :=
  ([(Letter.p, Letter.p), (Letter.p, Letter.q), (Letter.q, Letter.p), (Letter.q, Letter.q)].map
    (fun ab => stateOf o (ell2 ab.1 ab.2) 2)).eraseDups

/-- The reachable summaries. -/
def reachList (o : Orientation) : List WS := bfs o 200 (baseWS o) (baseWS o)

/-! ### The reachable summaries, listed

A summary is coded by a natural number: bit `0` is the last letter (`q` when set), bit `1` the
second letter, bits `2 + i` the nonempty flags, bits `10 + 6 i + j` the window bits and bits `58 + k`
the share flags. The breadth-first search is replayed step by step on the listed summaries
(`bfsTraceOk`), so that the kernel only evaluates the transition on explicit summaries. -/

/-- The summary with code `n`. -/
def decodeWS (n : ℕ) : WS where
  lastL := if n.testBit 0 then .q else .p
  secondL := if n.testBit 1 then .q else .p
  ne := (List.range 8).map fun i => n.testBit (2 + i)
  bits := (List.range 8).map fun i => (List.range 6).map fun j => n.testBit (10 + 6 * i + j)
  sh := (List.range 7).map fun k => n.testBit (58 + k)

/-- The summaries found by one step of `bfs` from `s`. -/
def bfsNew (o : Orientation) (seen : List WS) (s : WS) : List WS :=
  ([transWS o s Letter.p, transWS o s Letter.q].filter (fun t => !seen.contains t)).eraseDups

theorem bfs_succ_cons (o : Orientation) (n : ℕ) (seen : List WS) (s : WS) (rest : List WS) :
    bfs o (n + 1) seen (s :: rest) = bfs o n (seen ++ bfsNew o seen s) (rest ++ bfsNew o seen s) :=
  rfl

theorem bfs_nil (o : Orientation) (n : ℕ) (seen : List WS) : bfs o n seen [] = seen := by
  cases n <;> rfl

/-- A summary used as a default value. -/
def wsDefault : WS := ⟨.p, .p, [], [], []⟩

/-- The check of a run of `bfs` along the list `R`: at step `k` the summaries seen are the first `m`
of `R`, the queue is the rest after position `k`, and the step adds the next summaries of `R`. -/
def bfsTraceOk (o : Orientation) (R : List WS) : ℕ → List ℕ → Bool
  | _, [] => false
  | k, [m] => decide (k = m) && decide (m = R.length)
  | k, m :: m' :: ms => decide (k < m) && decide (m ≤ R.length) &&
      decide (R.take m' = R.take m ++ bfsNew o (R.take m) (R.getD k wsDefault)) &&
      bfsTraceOk o R (k + 1) (m' :: ms)

theorem transWS_mem_of_new {o : Orientation} {seen R : List WS} {s : WS} {a : Letter}
    (ha : a ∈ [Letter.p, Letter.q]) (hs : seen ⊆ R) (hn : bfsNew o seen s ⊆ R) :
    transWS o s a ∈ R := by
  have ht : transWS o s a ∈ [transWS o s Letter.p, transWS o s Letter.q] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
    rcases ha with rfl | rfl <;> simp
  by_cases hc : seen.contains (transWS o s a) = true
  · exact hs (List.elem_iff.mp hc)
  · apply hn
    unfold bfsNew
    rw [List.mem_eraseDups, List.mem_filter]
    exact ⟨ht, by simpa using hc⟩

theorem bfs_of_traceOk (o : Orientation) (R : List WS) :
    ∀ (ms : List ℕ) (k fuel : ℕ), ms.length ≤ fuel + 1 → bfsTraceOk o R k ms = true →
      bfs o fuel (R.take (ms.headD 0)) ((R.take (ms.headD 0)).drop k) = R ∧
        ∀ j, k ≤ j → j < R.length → ∀ a ∈ [Letter.p, Letter.q],
          transWS o (R.getD j wsDefault) a ∈ R
  | [], _, _, _, h => by simp [bfsTraceOk] at h
  | [m], k, fuel, _, h => by
    simp only [bfsTraceOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, fun j hj hj' => absurd hj' (by omega)⟩
    simp [bfs_nil]
  | m :: m' :: ms, k, fuel, hlen, h => by
    simp only [bfsTraceOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk, hm⟩, hstep⟩, hrest⟩ := h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    have ih := bfs_of_traceOk o R (m' :: ms) (k + 1) f (by simp at hlen ⊢; omega) hrest
    simp only [List.headD_cons] at ih ⊢
    have hkl : k < (R.take m).length := by simp; omega
    have hget : (R.take m)[k] = R.getD k wsDefault := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < R.length by omega)]
    have hdrop : (R.take m).drop k = R.getD k wsDefault :: (R.take m).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hkl, hget]
    refine ⟨?_, ?_⟩
    · rw [hdrop, bfs_succ_cons, ← hstep, ← List.drop_append_of_le_length (by omega), ← hstep]
      exact ih.1
    · intro j hj hj' a ha
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · refine transWS_mem_of_new (seen := R.take m) ha (List.take_subset m R) ?_
        intro t ht
        have : t ∈ R.take m' := by rw [hstep]; exact List.mem_append_right _ ht
        exact List.mem_of_mem_take this
      · exact ih.2 j hlt hj' a ha

theorem reachList_of_traceOk (o : Orientation) (R : List WS) (ms : List ℕ)
    (hbase : baseWS o = R.take (ms.headD 0)) (hlen : ms.length ≤ 201)
    (h : bfsTraceOk o R 0 ms = true) :
    reachList o = R ∧ ∀ s ∈ R, ∀ a ∈ [Letter.p, Letter.q], transWS o s a ∈ R := by
  have := bfs_of_traceOk o R ms 0 200 hlen h
  refine ⟨?_, ?_⟩
  · unfold reachList
    rw [hbase]
    simpa using this.1
  · intro s hs a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have := this.2 j (Nat.zero_le _) hj a ha
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this

/-- Codes of the reachable horizontal summaries, part 1. -/
def reachCodesH1 : List ℕ := [
  17294895133694624240, 8646926935127752955, 17294684027462091248, 17294895133967254000,
  8646928052100464889, 17871144780038341114, 8935157328743635199, 8646926952588837113,
  17871144780038341112, 8935157328743701757]

/-- Codes of the reachable horizontal summaries, part 2. -/
def reachCodesH2 : List ℕ := [
  17871355886270677498, 8935157328740549887, 18159375156190840318, 8935157328743726335,
  17871355886270677496, 8935157328740549885, 18159375156190840316, 8935157328743726333,
  8935158428252176639, 18159375156190052862]

/-- Codes of the reachable horizontal summaries, part 3. -/
def reachCodesH3 : List ℕ := [
  8935157328743701759, 18159586262422585854, 8935157328740556031, 18159375156190846462,
  8935158428252176637, 18159375156190052860, 18159586262422585852, 8935157328740556029,
  18159375156190846460, 18159586262422389246]

/-- Codes of the reachable horizontal summaries, part 4. -/
def reachCodesH4 : List ℕ := [
  8935158428252177663, 18159375156190053886, 18159586262422586878, 18159586262422389244,
  8935158428252177661, 18159375156190053884, 18159586262422586876]

/-- Codes of the reachable horizontal summaries, in the order of `bfs`. -/
def reachCodesH : List ℕ := reachCodesH1 ++ (reachCodesH2 ++ (reachCodesH3 ++ reachCodesH4))

/-- The sizes of the seen lists along the horizontal search. -/
def reachSizesH : List ℕ := [
    3, 5, 7, 8, 8, 10, 12, 14, 14, 16, 18, 19, 21, 23, 24, 25, 26, 28, 29, 29, 30, 30, 31, 32, 33,
    33, 34, 35, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37]

/-- Codes of the reachable vertical summaries, part 1. -/
def reachCodesV1 : List ℕ := [
  34808107052902122464, 17295542693891408371, 35961028566300230640, 17872039189115568633,
  36537489318638781434, 18160233822415499775, 36537489318605751288, 18160269565269426685,
  36825719694792639484]

/-- Codes of the reachable vertical summaries, part 2. -/
def reachCodesV2 : List ℕ := [
  18160233831141798397, 36825719694758560766, 18160269565269434879, 36825719694792647678,
  18160233822415516159, 36825719694757463036, 36825719694758560764, 18160269565269434877,
  36825719694792647676]

/-- Codes of the reachable vertical summaries, part 3. -/
def reachCodesV3 : List ℕ := [
  18160233822417646077, 36825719694757495806, 18160269565269426687, 36825719694792639486,
  18160233831141798399, 36825719694757495804, 18160233822415516157, 36825719694757463038,
  18160233822417646079]

/-- Codes of the reachable vertical summaries, in the order of `bfs`. -/
def reachCodesV : List ℕ := reachCodesV1 ++ (reachCodesV2 ++ reachCodesV3)

/-- The sizes of the seen lists along the vertical search. -/
def reachSizesV : List ℕ := [
    2, 4, 6, 8, 10, 12, 14, 15, 15, 17, 19, 21, 23, 23, 23, 23, 24, 24, 24, 25, 26, 26, 26, 27,
    27, 27, 27, 27]

theorem forall_mem_decode_append {P : WS → Prop} {l₁ l₂ : List ℕ}
    (h₁ : ∀ s ∈ l₁.map decodeWS, P s) (h₂ : ∀ s ∈ l₂.map decodeWS, P s) :
    ∀ s ∈ (l₁ ++ l₂).map decodeWS, P s := by
  simp only [List.map_append, List.mem_append]
  rintro s (hs | hs)
  exacts [h₁ s hs, h₂ s hs]

theorem baseWS_horizontal :
    baseWS .horizontal = (reachCodesH.map decodeWS).take (reachSizesH.headD 0) := by
  decide +kernel

theorem traceOk_horizontal :
    bfsTraceOk .horizontal (reachCodesH.map decodeWS) 0 reachSizesH = true := by
  decide +kernel

theorem reachList_horizontal_eq : reachList .horizontal = reachCodesH.map decodeWS :=
  (reachList_of_traceOk _ _ _ baseWS_horizontal (by decide) traceOk_horizontal).1

theorem transWS_mem_horizontal :
    ∀ s ∈ reachCodesH.map decodeWS, ∀ a ∈ [Letter.p, Letter.q],
      transWS .horizontal s a ∈ reachCodesH.map decodeWS :=
  (reachList_of_traceOk _ _ _ baseWS_horizontal (by decide) traceOk_horizontal).2

theorem okS_horizontal_1 :
    ∀ s ∈ reachCodesH1.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .horizontal s a = true := by
  decide +kernel

theorem okS_horizontal_2 :
    ∀ s ∈ reachCodesH2.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .horizontal s a = true := by
  decide +kernel

theorem okS_horizontal_3 :
    ∀ s ∈ reachCodesH3.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .horizontal s a = true := by
  decide +kernel

theorem okS_horizontal_4 :
    ∀ s ∈ reachCodesH4.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .horizontal s a = true := by
  decide +kernel

theorem okS_horizontal :
    ∀ s ∈ reachCodesH.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .horizontal s a = true :=
  forall_mem_decode_append okS_horizontal_1 <|
    forall_mem_decode_append okS_horizontal_2 <|
      forall_mem_decode_append okS_horizontal_3 <|
        okS_horizontal_4

theorem reach_base_h : ∀ a ∈ [Letter.p, Letter.q], ∀ b ∈ [Letter.p, Letter.q],
    stateOf .horizontal (ell2 a b) 2 ∈ reachList .horizontal := by
  rw [reachList_horizontal_eq]
  decide +kernel

theorem reach_closed_h : ∀ s ∈ reachList .horizontal, ∀ a ∈ [Letter.p, Letter.q],
    okS .horizontal s a = true ∧ transWS .horizontal s a ∈ reachList .horizontal := by
  rw [reachList_horizontal_eq]
  exact fun s hs a ha => ⟨okS_horizontal s hs a ha, transWS_mem_horizontal s hs a ha⟩

theorem baseWS_vertical :
    baseWS .vertical = (reachCodesV.map decodeWS).take (reachSizesV.headD 0) := by
  decide +kernel

theorem traceOk_vertical :
    bfsTraceOk .vertical (reachCodesV.map decodeWS) 0 reachSizesV = true := by
  decide +kernel

theorem reachList_vertical_eq : reachList .vertical = reachCodesV.map decodeWS :=
  (reachList_of_traceOk _ _ _ baseWS_vertical (by decide) traceOk_vertical).1

theorem transWS_mem_vertical :
    ∀ s ∈ reachCodesV.map decodeWS, ∀ a ∈ [Letter.p, Letter.q],
      transWS .vertical s a ∈ reachCodesV.map decodeWS :=
  (reachList_of_traceOk _ _ _ baseWS_vertical (by decide) traceOk_vertical).2

theorem okS_vertical_1 :
    ∀ s ∈ reachCodesV1.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .vertical s a = true := by
  decide +kernel

theorem okS_vertical_2 :
    ∀ s ∈ reachCodesV2.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .vertical s a = true := by
  decide +kernel

theorem okS_vertical_3 :
    ∀ s ∈ reachCodesV3.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .vertical s a = true := by
  decide +kernel

theorem okS_vertical :
    ∀ s ∈ reachCodesV.map decodeWS, ∀ a ∈ [Letter.p, Letter.q], okS .vertical s a = true :=
  forall_mem_decode_append okS_vertical_1 <|
    forall_mem_decode_append okS_vertical_2 <|
      okS_vertical_3

theorem reach_base_v : ∀ a ∈ [Letter.p, Letter.q], ∀ b ∈ [Letter.p, Letter.q],
    stateOf .vertical (ell2 a b) 2 ∈ reachList .vertical := by
  rw [reachList_vertical_eq]
  decide +kernel

theorem reach_closed_v : ∀ s ∈ reachList .vertical, ∀ a ∈ [Letter.p, Letter.q],
    okS .vertical s a = true ∧ transWS .vertical s a ∈ reachList .vertical := by
  rw [reachList_vertical_eq]
  exact fun s hs a ha => ⟨okS_vertical s hs a ha, transWS_mem_vertical s hs a ha⟩

end FLatticePaper.Tiles
