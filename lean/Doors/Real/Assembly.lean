import Doors.Real.Hinge

/-!
# Instances made of tiles

An assignment of tiles to a list of cells gives an instance of RealTriangularDoorPlacement. It is
solvable if the tiles have suitable values, and every solution transmits pushes between the tiles.
-/

namespace Doors.Real

/-- A cell of the grid. -/
abbrev Cell := ℤ × ℤ

/-- A piece as a triangle of the instance. -/
def outPiece (c : Cell) (A : Piece) : Triangle × (ℕ × ℕ) :=
  (⟨((corner c).1 + A.ax, (corner c).2 + A.ay), ((corner c).1 + A.ax + A.lx, (corner c).2 + A.ay),
    ((corner c).1 + A.ax, (corner c).2 + A.ay + A.ly)⟩, (ran A.sx, ran A.sy))

/-- The turning triangles of a tile. -/
def hinges (c : Cell) : Kind → List Triangle
  | .inv ge => [hingeTriangle (corner c + pivot ge)]
  | _ => []

/-- The instance. -/
def assemble (cells : List Cell) (K : Cell → Kind) : Instance :=
  ⟨cells.flatMap fun c => (pieces (K c)).map (outPiece c), cells.flatMap fun c => hinges c (K c)⟩

/-- All pieces, as cells with indices. -/
def slots (cells : List Cell) (K : Cell → Kind) : List (Cell × ℕ) :=
  cells.flatMap fun c => (List.range (pieces (K c)).length).map fun i => (c, i)

/-- The cells with a turning triangle. -/
def pivots (cells : List Cell) (K : Cell → Kind) : List (Cell × Bool) :=
  cells.flatMap fun c => match K c with
    | .inv ge => [(c, ge)]
    | _ => []

theorem shiftable_eq (cells : List Cell) (K : Cell → Kind) : (assemble cells K).shiftable =
    (slots cells K).map fun s => outPiece s.1 (pieceAt (K s.1) s.2) := by
  simp only [assemble, slots, List.map_flatMap, List.map_map]
  congr 1
  funext c
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < (pieces (K c)).length := by simpa using h1
  simp only [List.getElem_map, Function.comp, List.getElem_range, pieceAt]
  rw [List.getD_eq_getElem _ _ hi]

theorem rotatable_eq (cells : List Cell) (K : Cell → Kind) : (assemble cells K).rotatable =
    (pivots cells K).map fun s => hingeTriangle (corner s.1 + pivot s.2) := by
  simp only [assemble, pivots, List.map_flatMap]
  congr 1
  funext c
  cases K c <;> simp [hinges]

theorem mem_slots {cells : List Cell} {K : Cell → Kind} {s : Cell × ℕ} :
    s ∈ slots cells K ↔ s.1 ∈ cells ∧ s.2 < (pieces (K s.1)).length := by
  obtain ⟨c, i⟩ := s
  simp only [slots, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c, h1, i, h2, rfl, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨c, h1, i, h2, rfl, rfl⟩

theorem mem_pivots {cells : List Cell} {K : Cell → Kind} {s : Cell × Bool} :
    s ∈ pivots cells K ↔ s.1 ∈ cells ∧ K s.1 = .inv s.2 := by
  obtain ⟨c, g⟩ := s
  simp only [pivots, List.mem_flatMap]
  constructor
  · rintro ⟨c', h1, h2⟩
    cases h : K c' <;> simp [h] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨h1, h⟩
  · rintro ⟨h1, h2⟩
    change K c = _ at h2
    exact ⟨c, h1, by simp [h2]⟩

theorem slots_nodup {cells : List Cell} (h : cells.Nodup) (K : Cell → Kind) : (slots cells K).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => List.nodup_range.map fun i j e => (Prod.ext_iff.1 e).2, ?_⟩
  refine h.imp fun {a b} hab => List.disjoint_left.2 fun x hx hy => hab ?_
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, h⟩ := hy
  exact (Prod.ext_iff.1 h).1.symm

theorem pivots_nodup {cells : List Cell} (h : cells.Nodup) (K : Cell → Kind) : (pivots cells K).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => by cases K c <;> simp, ?_⟩
  refine h.imp fun {a b} hab => List.disjoint_left.2 fun x hx hy => hab ?_
  have e1 : x.1 = a := by cases hK : K a <;> simp [hK] at hx; rw [hx]
  have e2 : x.1 = b := by cases hK : K b <;> simp [hK] at hy; rw [hy]
  exact e1.symm.trans e2

/-! ### The areas -/

theorem outPiece_valid {c : Cell} {A : Piece} (h : Legs A.leg) : (outPiece c A).1.Valid := by
  have h1 : (outPiece c A).1.p - (outPiece c A).1.apex = (A.lx, 0) := by
    simp only [outPiece, Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> ring
  have h2 : (outPiece c A).1.q - (outPiece c A).1.apex = (0, A.ly) := by
    simp only [outPiece, Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> ring
  obtain ⟨h3, h4⟩ := h
  simp only [Triangle.Valid, h1, h2]
  refine ⟨fun e => h3 (Prod.ext_iff.1 e).1, by simp, ?_⟩
  simp only [Piece.leg] at h4
  rcases h4 with h4 | h4 <;> rw [h4] <;> ring

theorem shifted_outPiece (c : Cell) (A : Piece) (v : Plane) :
    shifted (outPiece c A).1 v = tri (A.corners (corner c) v) := by
  rw [shifted_eq]
  congr 1
  simp only [Item.corners, shiftItem, Corner.val, shiftCorner, Form.val, outPiece, Piece.corners, axisCorners,
    Piece.leg, Prod.mk.injEq]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem legs_pieceAt {k : Kind} {i : ℕ} (hi : i < (pieces k).length) : Legs (pieceAt k i).leg := by
  rw [pieceAt, List.getD_eq_getElem _ _ hi]
  exact legs_pieces k _ (List.getElem_mem hi)

theorem corners_rightIsosceles {k : Kind} {i : ℕ} (hi : i < (pieces k).length) (o : ℤ × ℤ) (u : Plane) :
    RightIsosceles ((pieceAt k i).corners o u) := (legs_pieceAt hi).rightIsosceles _ _

theorem pieceAt_mem {k : Kind} {i : ℕ} (hi : i < (pieces k).length) : pieceAt k i ∈ pieces k := by
  rw [pieceAt, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem assemble_valid (cells : List Cell) (K : Cell → Kind) : (assemble cells K).Valid := by
  constructor
  · intro t ht
    rw [shiftable_eq] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact outPiece_valid (legs_pieceAt (mem_slots.1 hs).2)
  · intro t ht
    rw [rotatable_eq] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact hingeTriangle_valid _

/-- The instance is solvable if and only if there are suitable shifts and rotations of the cells. -/
theorem assemble_mem_iff {cells : List Cell} (hc : cells.Nodup) (K : Cell → Kind) :
    assemble cells K ∈ RealTriangularDoorPlacement ↔ ∃ (w : Cell → ℕ → Plane) (θ : Cell → ℝ),
      (∀ s ∈ slots cells K, (pieceAt (K s.1) s.2).Allowed (w s.1 s.2)) ∧
      (∀ s ∈ slots cells K, ∀ s' ∈ slots cells K, s ≠ s' →
        (pieceAt (K s.1) s.2).Apart (corner s.1) (w s.1 s.2) (pieceAt (K s'.1) s'.2) (corner s'.1) (w s'.1 s'.2)) ∧
      (∀ s ∈ slots cells K, ∀ r ∈ pivots cells K,
        Disjoint (interior (tri ((pieceAt (K s.1) s.2).corners (corner s.1) (w s.1 s.2))))
          (interior (rotated (hingeTriangle (corner r.1 + pivot r.2)) (θ r.1)))) ∧
      ∀ r ∈ pivots cells K, ∀ r' ∈ pivots cells K, r ≠ r' →
        Disjoint (interior (rotated (hingeTriangle (corner r.1 + pivot r.2)) (θ r.1)))
          (interior (rotated (hingeTriangle (corner r'.1 + pivot r'.2)) (θ r'.1))) := by
  set I := assemble cells K with hI
  have n1 : I.shiftable.length = (slots cells K).length := by rw [hI, shiftable_eq, List.length_map]
  have n2 : I.rotatable.length = (pivots cells K).length := by rw [hI, rotatable_eq, List.length_map]
  have g1 (i : Fin I.shiftable.length) : I.shiftable.get i = outPiece ((slots cells K)[(i : ℕ)]'(n1 ▸ i.2)).1
      (pieceAt (K ((slots cells K)[(i : ℕ)]'(n1 ▸ i.2)).1) ((slots cells K)[(i : ℕ)]'(n1 ▸ i.2)).2) := by
    have := shiftable_eq cells K
    simp only [List.get_eq_getElem, hI, this, List.getElem_map]
  have g2 (j : Fin I.rotatable.length) : I.rotatable.get j =
      hingeTriangle (corner ((pivots cells K)[(j : ℕ)]'(n2 ▸ j.2)).1 + pivot ((pivots cells K)[(j : ℕ)]'(n2 ▸ j.2)).2) := by
    have := rotatable_eq cells K
    simp only [List.get_eq_getElem, hI, this, List.getElem_map]
  have d1 := slots_nodup hc K
  have d2 := pivots_nodup hc K
  constructor
  · rintro ⟨-, v, θ, hv, hd⟩
    -- the condition of a cell with a turning triangle
    let ge : Cell → Bool := fun c => match K c with
      | .inv ge => ge
      | _ => false
    let w : Cell → ℕ → Plane := fun c i =>
      if h : (slots cells K).idxOf (c, i) < I.shiftable.length then v ⟨_, h⟩ else 0
    let η : Cell → ℝ := fun c =>
      if h : (pivots cells K).idxOf (c, ge c) < I.rotatable.length then θ ⟨_, h⟩ else 0
    have hs (s : Cell × ℕ) (h : s ∈ slots cells K) : ∃ i : Fin I.shiftable.length,
        (i : ℕ) = (slots cells K).idxOf s ∧ I.shiftable.get i = outPiece s.1 (pieceAt (K s.1) s.2) ∧ w s.1 s.2 = v i := by
      have hi := List.idxOf_lt_length_iff.2 h
      have e : (slots cells K)[(slots cells K).idxOf s] = s := List.getElem_idxOf hi
      refine ⟨⟨_, n1 ▸ hi⟩, rfl, (g1 _).trans ?_, dite_eq_left (n1 ▸ hi)⟩
      exact congrArg (fun s : Cell × ℕ => outPiece s.1 (pieceAt (K s.1) s.2)) e
    have hr (r : Cell × Bool) (h : r ∈ pivots cells K) : ∃ j : Fin I.rotatable.length,
        (j : ℕ) = (pivots cells K).idxOf r ∧ I.rotatable.get j = hingeTriangle (corner r.1 + pivot r.2) ∧ η r.1 = θ j := by
      have hi := List.idxOf_lt_length_iff.2 h
      have e : (r.1, ge r.1) = r := by
        have := (mem_pivots.1 h).2
        simp only [ge, this]
      have e' : (pivots cells K)[(pivots cells K).idxOf r] = r := List.getElem_idxOf hi
      refine ⟨⟨_, n2 ▸ hi⟩, rfl, (g2 _).trans ?_, ?_⟩
      · exact congrArg (fun r : Cell × Bool => hingeTriangle (corner r.1 + pivot r.2)) e'
      · simp only [η, e]
        exact dite_eq_left (n2 ▸ hi)
    refine ⟨w, η, fun s h => ?_, fun s h s' h' hne => ?_, fun s h r h' => ?_, fun r h r' h' hne => ?_⟩
    · obtain ⟨i, -, e1, e2⟩ := hs s h
      have := hv i
      rw [e1] at this
      rw [e2]
      exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
    · obtain ⟨i, e0, e1, e2⟩ := hs s h
      obtain ⟨i', e0', e1', e2'⟩ := hs s' h'
      have := hd (i := .inl i) (j := .inl i') fun e => hne ((List.idxOf_inj h).1 (by rw [← e0, ← e0', Sum.inl.inj e]))
      simp only [Instance.arrangement] at this
      rw [e1, e1', shifted_outPiece, shifted_outPiece] at this
      rw [Piece.Apart, e2, e2']
      exact this
    · obtain ⟨i, e0, e1, e2⟩ := hs s h
      obtain ⟨j, e0', e1', e2'⟩ := hr r h'
      have := hd (i := .inl i) (j := .inr j) (by simp)
      simp only [Instance.arrangement] at this
      rw [e1, e1', shifted_outPiece] at this
      rw [e2, e2']
      exact this
    · obtain ⟨j, e0, e1, e2⟩ := hr r h
      obtain ⟨j', e0', e1', e2'⟩ := hr r' h'
      have := hd (i := .inr j) (j := .inr j') fun e => hne ((List.idxOf_inj h).1 (by rw [← e0, ← e0', Sum.inr.inj e]))
      simp only [Instance.arrangement] at this
      rw [e1, e1'] at this
      rw [e2, e2']
      exact this
  · rintro ⟨w, θ, h1, h2, h3, h4⟩
    refine ⟨assemble_valid _ _, fun i => w ((slots cells K)[(i : ℕ)]'(n1 ▸ i.2)).1 ((slots cells K)[(i : ℕ)]'(n1 ▸ i.2)).2,
      fun j => θ ((pivots cells K)[(j : ℕ)]'(n2 ▸ j.2)).1, fun i => ?_, fun x y hxy => ?_⟩
    · have := h1 _ (List.getElem_mem (n1 ▸ i.2 : (i : ℕ) < (slots cells K).length))
      rw [g1 i]
      exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
    · rcases x with i | j <;> rcases y with i' | j' <;> simp only [Instance.arrangement]
      · rw [g1 i, g1 i', shifted_outPiece, shifted_outPiece]
        refine h2 _ (List.getElem_mem _) _ (List.getElem_mem _) fun e => hxy ?_
        rw [d1.getElem_inj_iff] at e
        exact congrArg _ (Fin.ext e)
      · rw [g1 i, g2 j', shifted_outPiece]
        exact h3 _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [g2 j, g1 i', shifted_outPiece]
        exact (h3 _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
      · rw [g2 j, g2 j']
        refine h4 _ (List.getElem_mem _) _ (List.getElem_mem _) fun e => hxy ?_
        rw [d2.getElem_inj_iff] at e
        exact congrArg _ (Fin.ext e)

/-! ### Solutions of the tiles -/

/-- The push of the last triangle of a lane for the values `t`. -/
def outVal (k : Kind) (t : Fin 3 → ℝ) (l : Lane) : ℝ := l.push ((pieceAt k (outIdx k l)).shiftAt t)

/-- The push of the first triangle of a lane for the values `t`. -/
def inVal (k : Kind) (t : Fin 3 → ℝ) (l : Lane) : ℝ := l.push ((pieceAt k (inIdx k l)).shiftAt t)

theorem idx_unique : ∀ k : Kind, ∀ i < (pieces k).length, ∀ l : Lane,
    ((pieceAt k i).key = l.exit → outIdx k l = i) ∧ ((pieceAt k i).key = l.entry → inIdx k l = i) := by
  decide +kernel

theorem key_idx : ∀ (k : Kind) (l : Lane),
    (outIdx k l < (pieces k).length → (pieceAt k (outIdx k l)).key = l.exit) ∧
      (inIdx k l < (pieces k).length → (pieceAt k (inIdx k l)).key = l.entry) := by
  decide +kernel

theorem along_pieces : ∀ k : Kind, ∀ i < (pieces k).length, ∀ l : Lane,
    ((pieceAt k i).key = l.exit ∨ (pieceAt k i).key = l.entry) →
      (l.dir.1 = 0 → (pieceAt k i).sx = none) ∧ (l.dir.1 ≠ 0 → (pieceAt k i).sy = none) := by
  decide +kernel

theorem along_of_allowed {k : Kind} {i : ℕ} (hi : i < (pieces k).length) {l : Lane}
    (h : (pieceAt k i).key = l.exit ∨ (pieceAt k i).key = l.entry) {u : Plane} (hu : (pieceAt k i).Allowed u) :
    l.Along u := by
  obtain ⟨h1, h2⟩ := along_pieces k i hi l h
  have r (s) : (ran s : ℝ) ≤ 7 := by cases s <;> simp [ran]
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hu
  unfold Lane.Along
  split
  · next h0 =>
    rw [h1 h0] at a2
    exact ⟨le_antisymm (by simpa [ran] using a2) a1, a3, a4.trans (r _)⟩
  · next h0 =>
    rw [h2 h0] at a4
    exact ⟨le_antisymm (by simpa [ran] using a4) a3, a1, a2.trans (r _)⟩

theorem hinge_sep {c c' : Cell} (h : c ≠ c') {ge ge' : Bool} (θ θ' : ℝ) :
    Separated (hingeCorners (((corner c + pivot ge).1 : ℝ), ((corner c + pivot ge).2 : ℝ)) (Real.cos θ) (Real.sin θ))
      (hingeCorners (((corner c' + pivot ge').1 : ℝ), ((corner c' + pivot ge').2 : ℝ)) (Real.cos θ') (Real.sin θ')) := by
  refine separated_of_box (hinge_inBox _ (Real.cos_sq_add_sin_sq θ)) (hinge_inBox _ (Real.cos_sq_add_sin_sq θ')) ?_
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  simp only [ne_eq, Prod.mk.injEq, not_and_or] at h
  simp only [corner, pivot, Prod.fst_add, Prod.snd_add]
  split <;> split <;> omega

theorem hinge_piece_sep {c c' : Cell} (h : c ≠ c') {ge : Bool} (θ : ℝ) {k : Kind} {A : Piece} (hA : A ∈ pieces k)
    {u : Plane} (hu : A.Allowed u) :
    Separated (A.corners (corner c) u)
      (hingeCorners (((corner c' + pivot ge).1 : ℝ), ((corner c' + pivot ge).2 : ℝ)) (Real.cos θ) (Real.sin θ)) := by
  have hb : InBox (hingeCorners (((corner c' + pivot ge).1 : ℝ), ((corner c' + pivot ge).2 : ℝ)) (Real.cos θ) (Real.sin θ))
      (corner c') ((pivot ge).1 - 16, (pivot ge).1 + 16, (pivot ge).2 - 16, (pivot ge).2 + 16) := by
    intro p hp
    have := hinge_inBox (corner c' + pivot ge) (Real.cos_sq_add_sin_sq θ) p hp
    simp only [Prod.fst_add, Prod.snd_add] at this
    push_cast at this ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [this.1.1, this.1.2, this.2.1, this.2.2]
  refine separated_of_box (A.inBox _ hu) hb (off_of_ne h ?_ (.inl ?_))
  · refine (box_pieces k A hA).imp id fun ⟨l, h1, h2⟩ => ⟨l, h2, fun _ => ?_⟩
    exact (by decide +kernel : ∀ (ge : Bool) (l : Lane), Box.Off ((pivot ge).1 - 16, (pivot ge).1 + 16,
      (pivot ge).2 - 16, (pivot ge).2 + 16) l.zone) ge l
  · exact (by decide +kernel : ∀ ge : Bool, Box.Inside ((pivot ge).1 - 16, (pivot ge).1 + 16,
      (pivot ge).2 - 16, (pivot ge).2 + 16)) ge

/-- **Suitable values give a solution.** -/
theorem assemble_mem {cells : List Cell} (hc : cells.Nodup) {K : Cell → Kind} {T : Cell → Fin 3 → ℝ}
    (hT : ∀ c ∈ cells, ∀ v, 0 ≤ T c v ∧ T c v ≤ 7) (hs : ∀ c ∈ cells, ∀ f ∈ side (K c), Piece.evalForm f (T c) ≤ 0)
    (hp : ∀ c ∈ cells, ∀ ge, K c = .inv ge → Product ge (T c 0) (T c 2))
    (ht : ∀ c ∈ cells, ∀ l : Lane, c + l.dir ∈ cells → Leaves (K c) l → Enters (K (c + l.dir)) l →
      outVal (K c) (T c) l ≤ inVal (K (c + l.dir)) (T (c + l.dir)) l) :
    assemble cells K ∈ RealTriangularDoorPlacement := by
  have hθ (c : Cell) : ∃ θ : ℝ, ∀ ge, c ∈ cells → K c = .inv ge → ∀ i < (pieces (.inv ge)).length,
      Separated (hingeCorners (((corner c + pivot ge).1 : ℝ), ((corner c + pivot ge).2 : ℝ)) (Real.cos θ) (Real.sin θ))
        ((pieceAt (.inv ge) i).corners (corner c) ((pieceAt (.inv ge) i).shiftAt (T c))) := by
    by_cases h : c ∈ cells ∧ ∃ ge, K c = .inv ge
    · obtain ⟨h1, ge, h2⟩ := h
      obtain ⟨θ, hθ⟩ := exists_hinge (hT c h1) (hp c h1 ge h2)
      refine ⟨θ, fun ge' _ h3 => ?_⟩
      rw [h2] at h3
      cases h3
      exact hθ (corner c)
    · exact ⟨0, fun ge h1 h2 => absurd ⟨h1, ge, h2⟩ h⟩
  choose θ hθ using hθ
  have hin (c : Cell) (ge : Bool) := hinge_rightIsosceles (((corner c + pivot ge).1 : ℝ), ((corner c + pivot ge).2 : ℝ))
    (Real.cos_sq_add_sin_sq (θ c))
  refine (assemble_mem_iff hc K).2 ⟨fun c i => (pieceAt (K c) i).shiftAt (T c), θ, fun s h => ?_, fun s h s' h' hne => ?_,
    fun s h r h' => ?_, fun r h r' h' hne => ?_⟩
  · exact Piece.allowed_shiftAt _ (hT _ (mem_slots.1 h).1)
  · obtain ⟨c, i⟩ := s
    obtain ⟨c', i'⟩ := s'
    obtain ⟨h1, h2⟩ := mem_slots.1 h
    obtain ⟨h1', h2'⟩ := mem_slots.1 h'
    simp only at h1 h2 h1' h2' ⊢
    have a := Piece.allowed_shiftAt (pieceAt (K c) i) (hT c h1)
    have a' := Piece.allowed_shiftAt (pieceAt (K c') i') (hT c' h1')
    rw [Piece.apart_iff (legs_pieceAt h2) (legs_pieceAt h2')]
    by_cases hcc : c = c'
    · subst hcc
      have hii : i ≠ i' := fun e => hne (by rw [e])
      have key : Piece.sepOk (side (K c)) (pieceAt (K c) i) (pieceAt (K c) i') = true ∨
          Piece.sepOk (side (K c)) (pieceAt (K c) i') (pieceAt (K c) i) = true := by
        simp only [pieceAt, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h2']
        rcases lt_or_gt_of_ne hii with hlt | hlt
        · exact List.pairwise_iff_getElem.1 (sepOk_pieces (K c)) i i' h2 h2' hlt
        · exact (List.pairwise_iff_getElem.1 (sepOk_pieces (K c)) i' i h2' h2 hlt).symm
      rcases key with key | key
      · exact Piece.sepOk.separated key (hT c h1) (hs c h1) _
      · exact (Piece.sepOk.separated key (hT c h1) (hs c h1) _).symm
    · by_cases t1 : ∃ l : Lane, c' = c + l.dir ∧ (pieceAt (K c) i).key = l.exit ∧ (pieceAt (K c') i').key = l.entry
      · obtain ⟨l, rfl, k1, k2⟩ := t1
        rw [transition k1 k2 (along_of_allowed h2 (.inl k1) a) (along_of_allowed h2' (.inr k2) a')]
        have e1 := (idx_unique _ i h2 l).1 k1
        have e2 := (idx_unique _ i' h2' l).2 k2
        have := ht c h1 l h1' (by rw [Leaves, e1]; exact h2) (by rw [Enters, e2]; exact h2')
        rwa [outVal, inVal, e1, e2] at this
      · by_cases t2 : ∃ l : Lane, c = c' + l.dir ∧ (pieceAt (K c') i').key = l.exit ∧ (pieceAt (K c) i).key = l.entry
        · obtain ⟨l, rfl, k1, k2⟩ := t2
          refine Separated.symm ?_
          rw [transition k1 k2 (along_of_allowed h2' (.inl k1) a') (along_of_allowed h2 (.inr k2) a)]
          have e1 := (idx_unique _ i' h2' l).1 k1
          have e2 := (idx_unique _ i h2 l).2 k2
          have := ht c' h1' l h1 (by rw [Leaves, e1]; exact h2') (by rw [Enters, e2]; exact h2)
          rwa [outVal, inVal, e1, e2] at this
        · exact separated_of_ne (pieceAt_mem h2) (pieceAt_mem h2') hcc
            (fun l e k1 k2 => t1 ⟨l, e, k1, k2⟩) (fun l e k1 k2 => t2 ⟨l, e, k1, k2⟩) a a'
  · obtain ⟨c, i⟩ := s
    obtain ⟨c', ge⟩ := r
    obtain ⟨h1, h2⟩ := mem_slots.1 h
    obtain ⟨h1', h2'⟩ := mem_pivots.1 h'
    simp only at h1 h2 h1' h2' ⊢
    rw [rotated_hinge, disjoint_interior_iff (corners_rightIsosceles h2 _ _) (hin c' ge)]
    by_cases hcc : c = c'
    · subst hcc
      rw [h2'] at h2 ⊢
      exact (hθ c ge h1 h2' i h2).symm
    · exact hinge_piece_sep hcc _ (pieceAt_mem h2) (Piece.allowed_shiftAt _ (hT c h1))
  · obtain ⟨c, ge⟩ := r
    obtain ⟨c', ge'⟩ := r'
    have hcc : c ≠ c' := by
      rintro rfl
      have := (mem_pivots.1 h).2.symm.trans (mem_pivots.1 h').2
      simp only [Kind.inv.injEq] at this
      exact hne (by rw [this])
    rw [rotated_hinge, rotated_hinge, disjoint_interior_iff (hin c ge) (hin c' ge')]
    exact hinge_sep hcc _ _

/-- **Every solution transmits pushes.** -/
theorem exists_fits {cells : List Cell} (hc : cells.Nodup) {K : Cell → Kind}
    (h : assemble cells K ∈ RealTriangularDoorPlacement) : ∃ w : Cell → ℕ → Plane,
      (∀ c ∈ cells, Fits (K c) (corner c) (w c)) ∧
      (∀ c ∈ cells, ∀ ge, K c = .inv ge → Product ge (inPush (K c) (w c) .R) (inPush (K c) (w c) .L)) ∧
      ∀ c ∈ cells, ∀ l : Lane, c + l.dir ∈ cells → Leaves (K c) l → Enters (K (c + l.dir)) l →
        outPush (K c) (w c) l ≤ inPush (K (c + l.dir)) (w (c + l.dir)) l := by
  obtain ⟨w, θ, h1, h2, h3, -⟩ := (assemble_mem_iff hc K).1 h
  have hf : ∀ c ∈ cells, Fits (K c) (corner c) (w c) := fun c hcc =>
    ⟨fun i hi => h1 (c, i) (mem_slots.2 ⟨hcc, hi⟩), fun i hi j hj hij =>
      h2 (c, i) (mem_slots.2 ⟨hcc, hi⟩) (c, j) (mem_slots.2 ⟨hcc, hj⟩) fun e => hij (Prod.ext_iff.1 e).2⟩
  refine ⟨w, hf, fun c hcc ge hge => ?_, fun c hcc l hl g1 g2 => ?_⟩
  · have f := hf c hcc
    have h3 := fun i (hi : i < (pieces (K c)).length) =>
      h3 (c, i) (mem_slots.2 ⟨hcc, hi⟩) (c, ge) (mem_pivots.2 ⟨hcc, hge⟩)
    simp only [hge] at f h3 ⊢
    exact f.product h3
  · have k1 := (key_idx (K c) l).1 g1
    have k2 := (key_idx (K (c + l.dir)) l).2 g2
    have a1 := h1 (c, _) (mem_slots.2 ⟨hcc, g1⟩)
    have a2 := h1 (c + l.dir, _) (mem_slots.2 ⟨hl, g2⟩)
    have := (Piece.apart_iff (legs_pieceAt g1) (legs_pieceAt g2)).1 <| h2 (c, _) (mem_slots.2 ⟨hcc, g1⟩) (c + l.dir, _) (mem_slots.2 ⟨hl, g2⟩) fun e => by
      have := (Prod.ext_iff.1 e).1
      cases l <;> simp [Lane.dir, Prod.ext_iff] at this
    exact (transition k1 k2 (along_of_allowed g1 (.inl k1) a1) (along_of_allowed g2 (.inr k2) a2)).1 this

end Doors.Real
