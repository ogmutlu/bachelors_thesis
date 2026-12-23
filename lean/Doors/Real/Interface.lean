import Doors.Real.TileFacts

/-!
# Neighbouring tiles

Pieces of different tiles never meet, except that the last triangle of a lane pushes the first
triangle of the same lane in the next tile.
-/

namespace Doors.Real

/-- An axis-parallel rectangle: left, right, bottom, top. -/
abbrev Box := ℤ × ℤ × ℤ × ℤ

/-- All corners lie in the box, which is moved by `o`. -/
def InBox (t : Plane × Plane × Plane) (o : ℤ × ℤ) (b : Box) : Prop :=
  ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set Plane),
    (o.1 + b.1 ≤ p.1 ∧ p.1 ≤ o.1 + b.2.1) ∧ o.2 + b.2.2.1 ≤ p.2 ∧ p.2 ≤ o.2 + b.2.2.2

/-- Triangles in boxes that do not overlap are separated. -/
theorem separated_of_box {t t' : Plane × Plane × Plane} {o o' : ℤ × ℤ} {b b' : Box} (h : InBox t o b)
    (h' : InBox t' o' b') (hb : o.1 + b.2.1 ≤ o'.1 + b'.1 ∨ o'.1 + b'.2.1 ≤ o.1 + b.1 ∨
      o.2 + b.2.2.2 ≤ o'.2 + b'.2.2.1 ∨ o'.2 + b'.2.2.2 ≤ o.2 + b.2.2.1) : Separated t t' := by
  rcases hb with hb | hb | hb | hb
  · have hb : (o.1 + b.2.1 : ℝ) ≤ o'.1 + b'.1 := by exact_mod_cast hb
    exact ⟨-1, 0, -(o.1 + b.2.1), by norm_num, fun p hp => by linarith [(h p hp).1.2],
      fun p hp => by linarith [(h' p hp).1.1]⟩
  · have hb : (o'.1 + b'.2.1 : ℝ) ≤ o.1 + b.1 := by exact_mod_cast hb
    exact ⟨1, 0, o.1 + b.1, by norm_num, fun p hp => by linarith [(h p hp).1.1],
      fun p hp => by linarith [(h' p hp).1.2]⟩
  · have hb : (o.2 + b.2.2.2 : ℝ) ≤ o'.2 + b'.2.2.1 := by exact_mod_cast hb
    exact ⟨0, -1, -(o.2 + b.2.2.2), by norm_num, fun p hp => by linarith [(h p hp).2.2],
      fun p hp => by linarith [(h' p hp).2.1]⟩
  · have hb : (o'.2 + b'.2.2.2 : ℝ) ≤ o.2 + b.2.2.1 := by exact_mod_cast hb
    exact ⟨0, 1, o.2 + b.2.2.1, by norm_num, fun p hp => by linarith [(h p hp).2.1],
      fun p hp => by linarith [(h' p hp).2.2]⟩

/-- The space that a piece needs for all shifts. -/
def Piece.box (A : Piece) : Box :=
  (A.ax + min 0 A.lx, A.ax + max 0 A.lx + ran A.sx, A.ay + min 0 A.ly, A.ay + max 0 A.ly + ran A.sy)

theorem Piece.inBox (A : Piece) (o : ℤ × ℤ) {u : Plane} (hu : A.Allowed u) : InBox (A.corners o u) o A.box := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have a1 : min 0 (A.lx : ℝ) ≤ 0 := min_le_left _ _
  have a2 : min 0 (A.lx : ℝ) ≤ A.lx := min_le_right _ _
  have a3 : 0 ≤ max 0 (A.lx : ℝ) := le_max_left _ _
  have a4 : A.lx ≤ max 0 (A.lx : ℝ) := le_max_right _ _
  have b1 : min 0 (A.ly : ℝ) ≤ 0 := min_le_left _ _
  have b2 : min 0 (A.ly : ℝ) ≤ A.ly := min_le_right _ _
  have b3 : 0 ≤ max 0 (A.ly : ℝ) := le_max_left _ _
  have b4 : A.ly ≤ max 0 (A.ly : ℝ) := le_max_right _ _
  intro p hp
  simp only [Piece.corners, axisCorners, Piece.leg, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  simp only [Piece.box]
  push_cast
  rcases hp with rfl | rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith

/-- The box is not empty and lies in the tile. -/
def Box.Inside (b : Box) : Prop :=
  (0 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ 128) ∧ 0 ≤ b.2.2.1 ∧ b.2.2.1 < b.2.2.2 ∧ b.2.2.2 ≤ 128

/-- The boxes do not overlap. -/
def Box.Off (b b' : Box) : Prop :=
  b.2.1 ≤ b'.1 ∨ b'.2.1 ≤ b.1 ∨ b.2.2.2 ≤ b'.2.2.1 ∨ b'.2.2.2 ≤ b.2.2.1

instance (b : Box) : Decidable b.Inside := inferInstanceAs (Decidable (_ ∧ _))
instance (b b' : Box) : Decidable (b.Off b') := inferInstanceAs (Decidable (_ ∨ _))

namespace Lane

/-- The space of the last triangle of a lane. -/
def exitBox : Lane → Box
  | .R => (120, 135, 72, 80) | .L => (-7, 8, 48, 56) | .U => (72, 80, 120, 135) | .D => (48, 56, -7, 8)

/-- The part of a tile that the last triangle of the previous tile may use. -/
def zone : Lane → Box
  | .R => (0, 7, 72, 80) | .L => (121, 128, 48, 56) | .U => (72, 80, 0, 7) | .D => (48, 56, 121, 128)

end Lane

theorem box_pieces : ∀ k, ∀ A ∈ pieces k, A.box.Inside ∨ ∃ l : Lane, A.key = l.exit ∧ A.box = l.exitBox := by
  decide +kernel

theorem zone_pieces : ∀ k, ∀ A ∈ pieces k, ∀ l : Lane, A.key = l.entry ∨ A.box.Off l.zone := by
  decide +kernel

/-- The lower left corner of a tile. -/
def corner (c : ℤ × ℤ) : ℤ × ℤ := (128 * c.1, 128 * c.2)

/-- The boxes of pieces of different tiles do not overlap, except at a transition. -/
theorem off_of_ne {b b' : Box} {c c' : ℤ × ℤ} (hc : c ≠ c')
    (h : b.Inside ∨ ∃ l : Lane, b = l.exitBox ∧ (c' = c + l.dir → b'.Off l.zone))
    (h' : b'.Inside ∨ ∃ l : Lane, b' = l.exitBox ∧ (c = c' + l.dir → b.Off l.zone)) :
    (corner c).1 + b.2.1 ≤ (corner c').1 + b'.1 ∨ (corner c').1 + b'.2.1 ≤ (corner c).1 + b.1 ∨
      (corner c).2 + b.2.2.2 ≤ (corner c').2 + b'.2.2.1 ∨ (corner c').2 + b'.2.2.2 ≤ (corner c).2 + b.2.2.1 := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨b1', b2', b3', b4'⟩ := b'
  simp only [ne_eq, Prod.mk.injEq, not_and_or] at hc
  simp only [corner]
  rcases h with h | ⟨l, h, g⟩ <;> rcases h' with h' | ⟨l', h', g'⟩
  · simp only [Box.Inside] at h h'
    omega
  · cases l' <;> simp only [Lane.exitBox, Prod.mk.injEq] at h' <;>
      simp only [Lane.dir, Lane.zone, Prod.mk_add_mk, Prod.mk.injEq, Box.Off, Box.Inside] at h g' <;> omega
  · cases l <;> simp only [Lane.exitBox, Prod.mk.injEq] at h <;>
      simp only [Lane.dir, Lane.zone, Prod.mk_add_mk, Prod.mk.injEq, Box.Off, Box.Inside] at h' g <;> omega
  · cases l <;> simp only [Lane.exitBox, Prod.mk.injEq] at h <;>
      simp only [Lane.dir, Lane.zone, Prod.mk_add_mk, Prod.mk.injEq, Box.Off] at g <;>
      cases l' <;> simp only [Lane.exitBox, Prod.mk.injEq] at h' <;>
      simp only [Lane.dir, Lane.zone, Prod.mk_add_mk, Prod.mk.injEq, Box.Off] at g' <;> omega

/-- **Pieces of different tiles** are separated, except at a transition. -/
theorem separated_of_ne {k k' : Kind} {A B : Piece} (hA : A ∈ pieces k) (hB : B ∈ pieces k') {c c' : ℤ × ℤ}
    (hc : c ≠ c') (h : ∀ l : Lane, c' = c + l.dir → A.key = l.exit → B.key ≠ l.entry)
    (h' : ∀ l : Lane, c = c' + l.dir → B.key = l.exit → A.key ≠ l.entry) {u w : Plane}
    (hu : A.Allowed u) (hw : B.Allowed w) : Separated (A.corners (corner c) u) (B.corners (corner c') w) := by
  refine separated_of_box (A.inBox _ hu) (B.inBox _ hw) (off_of_ne hc ?_ ?_)
  · refine (box_pieces k A hA).imp id fun ⟨l, h1, h2⟩ => ⟨l, h2, fun e => ?_⟩
    exact (zone_pieces k' B hB l).resolve_left (h l e h1)
  · refine (box_pieces k' B hB).imp id fun ⟨l, h1, h2⟩ => ⟨l, h2, fun e => ?_⟩
    exact (zone_pieces k A hA l).resolve_left (h' l e h1)

/-! ### Transitions -/

/-- The last triangle of a lane. -/
def exitPiece (l : Lane) : Piece :=
  ⟨l.exit.1, l.exit.2.1, l.exit.2.2.1, l.exit.2.2.2, if l.dir.1 = 0 then none else some (0, false),
    if l.dir.2 = 0 then none else some (0, false)⟩

/-- The first triangle of a lane in the next tile. -/
def nextPiece (l : Lane) : Piece :=
  ⟨l.entry.1 + 128 * l.dir.1, l.entry.2.1 + 128 * l.dir.2, l.entry.2.2.1, l.entry.2.2.2,
    if l.dir.1 = 0 then none else some (0, false), if l.dir.2 = 0 then none else some (0, false)⟩

theorem contactOk_next : ∀ l : Lane, Piece.contactOk l.dir (exitPiece l) (nextPiece l) = true ∧
    Piece.gap l.dir (exitPiece l) (nextPiece l) = 0 ∧ l.dir ∈ D8 := by decide +kernel

/-- The shift belongs to a lane. -/
def Lane.Along (l : Lane) (u : Plane) : Prop :=
  if l.dir.1 = 0 then u.1 = 0 ∧ 0 ≤ u.2 ∧ u.2 ≤ 7 else u.2 = 0 ∧ 0 ≤ u.1 ∧ u.1 ≤ 7

theorem corners_exit {A : Piece} {l : Lane} (h : A.key = l.exit) (o : ℤ × ℤ) (u : Plane) :
    A.corners o u = (exitPiece l).corners o u := by
  simp only [Piece.key, Prod.ext_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Piece.corners, Piece.leg, exitPiece, ← h1, ← h2, ← h3, ← h4]

theorem corners_entry {B : Piece} {l : Lane} (h : B.key = l.entry) (c : ℤ × ℤ) (u : Plane) :
    B.corners (corner (c + l.dir)) u = (nextPiece l).corners (corner c) u := by
  simp only [Piece.key, Prod.ext_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Piece.corners, Piece.leg, nextPiece, corner, ← h1, ← h2, ← h3, ← h4, Prod.fst_add, Prod.snd_add]
  push_cast
  congr 1 <;> ring

theorem push_iff {l : Lane} {u w : Plane} (hu : l.Along u) (hw : l.Along w) :
    (Piece.gap l.dir (exitPiece l) (nextPiece l) + l.dir.1 * u.1 + l.dir.2 * u.2 - l.dir.1 * w.1 - l.dir.2 * w.2 ≤ (0 : ℝ)) ↔
      l.push u ≤ l.push w := by
  rw [(contactOk_next l).2.1]
  cases l <;> simp [Lane.dir, Lane.push, Lane.Along] at * <;> constructor <;> intro h <;> linarith

theorem along_allowed {l : Lane} {u : Plane} (hu : l.Along u) :
    (exitPiece l).Allowed u ∧ (nextPiece l).Allowed u := by
  cases l <;> simp [Lane.dir, Lane.Along] at hu <;>
    simp [Piece.Allowed, exitPiece, nextPiece, Lane.dir, ran, hu]

/-- At a transition, the triangles are disjoint if and only if the push is passed on. -/
theorem transition {A B : Piece} {l : Lane} (hA : A.key = l.exit) (hB : B.key = l.entry) {c : ℤ × ℤ} {u w : Plane}
    (hu : l.Along u) (hw : l.Along w) :
    Separated (A.corners (corner c) u) (B.corners (corner (c + l.dir)) w) ↔ l.push u ≤ l.push w := by
  rw [corners_exit hA, corners_entry hB]
  have h1 : Legs (exitPiece l).leg := (by decide +kernel : ∀ l, Legs (exitPiece l).leg) l
  have h2 : Legs (nextPiece l).leg := (by decide +kernel : ∀ l, Legs (nextPiece l).leg) l
  constructor
  · intro h
    exact (push_iff hu hw).1 (Piece.contactOk.le (contactOk_next l).1 (along_allowed hu).1 (along_allowed hw).2
      ((Piece.apart_iff h1 h2).2 h))
  · intro h
    exact SepDir.separated (contactOk_next l).2.2 (Piece.sepDir_iff.2 ((push_iff hu hw).2 h))

end Doors.Real
