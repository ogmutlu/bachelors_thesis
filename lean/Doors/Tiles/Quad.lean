import Doors.Circular.Conflict

/-!
# A fast interference test for horizontal and vertical doors of equal length

Such a circular door is a quarter disk with legs parallel to the axes. In each coordinate, two doors
either extend in the same direction or towards each other. This gives closed formulas that are cheap
enough to check whole gadgets by computation in the kernel.
-/

namespace Doors

/-- A quarter disk with axis-parallel legs: the hinge and the direction of the legs, where `true`
means right or up. -/
structure Quad where
  /-- The hinge. -/
  x : ℤ
  /-- The hinge. -/
  y : ℤ
  /-- The horizontal leg points to the right. -/
  right : Bool
  /-- The vertical leg points up. -/
  up : Bool
  deriving DecidableEq, Repr

/-- The number with the sign given by the direction. -/
def signed (s : Bool) (z : ℤ) : ℤ := if s then z else -z

/-- The points of the quarter disk with radius `L`. -/
def Quad.Mem (L : ℕ) (q : Quad) (v : Plane) : Prop :=
  0 ≤ (if q.right then v.1 - q.x else q.x - v.1) ∧ 0 ≤ (if q.up then v.2 - q.y else q.y - v.2) ∧
    (v.1 - q.x) ^ 2 + (v.2 - q.y) ^ 2 ≤ (L : ℝ) ^ 2

/-- The test, where `g` and `k` are the distances between the hinges in the directions of the first
door, and `s`, `t` tell whether the doors extend in the same horizontal and vertical direction. -/
def quadTest (L : ℤ) (s t : Bool) (g k : ℤ) : Bool :=
  if s then
    if t then decide (max g 0 * max g 0 + max k 0 * max k 0 ≤ L * L) &&
      decide (max (-g) 0 * max (-g) 0 + max (-k) 0 * max (-k) 0 ≤ L * L)
    else decide (0 ≤ k) && decide (g * g ≤ L * L) &&
      (decide (k ≤ L) || decide ((k - L) * (k - L) + g * g ≤ L * L))
  else
    if t then decide (0 ≤ g) && decide (k * k ≤ L * L) &&
      (decide (g ≤ L) || decide ((g - L) * (g - L) + k * k ≤ L * L))
    else decide (0 ≤ g) && decide (0 ≤ k) && decide (g * g + k * k ≤ 4 * (L * L))

/-- The fast test for two quarter disks. -/
def quadConflict (L : ℤ) (p q : Quad) : Bool :=
  quadTest L (p.right == q.right) (p.up == q.up) (signed p.right (q.x - p.x))
    (signed p.up (q.y - p.y))

/-- Two doors in one coordinate: `a` and `b` are the distances of a point from the two hinges. -/
def Meets (same : Bool) (g a b : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ (if same then a - b = g else a + b = g)

theorem facing_iff {L g k : ℝ} (hL : 0 ≤ L) :
    (∃ a b c d : ℝ, Meets false g a b ∧ Meets true k c d ∧ a ^ 2 + c ^ 2 ≤ L ^ 2 ∧
      b ^ 2 + d ^ 2 ≤ L ^ 2) ↔
    (0 ≤ g ∧ k ^ 2 ≤ L ^ 2) ∧ (g ≤ L ∨ (g - L) ^ 2 + k ^ 2 ≤ L ^ 2) := by
  simp only [Meets, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rintro ⟨a, b, c, d, ⟨ha, hb, hg⟩, ⟨hc, hd, hk⟩, h1, h2⟩
    have a1 : a ≤ L := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg c]) hL).2
    have b1 : b ≤ L := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg d]) hL).2
    have k1 : k ^ 2 ≤ c ^ 2 ∨ k ^ 2 ≤ d ^ 2 := by
      rcases le_total d c with h | h
      · left; nlinarith
      · right; nlinarith
    refine ⟨⟨by linarith, by rcases k1 with h | h <;> nlinarith [sq_nonneg a, sq_nonneg b]⟩, ?_⟩
    refine or_iff_not_imp_left.2 fun h => ?_
    have h := not_le.1 h
    rcases k1 with h' | h'
    · nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h.le)]
    · nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 h.le)]
  · rintro ⟨⟨hg, hk⟩, h⟩
    -- the door that is closer in the second coordinate reaches as far as possible
    obtain ⟨m, n, hm, hn, hm', e⟩ : ∃ m n : ℝ, 0 ≤ m ∧ 0 ≤ n ∧ m + n = g ∧
        n ≤ L ∧ m ^ 2 + k ^ 2 ≤ L ^ 2 := by
      rcases h with h | h
      · exact ⟨0, g, le_rfl, hg, by ring, h, by linarith⟩
      · rcases le_total g L with h' | h'
        · exact ⟨0, g, le_rfl, hg, by ring, h', by linarith⟩
        · exact ⟨g - L, L, by linarith, hL, by ring, le_rfl, h⟩
    have hn' : n ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hn e.1 2
    rcases le_total 0 k with h0 | h0
    · exact ⟨m, n, k, 0, ⟨hm, hn, hm'⟩, ⟨h0, le_rfl, by ring⟩, e.2, by linarith⟩
    · exact ⟨n, m, 0, -k, ⟨hn, hm, by linarith⟩, ⟨le_rfl, by linarith, by ring⟩, by linarith,
        by rw [neg_sq]; exact e.2⟩

theorem quadTest_iff (L : ℕ) (s t : Bool) (g k : ℤ) : quadTest L s t g k = true ↔
    ∃ a b c d : ℝ, Meets s g a b ∧ Meets t k c d ∧ a ^ 2 + c ^ 2 ≤ (L : ℝ) ^ 2 ∧
      b ^ 2 + d ^ 2 ≤ (L : ℝ) ^ 2 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  cases s <;> cases t
  · -- towards each other in both coordinates
    simp only [quadTest, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, Meets]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h1 : (0 : ℝ) ≤ g := by exact_mod_cast h1
      have h2 : (0 : ℝ) ≤ k := by exact_mod_cast h2
      have h3 : (g : ℝ) * g + k * k ≤ 4 * (L * L) := by exact_mod_cast h3
      exact ⟨g / 2, g / 2, k / 2, k / 2, ⟨by linarith, by linarith, by ring⟩,
        ⟨by linarith, by linarith, by ring⟩, by nlinarith, by nlinarith⟩
    · rintro ⟨a, b, c, d, ⟨ha, hb, hg⟩, ⟨hc, hd, hk⟩, h1, h2⟩
      have g0 : (0 : ℝ) ≤ g := by linarith
      have k0 : (0 : ℝ) ≤ k := by linarith
      refine ⟨⟨by exact_mod_cast g0, by exact_mod_cast k0⟩, ?_⟩
      have : (g : ℝ) * g + k * k ≤ 4 * (L * L) := by
        rw [← hg, ← hk]; nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]
      exact_mod_cast this
  · rw [facing_iff hL]
    simp only [quadTest, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, sq]
    norm_cast
  · have := facing_iff (L := (L : ℝ)) (g := k) (k := g) hL
    have swap : (∃ a b c d : ℝ, Meets true g a b ∧ Meets false k c d ∧ a ^ 2 + c ^ 2 ≤ (L : ℝ) ^ 2 ∧
        b ^ 2 + d ^ 2 ≤ (L : ℝ) ^ 2) ↔ ∃ a b c d : ℝ, Meets false k a b ∧ Meets true g c d ∧
        a ^ 2 + c ^ 2 ≤ (L : ℝ) ^ 2 ∧ b ^ 2 + d ^ 2 ≤ (L : ℝ) ^ 2 :=
      ⟨fun ⟨a, b, c, d, h1, h2, h3, h4⟩ => ⟨c, d, a, b, h2, h1, by linarith, by linarith⟩,
        fun ⟨a, b, c, d, h1, h2, h3, h4⟩ => ⟨c, d, a, b, h2, h1, by linarith, by linarith⟩⟩
    rw [swap, this]
    simp only [quadTest, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, sq]
    norm_cast
  · -- the same direction in both coordinates
    simp only [quadTest, ite_true, Bool.and_eq_true, decide_eq_true_eq, Meets]
    constructor
    · rintro ⟨h1, h2⟩
      have h1 : (max g 0 : ℝ) * max (g : ℝ) 0 + max (k : ℝ) 0 * max (k : ℝ) 0 ≤ L * L := by
        exact_mod_cast h1
      have h2 : (max (-g) 0 : ℝ) * max (-g : ℝ) 0 + max (-k : ℝ) 0 * max (-k : ℝ) 0 ≤ L * L := by
        exact_mod_cast h2
      have e (z : ℝ) : max z 0 - max (-z) 0 = z := by
        rcases le_total 0 z with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      exact ⟨max g 0, max (-g) 0, max k 0, max (-k) 0, ⟨le_max_right _ _, le_max_right _ _, e _⟩,
        ⟨le_max_right _ _, le_max_right _ _, e _⟩, by nlinarith, by nlinarith⟩
    · rintro ⟨a, b, c, d, ⟨ha, hb, hg⟩, ⟨hc, hd, hk⟩, h1, h2⟩
      have m {z w : ℝ} (hw : 0 ≤ w) (h : z ≤ w) : max z 0 * max z 0 ≤ w ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ (le_max_right _ _) (max_le h hw) 2
      have r1 : max (g : ℝ) 0 * max (g : ℝ) 0 + max (k : ℝ) 0 * max (k : ℝ) 0 ≤ L * L := by
        have := m ha (show (g : ℝ) ≤ a by linarith)
        have := m hc (show (k : ℝ) ≤ c by linarith)
        nlinarith
      have r2 : max (-g : ℝ) 0 * max (-g : ℝ) 0 + max (-k : ℝ) 0 * max (-k : ℝ) 0 ≤ L * L := by
        have := m hb (show (-g : ℝ) ≤ b by linarith)
        have := m hd (show (-k : ℝ) ≤ d by linarith)
        nlinarith
      exact ⟨by exact_mod_cast r1, by exact_mod_cast r2⟩

/-- The fast test decides whether the quarter disks have a common point. -/
theorem quadConflict_iff (L : ℕ) (p q : Quad) :
    quadConflict L p q = true ↔ ∃ v, p.Mem L v ∧ q.Mem L v := by
  rw [quadConflict, quadTest_iff]
  obtain ⟨px, py, pr, pu⟩ := p
  obtain ⟨qx, qy, qr, qu⟩ := q
  -- the distances from the hinges, as functions of the point
  constructor
  · rintro ⟨a, b, c, d, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
    refine ⟨(if pr then px + a else px - a, if pu then py + c else py - c), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · cases pr <;> simpa using h1
      · cases pu <;> simpa using h4
      · cases pr <;> cases pu <;> simpa using h7
    · have e1 : (if qr then ((if pr then px + a else px - a : ℝ)) - qx
          else qx - (if pr then px + a else px - a : ℝ)) = b := by
        cases pr <;> cases qr <;> simp [signed] at h3 ⊢ <;> linarith
      have e2 : (if qu then ((if pu then py + c else py - c : ℝ)) - qy
          else qy - (if pu then py + c else py - c : ℝ)) = d := by
        cases pu <;> cases qu <;> simp [signed] at h6 ⊢ <;> linarith
      refine ⟨by simp only [e1]; exact h2, by simp only [e2]; exact h5, ?_⟩
      have s1 : ((if pr then px + a else px - a : ℝ) - qx) ^ 2 = b ^ 2 := by
        rw [← e1]; cases qr <;> simp; ring
      have s2 : ((if pu then py + c else py - c : ℝ) - qy) ^ 2 = d ^ 2 := by
        rw [← e2]; cases qu <;> simp; ring
      simp only [s1, s2]; exact h8
  · rintro ⟨⟨X, Y⟩, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨if pr then X - px else px - X, if qr then X - qx else qx - X,
      if pu then Y - py else py - Y, if qu then Y - qy else qy - Y, ⟨h1, h4, ?_⟩, ⟨h2, h5, ?_⟩,
      ?_, ?_⟩
    · cases pr <;> cases qr <;> simp [signed]
    · cases pu <;> cases qu <;> simp [signed]
    · refine le_trans (le_of_eq ?_) h3; cases pr <;> cases pu <;> simp <;> ring
    · refine le_trans (le_of_eq ?_) h6; cases qr <;> cases qu <;> simp <;> ring

end Doors
