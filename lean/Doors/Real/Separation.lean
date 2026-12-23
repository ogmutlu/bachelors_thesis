import Doors.Triangles
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# Separating lines

Two triangles have disjoint interiors if and only if a line separates their corners.
-/

namespace Doors.Real

open Set

/-- The triangle with the given corners. -/
def tri (t : Plane × Plane × Plane) : Set Plane := convexHull ℝ {t.1, t.2.1, t.2.2}

/-- A right angle at the first corner, between two sides of equal positive length. -/
def RightIsosceles (t : Plane × Plane × Plane) : Prop :=
  let u := t.2.1 - t.1
  let v := t.2.2 - t.1
  0 < u.1 ^ 2 + u.2 ^ 2 ∧ u.1 * v.1 + u.2 * v.2 = 0 ∧ v.1 ^ 2 + v.2 ^ 2 = u.1 ^ 2 + u.2 ^ 2

theorem convex_tri (t : Plane × Plane × Plane) : Convex ℝ (tri t) := convex_convexHull ℝ _

theorem combination_mem {S : Set Plane} (hS : Convex ℝ S) {x y z : Plane} {k l m : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (hz : z ∈ S) (hk : 0 ≤ k) (hl : 0 ≤ l) (hm : 0 ≤ m) (h : k + l + m = 1) :
    k • x + l • y + m • z ∈ S := by
  have := hS.sum_mem (t := Finset.univ) (w := ![k, l, m]) (z := ![x, y, z])
    (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three] using h)
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

theorem tri_nonempty_interior {t : Plane × Plane × Plane} (ht : RightIsosceles t) :
    (interior (tri t)).Nonempty := by
  obtain ⟨⟨a1, a2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩⟩ := t
  obtain ⟨hD, h0, h1⟩ := ht
  simp only [Prod.mk_sub_mk] at hD h0 h1
  set u1 := p1 - a1 with hu1
  set u2 := p2 - a2 with hu2
  set v1 := q1 - a1 with hv1
  set v2 := q2 - a2 with hv2
  set D := u1 ^ 2 + u2 ^ 2 with hDdef
  -- the coordinates with respect to the two catheti
  let s : Plane → ℝ := fun z => (z.1 - a1) * u1 + (z.2 - a2) * u2
  let r : Plane → ℝ := fun z => (z.1 - a1) * v1 + (z.2 - a2) * v2
  let U : Set Plane := {z | 0 < s z} ∩ {z | 0 < r z} ∩ {z | s z + r z < D}
  have cs : Continuous s := by fun_prop
  have cr : Continuous r := by fun_prop
  have hU : IsOpen U := ((isOpen_lt continuous_const cs).inter (isOpen_lt continuous_const cr)).inter
    (isOpen_lt (cs.add cr) continuous_const)
  have hsub : U ⊆ tri ((a1, a2), (p1, p2), (q1, q2)) := by
    rintro ⟨x, y⟩ ⟨⟨h2, h3⟩, h4⟩
    simp only [mem_ofPred_eq] at h2 h3 h4
    have key1 : s (x, y) * u1 + r (x, y) * v1 = D * (x - a1) := by
      have e1 : u1 ^ 2 + v1 ^ 2 = D := by
        have : (u1 ^ 2 + v1 ^ 2 - D) * D = 0 := by
          have : (u1 ^ 2 + v1 ^ 2 - D) * D = v1 ^ 2 * (u1 ^ 2 + u2 ^ 2) - u2 ^ 2 * (v1 ^ 2 + v2 ^ 2) := by
            rw [h1, hDdef]; ring
          rw [this]
          have : v1 * u1 = -(u2 * v2) := by linarith
          calc _ = (v1 * u1) ^ 2 - (u2 * v2) ^ 2 := by ring
            _ = 0 := by rw [this]; ring
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h hD.ne'
      have e2 : u1 * u2 + v1 * v2 = 0 := by
        have : (u1 * u2 + v1 * v2) * D = 0 := by
          have : (u1 * u2 + v1 * v2) * D = u1 * u2 * (v1 ^ 2 + v2 ^ 2) + v1 * v2 * (u1 ^ 2 + u2 ^ 2) := by
            rw [h1, hDdef]; ring
          rw [this]
          calc _ = (u1 * v1 + u2 * v2) * (u2 * v1 + u1 * v2) := by ring
            _ = 0 := by rw [h0, zero_mul]
        exact (mul_eq_zero.1 this).resolve_right hD.ne'
      simp only [s, r]
      linear_combination (x - a1) * e1 + (y - a2) * e2
    have key2 : s (x, y) * u2 + r (x, y) * v2 = D * (y - a2) := by
      have e1 : u2 ^ 2 + v2 ^ 2 = D := by
        have : (u2 ^ 2 + v2 ^ 2 - D) * D = 0 := by
          have : (u2 ^ 2 + v2 ^ 2 - D) * D = v2 ^ 2 * (u1 ^ 2 + u2 ^ 2) - u1 ^ 2 * (v1 ^ 2 + v2 ^ 2) := by
            rw [h1, hDdef]; ring
          rw [this]
          have : v1 * u1 = -(u2 * v2) := by linarith
          calc _ = (u2 * v2) ^ 2 - (v1 * u1) ^ 2 := by ring
            _ = 0 := by rw [this]; ring
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h hD.ne'
      have e2 : u1 * u2 + v1 * v2 = 0 := by
        have : (u1 * u2 + v1 * v2) * D = 0 := by
          have : (u1 * u2 + v1 * v2) * D = u1 * u2 * (v1 ^ 2 + v2 ^ 2) + v1 * v2 * (u1 ^ 2 + u2 ^ 2) := by
            rw [h1, hDdef]; ring
          rw [this]
          calc _ = (u1 * v1 + u2 * v2) * (u2 * v1 + u1 * v2) := by ring
            _ = 0 := by rw [h0, zero_mul]
        exact (mul_eq_zero.1 this).resolve_right hD.ne'
      simp only [s, r]
      linear_combination (y - a2) * e1 + (x - a1) * e2
    have e : ((x, y) : Plane) = (1 - s (x, y) / D - r (x, y) / D) • ((a1, a2) : Plane) +
        (s (x, y) / D) • ((p1, p2) : Plane) + (r (x, y) / D) • ((q1, q2) : Plane) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        linear_combination -key1 + s (x, y) * hu1 + r (x, y) * hv1
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination -key2 + s (x, y) * hu2 + r (x, y) * hv2
    rw [e]
    have h5 : s (x, y) / D + r (x, y) / D < 1 := by rw [← add_div, div_lt_one hD]; exact h4
    exact combination_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (by linarith) (div_pos h2 hD).le
      (div_pos h3 hD).le (by ring)
  refine ⟨(a1 + (u1 + v1) / 3, a2 + (u2 + v2) / 3), mem_interior.2 ⟨U, hsub, hU, ?_⟩⟩
  have es : s (a1 + (u1 + v1) / 3, a2 + (u2 + v2) / 3) = D / 3 := by
    simp only [s]; rw [hDdef]; linear_combination h0 / 3
  have er : r (a1 + (u1 + v1) / 3, a2 + (u2 + v2) / 3) = D / 3 := by
    simp only [r]; linear_combination h0 / 3 + h1 / 3
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq, es, er] <;> linarith

/-- The value of a linear function on a triangle is bounded by its values at the corners. -/
theorem le_of_mem_tri {t : Plane × Plane × Plane} {a b c : ℝ}
    (h : ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set Plane), c ≤ a * p.1 + b * p.2) :
    ∀ z ∈ tri t, c ≤ a * z.1 + b * z.2 := by
  have hc : Convex ℝ {z : Plane | c ≤ a * z.1 + b * z.2} := by
    intro x hx y hy k l hk hl hkl
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    have e : c = k * c + l * c := by rw [← add_mul, hkl, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx hk, mul_le_mul_of_nonneg_left hy hl]
  exact fun z hz => convexHull_min (fun p hp => h p hp) hc hz

/-- **Separating lines.** -/
theorem disjoint_interior_iff {t t' : Plane × Plane × Plane} (ht : RightIsosceles t) (ht' : RightIsosceles t') :
    Disjoint (interior (tri t)) (interior (tri t')) ↔ ∃ a b c : ℝ, 1 ≤ a ^ 2 + b ^ 2 ∧
      (∀ p ∈ ({t.1, t.2.1, t.2.2} : Set Plane), c ≤ a * p.1 + b * p.2) ∧
      ∀ p ∈ ({t'.1, t'.2.1, t'.2.2} : Set Plane), a * p.1 + b * p.2 ≤ c := by
  constructor
  · intro h
    obtain ⟨f, w, h1, h2⟩ := geometric_hahn_banach_open_open (convex_tri t').interior isOpen_interior
      (convex_tri t).interior isOpen_interior h.symm
    have hf (z : Plane) : f z = f (1, 0) * z.1 + f (0, 1) * z.2 := by
      have : z = z.1 • ((1, 0) : Plane) + z.2 • ((0, 1) : Plane) := by ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have closed {A : Plane × Plane × Plane} (hA : RightIsosceles A) {F : Set Plane} (hF : IsClosed F)
        (hAF : interior (tri A) ⊆ F) : ∀ p ∈ ({A.1, A.2.1, A.2.2} : Set Plane), p ∈ F := fun p hp => by
      have := (convex_tri A).closure_interior_eq_closure_of_nonempty_interior (tri_nonempty_interior hA)
      exact closure_minimal hAF hF (this ▸ subset_closure (subset_convexHull ℝ _ hp))
    have h1' := closed ht' (isClosed_le f.continuous continuous_const) fun z hz => (h1 z hz).le
    have h2' := closed ht (isClosed_le continuous_const f.continuous) fun z hz => (h2 z hz).le
    set a := f (1, 0) with ha
    set b := f (0, 1) with hb
    have hab : 0 < a ^ 2 + b ^ 2 := by
      by_contra hn
      have h3 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have h4 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      obtain ⟨z, hz⟩ := tri_nonempty_interior ht
      obtain ⟨z', hz'⟩ := tri_nonempty_interior ht'
      have := h1 z' hz'
      have := h2 z hz
      rw [hf, h3, h4] at *
      linarith
    set k := 1 / Real.sqrt (a ^ 2 + b ^ 2) with hk
    have hk0 : 0 < k := one_div_pos.2 (Real.sqrt_pos.2 hab)
    have hk1 : k ^ 2 * (a ^ 2 + b ^ 2) = 1 := by
      rw [hk, div_pow, Real.sq_sqrt hab.le]; field_simp
    refine ⟨k * a, k * b, k * w, ?_, fun p hp => ?_, fun p hp => ?_⟩
    · nlinarith
    · have := h2' p hp
      simp only [mem_ofPred_eq, hf p] at this
      nlinarith [mul_le_mul_of_nonneg_left this hk0.le]
    · have := h1' p hp
      simp only [mem_ofPred_eq, hf p] at this
      nlinarith [mul_le_mul_of_nonneg_left this hk0.le]
  · rintro ⟨a, b, c, hab, h1, h2⟩
    rw [Set.disjoint_left]
    intro z hz hz'
    have hin : interior (tri t) ∩ interior (tri t') ⊆ {z | a * z.1 + b * z.2 = c} := by
      rintro y ⟨hy, hy'⟩
      have h3 := le_of_mem_tri h1 y (interior_subset hy)
      have h4 := le_of_mem_tri (a := -a) (b := -b) (c := -c) (fun p hp => by linarith [h2 p hp]) y
        (interior_subset hy')
      exact le_antisymm (by linarith) h3
    -- moving in the normal direction leaves the line
    have ho : IsOpen (interior (tri t) ∩ interior (tri t')) := isOpen_interior.inter isOpen_interior
    have hc : Continuous fun s : ℝ => ((z.1 + s * a, z.2 + s * b) : Plane) := by fun_prop
    have hn : (fun s : ℝ => ((z.1 + s * a, z.2 + s * b) : Plane)) ⁻¹'
        (interior (tri t) ∩ interior (tri t')) ∈ nhds (0 : ℝ) :=
      (ho.preimage hc).mem_nhds (by simpa using ⟨hz, hz'⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
    have h5 := hin (hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith))
    have h6 := hin ⟨hz, hz'⟩
    simp only [mem_ofPred_eq] at h5 h6
    nlinarith

end Doors.Real
