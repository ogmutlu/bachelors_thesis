import Doors.Placement

/-!
# The AND gadget (thesis, Figure 4.5)

The gadget has three horizontal thresholds `A`, `B`, `C` of length four. A door on `A` or `B` that
opens up, and a door on `C` that opens down, faces into the gadget. For the reduction from
constraint logic, `C` may face inward only if neither `A` nor `B` does.

* `thesis_and_fails`: with the coordinates of the thesis this is false, because `A` hinged on the
  left and `C` hinged on the right do not touch.
* `and_forces`, `and_allows`: the repaired coordinates behave as required.
-/

namespace Doors.AndGadget

/-- A horizontal threshold of length four that starts at `(x, y)`. -/
def horizontal (x y : ℕ) : Threshold := ⟨(x, y), (x + 4, y)⟩

/-- Up, down: the opening side of a horizontal threshold, with the given hinge. -/
abbrev up (hinge : Bool) : Orientation := ⟨true, hinge⟩
/-- See `up`. -/
abbrev down (hinge : Bool) : Orientation := ⟨false, hinge⟩

/-- The names `up` and `down` agree with the compass directions of the thesis. -/
example (x y : ℕ) (h : Bool) : (horizontal x y).openingDir (up h) = .up ∧
    (horizontal x y).openingDir (down h) = .down := by
  simp [Threshold.openingDir, horizontal]

/-- Points of a circular door that opens up. -/
theorem mem_up {x y : ℕ} {h : Bool} {v : Plane} :
    v ∈ doorRegion .circular (horizontal x y) (up h) ↔
      (x ≤ v.1 ∧ v.1 ≤ x + 4) ∧ y ≤ v.2 ∧
        (v.1 - (x + if h then 4 else 0)) ^ 2 + (v.2 - y) ^ 2 ≤ 16 := by
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have h1 : s ≤ 1 := by nlinarith [sq_nonneg t]
    cases h <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane, horizontal]
      <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by nlinarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    cases h
    · refine ⟨((v.1 - x) / 4, (v.2 - y) / 4), ⟨by simp; linarith, by simp; linarith, ?_⟩, ?_⟩
      · simp at h4 ⊢; nlinarith
      · ext <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane,
          horizontal]
    · refine ⟨((x + 4 - v.1) / 4, (v.2 - y) / 4), ⟨by simp; linarith, by simp; linarith, ?_⟩, ?_⟩
      · simp at h4 ⊢; nlinarith
      · ext <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane,
          horizontal]

/-- Points of a circular door that opens down. -/
theorem mem_down {x y : ℕ} {h : Bool} {v : Plane} :
    v ∈ doorRegion .circular (horizontal x y) (down h) ↔
      (x ≤ v.1 ∧ v.1 ≤ x + 4) ∧ v.2 ≤ y ∧
        (v.1 - (x + if h then 4 else 0)) ^ 2 + (v.2 - y) ^ 2 ≤ 16 := by
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have h1 : s ≤ 1 := by nlinarith [sq_nonneg t]
    cases h <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane, horizontal]
      <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by nlinarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    cases h
    · refine ⟨((v.1 - x) / 4, (y - v.2) / 4), ⟨by simp; linarith, by simp; linarith, ?_⟩, ?_⟩
      · simp at h4 ⊢; nlinarith
      · ext <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane,
          horizontal]
    · refine ⟨((x + 4 - v.1) / 4, (y - v.2) / 4), ⟨by simp; linarith, by simp; linarith, ?_⟩, ?_⟩
      · simp at h4 ⊢; nlinarith
      · ext <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane,
          horizontal]

/-- A door on a horizontal threshold stays above or below its threshold. -/
theorem mem_x {x y : ℕ} {s h : Bool} {v : Plane}
    (hv : v ∈ doorRegion .circular (horizontal x y) ⟨s, h⟩) : x ≤ v.1 ∧ v.1 ≤ x + 4 := by
  cases s
  · exact (mem_down.1 hv).1
  · exact (mem_up.1 hv).1

/-- Legality of three doors, written out. -/
theorem legal_three {S : Shape} {a b c : Threshold} {p : Placement [a, b, c]} :
    Legal S [a, b, c] p ↔ ¬ Interferes S a (p 0) b (p 1) ∧ ¬ Interferes S a (p 0) c (p 2) ∧
      ¬ Interferes S b (p 1) c (p 2) := by
  constructor
  · intro h
    exact ⟨h 0 1 (by simp), h 0 2 (by simp [Fin.ext_iff]), h 1 2 (by simp [Fin.ext_iff])⟩
  · rintro ⟨h1, h2, h3⟩ i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | rwa [interferes_comm]

/-- The thresholds `A`, `B`, `C` as drawn in Figure 4.5. -/
abbrev thesis : List Threshold := [horizontal 0 0, horizontal 6 0, horizontal 3 5]

/-- **The AND gadget of the thesis does not work**: there is a legal placement in which both `A`
and `C` face into the gadget. -/
theorem thesis_and_fails : ∃ p : Placement thesis, Legal .circular thesis p ∧
    (p ⟨0, by decide⟩).side = true ∧ (p ⟨2, by decide⟩).side = false := by
  refine ⟨![up false, down false, down true], legal_three.2 ⟨?_, ?_, ?_⟩, rfl, rfl⟩ <;>
    rintro ⟨v, h1, h2⟩
  · have h1 := mem_up.1 h1; have h2 := mem_down.1 h2
    norm_num at h1 h2; linarith [h1.1.2, h2.1.1]
  · have h1 := mem_up.1 h1; have h2 := mem_down.1 h2
    norm_num at h1 h2
    nlinarith [h1.2.2, h2.2.2, sq_nonneg (2 * v.1 - 7), sq_nonneg (2 * v.2 - 5)]
  · have h1 := mem_down.1 h1; have h2 := mem_down.1 h2
    norm_num at h1 h2
    nlinarith [h1.2.1, h2.2.2, sq_nonneg (v.1 - 7), h2.2.1]

/-- The repaired thresholds `A`, `B`, `C`. -/
abbrev repaired : List Threshold := [horizontal 0 0, horizontal 5 2, horizontal 2 5]

/-- In the repaired gadget, `C` faces inward only if both `A` and `B` face outward. -/
theorem and_forces {p : Placement repaired} (h : Legal .circular repaired p)
    (hC : (p ⟨2, by decide⟩).side = false) :
    (p ⟨0, by decide⟩).side = false ∧ (p ⟨1, by decide⟩).side = false := by
  obtain ⟨-, hAC, hBC⟩ := legal_three.1 h
  obtain ⟨sC, c, eC⟩ : ∃ s h, p 2 = ⟨s, h⟩ := ⟨_, _, rfl⟩
  obtain rfl : sC = false := by have : (p 2).side = false := hC; rwa [eC] at this
  constructor
  · obtain ⟨s, a, eA⟩ : ∃ s h, p 0 = ⟨s, h⟩ := ⟨_, _, rfl⟩
    change (p 0).side = false
    rw [eA] at hAC ⊢; rw [eC] at hAC
    cases s with
    | false => rfl
    | true =>
      refine absurd ⟨if a && c then (4, 2) else if c then (3, 5 / 2) else if a then (3, 5 / 2)
        else (2, 5 / 2), mem_up.2 ?_, mem_down.2 ?_⟩ hAC <;> cases a <;> cases c <;> norm_num
  · obtain ⟨s, b, eB⟩ : ∃ s h, p 1 = ⟨s, h⟩ := ⟨_, _, rfl⟩
    change (p 1).side = false
    rw [eB] at hBC ⊢; rw [eC] at hBC
    cases s with
    | false => rfl
    | true =>
      refine absurd ⟨if b && c then (6, 3) else if b then (11 / 2, 7 / 2) else (5, 3),
        mem_up.2 ?_, mem_down.2 ?_⟩ hBC <;> cases b <;> cases c <;> norm_num

/-- Every combination of sides that the constraint allows occurs in a legal placement. -/
theorem and_allows (a b c : Bool) (h : c = false → a = false ∧ b = false) :
    ∃ p : Placement repaired, Legal .circular repaired p ∧ (p ⟨0, by decide⟩).side = a ∧
      (p ⟨1, by decide⟩).side = b ∧ (p ⟨2, by decide⟩).side = c := by
  -- `C` is hinged on the right when it opens up and on the left when it opens down.
  refine ⟨![⟨a, false⟩, ⟨b, true⟩, ⟨c, c⟩], legal_three.2 ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩ <;>
    rintro ⟨v, h1, h2⟩
  · have g1 := (mem_x h1).2
    have g2 := (mem_x h2).1
    norm_num at g1 g2
    linarith
  · cases c with
    | true =>
      have g2 := (mem_up.1 h2).2.1
      cases a with
      | true => have g1 := (mem_up.1 h1).2.2; norm_num at g1 g2; nlinarith [sq_nonneg v.1]
      | false => have g1 := (mem_down.1 h1).2.1; norm_num at g1 g2; linarith
    | false =>
      obtain ⟨rfl, rfl⟩ := h rfl
      have g1 := (mem_down.1 h1).2.1
      have g2 := (mem_down.1 h2).2.2
      norm_num at g1 g2
      nlinarith [sq_nonneg (v.1 - 2)]
  · cases c with
    | true =>
      have g2 := mem_up.1 h2
      cases b with
      | true =>
        have g1 := (mem_up.1 h1).2.2
        norm_num at g1 g2
        nlinarith [g2.1.2, g2.2.1]
      | false =>
        have g1 := (mem_down.1 h1).2.1
        norm_num at g1 g2
        linarith [g2.2.1]
    | false =>
      obtain ⟨rfl, rfl⟩ := h rfl
      have g1 := mem_down.1 h1
      have g2 := (mem_down.1 h2).2.2
      norm_num at g1 g2
      nlinarith [g1.1.1, g1.2.1]

end Doors.AndGadget
