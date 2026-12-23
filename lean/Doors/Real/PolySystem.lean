import Doors.Problems
import CslibFrontier.Computability.Complexity.Problems.RealArithmetic

/-!
# Systems of polynomial inequalities

To show that a problem is in `∃ℝ` it is enough to compute, in polynomial time, a list of polynomials
that are all non-negative for some real assignment. A polynomial is a list of monomials, and a monomial
is an integer coefficient with a list of variables.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.RealArithmetic Turing.MultiTapeTM

/-- A polynomial with integer coefficients. -/
abbrev Poly := List (ℤ × List ℕ)

/-- The value of a monomial. -/
def evalMono (x : ℕ → ℝ) (m : ℤ × List ℕ) : ℝ := m.1 * (m.2.map x).prod

/-- The value of a polynomial. -/
def Poly.eval (x : ℕ → ℝ) (p : Poly) : ℝ := (p.map (evalMono x)).sum

/-- Systems in which all polynomials can be non-negative at the same time. -/
def PolySystem : Set (List Poly) := {S | ∃ x : ℕ → ℝ, ∀ p ∈ S, 0 ≤ p.eval x}

/-- Encoding of polynomials. -/
abbrev encPoly : Poly ↪ List Bool := encList (encProd encIntBin (encList encUnary))

/-! ### The formula of a system -/

section Formula

variable {n : ℕ} (ρ : ℕ → Fin n)

/-- The term of a monomial. -/
def monoTerm (m : ℤ × List ℕ) : Term n := m.2.foldr (fun v t => .mul (.var (ρ v)) t) (.const m.1)

/-- The term of a polynomial. -/
def polyTerm (p : Poly) : Term n := p.foldr (fun m t => .add (monoTerm ρ m) t) (.const 0)

/-- The formula of a system. -/
def systemFormula (S : List Poly) : Formula n :=
  S.foldr (fun p φ => .and (.not (.ltZero (polyTerm ρ p))) φ) (.not .false)

theorem eval_monoTerm (x : Fin n → ℝ) (m : ℤ × List ℕ) :
    (monoTerm ρ m).eval x = evalMono (fun v => x (ρ v)) m := by
  obtain ⟨c, l⟩ := m
  induction l with
  | nil => simp [monoTerm, evalMono, Term.eval]
  | cons v l ih =>
    simp only [monoTerm, evalMono, List.foldr_cons, Term.eval, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem eval_polyTerm (x : Fin n → ℝ) (p : Poly) :
    (polyTerm ρ p).eval x = p.eval (fun v => x (ρ v)) := by
  induction p with
  | nil => simp [polyTerm, Poly.eval, Term.eval]
  | cons m p ih =>
    simp only [polyTerm, Poly.eval, List.foldr_cons, Term.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, eval_monoTerm]

theorem mem_systemFormula (x : Fin n → ℝ) (S : List Poly) :
    x ∈ (systemFormula ρ S).solutionSet ↔ ∀ p ∈ S, 0 ≤ p.eval (fun v => x (ρ v)) := by
  induction S with
  | nil => simp [systemFormula, Formula.solutionSet]
  | cons p S ih =>
    simp only [systemFormula, List.foldr_cons] at ih ⊢
    simp only [Formula.solutionSet, Set.mem_inter_iff, ih, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt,
      eval_polyTerm, List.forall_mem_cons]

end Formula

/-! ### The words -/

/-- Tokens of a monomial. -/
def monoTokens (m : ℤ × List ℕ) : List TermToken :=
  (m.2.flatMap fun v => [TermToken.mul, TermToken.var v]) ++ [TermToken.const m.1]

/-- Tokens of a polynomial. -/
def polyTokens (p : Poly) : List TermToken :=
  (p.flatMap fun m => TermToken.add :: monoTokens m) ++ [TermToken.const 0]

/-- Tokens of a system. -/
def systemTokens (S : List Poly) : List FormulaToken :=
  (S.flatMap fun p => [FormulaToken.and, FormulaToken.not,
    FormulaToken.ltZero (encList encTermToken (polyTokens p))]) ++ [FormulaToken.not, FormulaToken.false]

/-- A bound for the variables of a system. -/
def varBound (S : List Poly) : ℕ := (S.flatMap fun p => p.flatMap Prod.snd).sum

theorem le_varBound {S : List Poly} {p : Poly} (hp : p ∈ S) {m : ℤ × List ℕ} (hm : m ∈ p) {v : ℕ}
    (hv : v ∈ m.2) : v ≤ varBound S :=
  List.le_sum_of_mem (List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨m, hm, hv⟩⟩)

/-- Read a variable in a finite dimension. -/
def boundVar (N : ℕ) (v : ℕ) : Fin (N + 1) := ⟨min v N, by omega⟩

theorem encTerm_polyTerm {N : ℕ} {p : Poly} (hp : ∀ m ∈ p, ∀ v ∈ m.2, v ≤ N) :
    encTerm (N + 1) (polyTerm (boundVar N) p) = encList encTermToken (polyTokens p) := by
  have h1 (m : ℤ × List ℕ) (hm : ∀ v ∈ m.2, v ≤ N) :
      (encTerm_tokens (N + 1) (monoTerm (boundVar N) m)).map TermToken.ofFin = monoTokens m := by
    obtain ⟨c, l⟩ := m
    induction l with
    | nil => rfl
    | cons v l ih =>
      have ih := ih fun v hv => hm v (List.mem_cons_of_mem _ hv)
      have hv : min v N = v := min_eq_left (hm v List.mem_cons_self)
      simp only [monoTerm, monoTokens, List.foldr_cons, List.flatMap_cons] at ih ⊢
      simp only [encTerm_tokens, List.map_cons, List.map_append, ih]
      simp [TermToken.ofFin, boundVar, hv]
  have h2 : (encTerm_tokens (N + 1) (polyTerm (boundVar N) p)).map TermToken.ofFin = polyTokens p := by
    induction p with
    | nil => rfl
    | cons m p ih =>
      have ih := ih fun m hm => hp m (List.mem_cons_of_mem _ hm)
      have hm := h1 m (hp m List.mem_cons_self)
      simp only [polyTerm, polyTokens, List.foldr_cons, List.flatMap_cons] at ih ⊢
      simp only [encTerm_tokens, List.map_cons, List.map_append, ih, hm]
      simp [TermToken.ofFin]
  rw [← h2]
  exact ((termTokensDecoder.decode_eq_some_iff _ _).1 (termTokensDecoder_decode_encTerm _)).symm

theorem encFormula_systemFormula {N : ℕ} {S : List Poly} (hS : ∀ p ∈ S, ∀ m ∈ p, ∀ v ∈ m.2, v ≤ N) :
    encFormula (N + 1) (systemFormula (boundVar N) S) = encList encFormulaToken (systemTokens S) := by
  have h : (encFormula_tokens (N + 1) (systemFormula (boundVar N) S)).map FormulaToken.encodeTerms =
      systemTokens S := by
    induction S with
    | nil => rfl
    | cons p S ih =>
      have ih := ih fun p hp => hS p (List.mem_cons_of_mem _ hp)
      have hp := encTerm_polyTerm (hS p List.mem_cons_self)
      simp only [systemFormula, systemTokens, List.foldr_cons, List.flatMap_cons] at ih ⊢
      simp only [encFormula_tokens, List.map_cons, List.map_append, ih]
      simp [FormulaToken.encodeTerms, hp]
  rw [← h]
  exact ((formulaTokensDecoder.decode_eq_some_iff _ _).1 (formulaTokensDecoder_decode_encFormula _)).symm

theorem systemTokens_mem_ETR (S : List Poly) :
    encList encFormulaToken (systemTokens S) ∈ ETR ↔ S ∈ PolySystem := by
  have hb : ∀ p ∈ S, ∀ m ∈ p, ∀ v ∈ m.2, v ≤ varBound S := fun p hp m hm v hv => le_varBound hp hm hv
  rw [← encFormula_systemFormula hb, encFormula_mem_ETR]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (mem_systemFormula _ x S).1 hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x i, (mem_systemFormula _ _ S).2 fun p hp => ?_⟩
    have e : p.eval (fun v => x (boundVar (varBound S) v)) = p.eval x := by
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      refine congrArg (fun l : List ℝ => (m.1 : ℝ) * l.prod) (List.map_congr_left fun v hv => ?_)
      exact congrArg x (min_eq_left (hb p hp m hm v hv))
    rw [e]; exact hx p hp

theorem computable_monoTokens : ComputableInPolyTime monoTokens (encProd encIntBin (encList encUnary))
    (encList encTermToken) := by
  have a : ComputableInPolyTime (fun v : ℕ => [TermToken.mul, TermToken.var v]) encUnary
      (encList encTermToken) := by fun_prop
  have b : ComputableInPolyTime (fun z : ℤ => [TermToken.const z]) encIntBin (encList encTermToken) := by
    fun_prop
  have c : ComputableInPolyTime (fun m : ℤ × List ℕ => m.2.flatMap fun v => [TermToken.mul, TermToken.var v])
      (encProd encIntBin (encList encUnary)) (encList encTermToken) :=
    ComputableInPolyTime.flatMapWithInput (.snd _ _) (a.comp (.snd _ _))
  exact (ComputableInPolyTime.listAppend encTermToken).comp (c.prod (b.comp (.fst _ _)))

theorem computable_polyTokens : ComputableInPolyTime polyTokens encPoly (encList encTermToken) := by
  have a : ComputableInPolyTime (fun l : List TermToken => TermToken.add :: l) (encList encTermToken)
      (encList encTermToken) := by fun_prop
  have c : ComputableInPolyTime (fun p : Poly => p.flatMap fun m => TermToken.add :: monoTokens m) encPoly
      (encList encTermToken) :=
    ComputableInPolyTime.flatMapWithInput .id' ((a.comp computable_monoTokens).comp (.snd _ _))
  exact (ComputableInPolyTime.listAppend encTermToken).comp (c.prod (.const [TermToken.const 0]))

theorem computable_systemTokens : ComputableInPolyTime systemTokens (encList encPoly)
    (encList encFormulaToken) := by
  have a : ComputableInPolyTime (fun w : List Bool => [FormulaToken.and, FormulaToken.not,
      FormulaToken.ltZero w]) encBits (encList encFormulaToken) := by fun_prop
  have h3 : ComputableInPolyTime (fun p : Poly => encList encTermToken (polyTokens p)) encPoly encBits :=
    ComputableInPolyTime.encoding_comp computable_polyTokens
  have c : ComputableInPolyTime (fun S : List Poly => S.flatMap fun p => [FormulaToken.and, FormulaToken.not,
      FormulaToken.ltZero (encList encTermToken (polyTokens p))]) (encList encPoly) (encList encFormulaToken) :=
    ComputableInPolyTime.flatMapWithInput .id' ((a.comp h3).comp (.snd _ _))
  exact (ComputableInPolyTime.listAppend encFormulaToken).comp
    (c.prod (.const [FormulaToken.not, FormulaToken.false]))

/-- **A problem is in `∃ℝ` if it reduces to systems of polynomial inequalities.** -/
theorem mem_existsR_of_polySystem {α : Type} {enc : α ↪ List Bool} {A : Set α} (f : α → List Poly)
    (hf : ComputableInPolyTime f enc (encList encPoly)) (h : ∀ a, a ∈ A ↔ f a ∈ PolySystem) :
    A ∈ ExistsR enc :=
  ⟨fun a => encList encFormulaToken (systemTokens (f a)),
    ComputableInPolyTime.encoding_comp (computable_systemTokens.comp hf),
    fun a => (h a).trans (systemTokens_mem_ETR _).symm⟩

end Doors
