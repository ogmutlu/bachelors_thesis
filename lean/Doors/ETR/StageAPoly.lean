import Doors.ETR.StageAMain
import Doors.Coloring.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit

/-!
# The arithmetic half runs in polynomial time

The atoms are written in binary; the length of the input word, which sets the sizes, is read in unary.
-/

namespace Doors.ETR

open Cslib.Complexity Cslib.Logic.RealArithmetic Turing.MultiTapeTM StageA

/-- Encoding of atoms. -/
abbrev encAtom : Atom ↪ List Bool := encProd encNat (encProd encNat (encProd encNat encNat))
abbrev enc4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool := encProd encNat (encProd encNat (encProd encNat encNat))

abbrev enc3 : ℕ × ℕ × ℕ ↪ List Bool := encProd encNat (encProd encNat encNat)

theorem computable_sq : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => Doors.ETR.sq x.1 x.2.1 x.2.2) enc3
    (encList encAtom) := by
  unfold Doors.ETR.sq eqAdd inv Atom.addLe Atom.addGe Atom.mulLe Atom.mulGe
  polytime

theorem computable_mul : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => mul x.1 x.2.1 x.2.2.1 x.2.2.2) enc4
    (encList encAtom) := by
  have hs := computable_sq
  unfold mul eqAdd Atom.addLe Atom.addGe
  polytime

theorem computable_smul : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => smul x.1 x.2.1 x.2.2.1 x.2.2.2) enc4
    (encList encAtom) := by
  have hs := computable_mul
  unfold smul eqAdd Atom.addLe Atom.addGe
  polytime

theorem computable_K : ComputableInPolyTime (fun L : ℕ => K L) encUnary encUnary := by
  have : (fun L : ℕ => K L) = fun L => 12 * ((L + 2) * (L + 2)) := by funext L; unfold K; ring
  rw [this]; polytime

theorem computable_eps : ComputableInPolyTime (fun i : ℕ => eps i) encNat encNat := by
  unfold eps; polytime

theorem computable_chain : ComputableInPolyTime (fun L : ℕ => chain L) encUnary (encList encAtom) := by
  have r : ComputableInPolyTime (fun L : ℕ => List.range (K L)) encUnary (encList encNat) :=
    ComputableInPolyTime.range_binary.comp computable_K
  have e : ComputableInPolyTime (fun p : ℕ × ℕ => smul (eps p.2) (eps p.2) (eps (p.2 + 1)) (eps (p.2 + 1) + 1))
      (encProd encUnary encNat) (encList encAtom) := by
    have s : ComputableInPolyTime (fun i : ℕ => eps (i + 1)) encNat encNat := by unfold eps; polytime
    have a : ComputableInPolyTime (fun i : ℕ => (eps i, eps i, eps (i + 1), eps (i + 1) + 1)) encNat enc4 :=
      computable_eps.prod (computable_eps.prod (s.prod ((by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat).comp s)))
    exact (computable_smul.comp a).comp (.snd _ _)
  exact ComputableInPolyTime.flatMapWithInput r e

abbrev enc2 : ℕ × ℕ ↪ List Bool := encProd encNat encNat

theorem computable_sadd : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => sadd x.1 x.2.1 x.2.2.1 x.2.2.2) enc4
    (encList encAtom) := by
  unfold sadd eqAdd Atom.addLe Atom.addGe; polytime

theorem computable_copy : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => copy x.1 x.2.1 x.2.2) enc3 (encList encAtom) := by
  unfold copy inv Atom.mulLe Atom.mulGe; polytime

theorem computable_neg : ComputableInPolyTime (fun x : ℕ × ℕ => neg x.1 x.2) enc2 (encList encAtom) := by
  unfold neg eqAdd Atom.addLe Atom.addGe; polytime

theorem computable_Kb : ComputableInPolyTime (fun L : ℕ => K L) encUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp computable_K

theorem computable_E : ComputableInPolyTime (fun L : ℕ => E L) encUnary encNat := computable_eps.comp computable_Kb

theorem computable_baseS : ComputableInPolyTime (fun L : ℕ => baseS L) encUnary encNat := by
  have h1 : ComputableInPolyTime (fun L : ℕ => L) encUnary encNat := ComputableInPolyTime.unary_to_binary
  have h2 := computable_Kb
  unfold baseS baseX; polytime

abbrev encLN : ℕ × ℕ ↪ List Bool := encProd encUnary encNat

theorem computable_sIdx (k : ℕ) : ComputableInPolyTime (fun x : ℕ × ℕ => sIdx x.1 x.2 k) encLN encNat := by
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ => x.1) encLN encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.fst _ _)
  have h2 : ComputableInPolyTime (fun x : ℕ × ℕ => baseS x.1) encLN encNat := computable_baseS.comp (.fst _ _)
  unfold sIdx; polytime

theorem computable_tb : ComputableInPolyTime (fun x : ℕ × ℕ => tb x.1 x.2) encLN encNat := by
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ => x.1) encLN encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.fst _ _)
  have h2 : ComputableInPolyTime (fun x : ℕ × ℕ => baseS x.1) encLN encNat := computable_baseS.comp (.fst _ _)
  unfold tb baseT BT; polytime

theorem hbit_eq (L n i : ℕ) : hbit L n i = n.testBit (L - i) := by
  rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (L - i)) with h | h <;> simp [h, Nat.one_and_eq_mod_two]

section
variable {γ : Type} {e : γ ↪ List Bool}

theorem comp4 {g : ℕ → ℕ → ℕ → ℕ → List Atom}
    (hg : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => g x.1 x.2.1 x.2.2.1 x.2.2.2) enc4 (encList encAtom))
    {a b c d : γ → ℕ} (ha : ComputableInPolyTime a e encNat) (hb : ComputableInPolyTime b e encNat)
    (hc : ComputableInPolyTime c e encNat) (hd : ComputableInPolyTime d e encNat) :
    ComputableInPolyTime (fun x => g (a x) (b x) (c x) (d x)) e (encList encAtom) :=
  hg.comp (ha.prod (hb.prod (hc.prod hd)))

theorem comp3 {g : ℕ → ℕ → ℕ → List Atom}
    (hg : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => g x.1 x.2.1 x.2.2) enc3 (encList encAtom))
    {a b c : γ → ℕ} (ha : ComputableInPolyTime a e encNat) (hb : ComputableInPolyTime b e encNat)
    (hc : ComputableInPolyTime c e encNat) :
    ComputableInPolyTime (fun x => g (a x) (b x) (c x)) e (encList encAtom) :=
  hg.comp (ha.prod (hb.prod hc))

theorem comp2 {g : ℕ → ℕ → List Atom}
    (hg : ComputableInPolyTime (fun x : ℕ × ℕ => g x.1 x.2) enc2 (encList encAtom))
    {a b : γ → ℕ} (ha : ComputableInPolyTime a e encNat) (hb : ComputableInPolyTime b e encNat) :
    ComputableInPolyTime (fun x => g (a x) (b x)) e (encList encAtom) :=
  hg.comp (ha.prod hb)

theorem app {l r : γ → List Atom} (hl : ComputableInPolyTime l e (encList encAtom))
    (hr : ComputableInPolyTime r e (encList encAtom)) :
    ComputableInPolyTime (fun x => l x ++ r x) e (encList encAtom) :=
  ComputableInPolyTime.listAppend' hl hr

end

theorem computable_hv : ComputableInPolyTime (fun x : ℕ × ℕ => hv x.1 x.2) enc2 encNat := by
  have c : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 = 0)) enc2 encBool := by polytime
  have t := ComputableInPolyTime.ite' c (.const 5)
    (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + 4 * (x.2 - 1) + 2) enc2 encNat)
  refine (congrArg (fun f => ComputableInPolyTime f enc2 encNat) (funext fun x => ?_)).mpr t
  simp only [hv, decide_eq_true_eq]

abbrev encH : ℕ × ℤ × ℕ × ℕ ↪ List Bool := encProd encUnary (encProd encIntBin (encProd encNat encNat))

theorem computable_horner : ComputableInPolyTime (fun x : ℕ × ℤ × ℕ × ℕ => horner x.1 x.2.1 x.2.2.1 x.2.2.2) encH
    (encList encAtom) := by
  have hE : ComputableInPolyTime (fun x : (ℕ × ℤ × ℕ × ℕ) × ℕ => E x.1.1) (encProd encH encNat) encNat :=
    computable_E.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hL : ComputableInPolyTime (fun x : (ℕ × ℤ × ℕ × ℕ) × ℕ => x.1.1) (encProd encH encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hA : ComputableInPolyTime (fun x : (ℕ × ℤ × ℕ × ℕ) × ℕ => x.1.2.1.natAbs) (encProd encH encNat) encNat :=
    ComputableInPolyTime.intBin_natAbs.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
  have hB : ComputableInPolyTime (fun x : (ℕ × ℤ × ℕ × ℕ) × ℕ => hbit x.1.1 x.1.2.1.natAbs x.2) (encProd encH encNat) encBool := by
    simp only [hbit_eq]
    exact ComputableInPolyTime.binary_testBit_binary hA (by polytime)
  have r : ComputableInPolyTime (fun x : ℕ × ℤ × ℕ × ℕ => List.range (x.1 + 1)) encH (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have hv' : ComputableInPolyTime (fun x : (ℕ × ℤ × ℕ × ℕ) × ℕ => hv x.1.2.2.1 x.2) (encProd encH encNat) encNat :=
    computable_hv.comp (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))).prod (.snd _ _))
  have body : ComputableInPolyTime (fun x : (ℕ × ℤ × ℕ × ℕ) × ℕ => sadd (hv x.1.2.2.1 x.2) (hv x.1.2.2.1 x.2)
      (x.1.2.2.1 + 4 * x.2) (x.1.2.2.1 + 4 * x.2 + 1) ++ sadd (x.1.2.2.1 + 4 * x.2)
      (if hbit x.1.1 x.1.2.1.natAbs x.2 then E x.1.1 else 5) (x.1.2.2.1 + 4 * x.2 + 2) (x.1.2.2.1 + 4 * x.2 + 3))
      (encProd encH encNat) (encList encAtom) :=
    app (comp4 computable_sadd hv' hv' (by polytime) (by polytime))
      (comp4 computable_sadd (by polytime) (ComputableInPolyTime.ite' hB hE (.const 5)) (by polytime) (by polytime))
  have f := ComputableInPolyTime.flatMapWithInput (f := fun (x : ℕ × ℤ × ℕ × ℕ) (i : ℕ) => sadd (hv x.2.2.1 i)
    (hv x.2.2.1 i) (x.2.2.1 + 4 * i) (x.2.2.1 + 4 * i + 1) ++ sadd (x.2.2.1 + 4 * i)
      (if hbit x.1 x.2.1.natAbs i then E x.1 else 5) (x.2.2.1 + 4 * i + 2) (x.2.2.1 + 4 * i + 3)) r body
  have hz : ComputableInPolyTime (fun x : ℕ × ℤ × ℕ × ℕ => decide (0 ≤ x.2.1)) encH encBool := by
    have := (ComputableInPolyTime.bool_not.comp ComputableInPolyTime.intBin_isNeg).comp
      ((ComputableInPolyTime.fst encIntBin (encProd encNat encNat)).comp (.snd encUnary _))
    refine (congrArg (fun f => ComputableInPolyTime f encH encBool) (funext fun x => ?_)).mpr this
    simp only [Function.comp_apply, ← decide_not, not_lt]
  have hL2 : ComputableInPolyTime (fun x : ℕ × ℤ × ℕ × ℕ => x.1) encH encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.fst _ _)
  have hv2 : ComputableInPolyTime (fun x : ℕ × ℤ × ℕ × ℕ => hv x.2.2.1 (x.1 + 1)) encH encNat :=
    computable_hv.comp ((by polytime : ComputableInPolyTime (fun x : ℕ × ℤ × ℕ × ℕ => x.2.2.1) encH encNat).prod (by polytime))
  have c : ComputableInPolyTime (fun x : ℕ × ℤ × ℕ × ℕ => if decide (0 ≤ x.2.1) then
      copy (hv x.2.2.1 (x.1 + 1)) x.2.2.2 (x.2.2.1 + 4 * (x.1 + 1)) else neg (hv x.2.2.1 (x.1 + 1)) x.2.2.2) encH
      (encList encAtom) :=
    ComputableInPolyTime.ite' hz (comp3 computable_copy hv2 (by polytime) (by polytime))
      (comp2 computable_neg hv2 (by polytime))
  have := app f c
  refine (congrArg (fun f => ComputableInPolyTime f encH (encList encAtom)) (funext fun x => ?_)).mpr this
  simp only [horner, decide_eq_true_eq]


abbrev encLNN : ℕ × ℕ × ℕ ↪ List Bool := encProd encUnary enc2

theorem computable_sIdx3 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => sIdx x.1 x.2.1 x.2.2) encLNN encNat := by
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => x.1) encLNN encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.fst _ _)
  have h2 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => baseS x.1) encLNN encNat := computable_baseS.comp (.fst _ _)
  unfold sIdx; polytime

theorem computable_pushCopies : ComputableInPolyTime (fun x : ℕ × ℕ => pushCopies x.1 x.2) encLN (encList encAtom) := by
  have r : ComputableInPolyTime (fun x : ℕ × ℕ => List.range x.1) encLN (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (.fst _ _)
  have s1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sIdx p.1.1 (p.1.2 + 1) p.2) (encProd encLN encNat) encNat :=
    computable_sIdx3.comp (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2 + 1, p.2)) (encProd encLN encNat) encLNN)
  have s2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sIdx p.1.1 p.1.2 (p.2 + 1)) (encProd encLN encNat) encNat :=
    computable_sIdx3.comp (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2, p.2 + 1)) (encProd encLN encNat) encLNN)
  have t : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => tb p.1.1 p.1.2 + p.2) (encProd encLN encNat) encNat := by
    have := computable_tb.comp (ComputableInPolyTime.fst encLN encNat)
    polytime
  exact ComputableInPolyTime.flatMapWithInput (f := fun (x : ℕ × ℕ) (k : ℕ) => copy (sIdx x.1 (x.2 + 1) k)
    (sIdx x.1 x.2 (k + 1)) (tb x.1 x.2 + k)) r (comp3 computable_copy s1 s2 t)

theorem computable_opCopies : ComputableInPolyTime (fun x : ℕ × ℕ => opCopies x.1 x.2) encLN (encList encAtom) := by
  have r : ComputableInPolyTime (fun x : ℕ × ℕ => List.range (x.1 - 1)) encLN (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have s1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sIdx p.1.1 (p.1.2 + 1) (p.2 + 2)) (encProd encLN encNat) encNat :=
    computable_sIdx3.comp (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2 + 1, p.2 + 2)) (encProd encLN encNat) encLNN)
  have s2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sIdx p.1.1 p.1.2 (p.2 + 1)) (encProd encLN encNat) encNat :=
    computable_sIdx3.comp (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2, p.2 + 1)) (encProd encLN encNat) encLNN)
  have t : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => tb p.1.1 p.1.2 + p.2 + 1) (encProd encLN encNat) encNat := by
    have := computable_tb.comp (ComputableInPolyTime.fst encLN encNat)
    polytime
  exact ComputableInPolyTime.flatMapWithInput (f := fun (x : ℕ × ℕ) (k : ℕ) => copy (sIdx x.1 (x.2 + 1) (k + 2))
    (sIdx x.1 x.2 (k + 1)) (tb x.1 x.2 + k + 1)) r (comp3 computable_copy s1 s2 t)

/-! ### The tokens -/

/-- The atoms of a constant token. -/
def bConst (x : ℕ × ℕ) (z : ℤ) : List Atom := pushCopies x.1 x.2 ++ horner x.1 z (tb x.1 x.2 + (x.1 + 1)) (sIdx x.1 x.2 0)
/-- The atoms of a variable token. -/
def bVar (x : ℕ × ℕ) (i : ℕ) : List Atom :=
  pushCopies x.1 x.2 ++ copy (xIdx x.1 i) (sIdx x.1 x.2 0) (tb x.1 x.2 + (x.1 + 1))
/-- The atoms of an addition token. -/
def bAdd (x : ℕ × ℕ) : List Atom :=
  opCopies x.1 x.2 ++ sadd (sIdx x.1 (x.2 + 1) 0) (sIdx x.1 (x.2 + 1) 1) (sIdx x.1 x.2 0) (tb x.1 x.2 + (x.1 + 1))
/-- The atoms of a multiplication token. -/
def bMul (x : ℕ × ℕ) : List Atom :=
  opCopies x.1 x.2 ++ smul (sIdx x.1 (x.2 + 1) 0) (sIdx x.1 (x.2 + 1) 1) (tb x.1 x.2 + (x.1 + 1)) (tb x.1 x.2 + (x.1 + 1) + 1) ++
    smul (E x.1) (sIdx x.1 x.2 0) (tb x.1 x.2 + (x.1 + 1)) (tb x.1 x.2 + (x.1 + 1) + 62)

theorem tokenAtoms_eq (x : ℕ × ℕ) (t : TermToken) : tokenAtoms x.1 x.2 t =
    t.elim (bConst x) (fun r => r.elim (bVar x) (fun r' => r'.elim (fun _ => bAdd x) (fun _ => bMul x))) := by
  rcases t with z | i | u | u <;> rfl

section
variable {γ : Type} {e : γ ↪ List Bool}

/-- Read `L` in binary and `L`, `j`, `tb`, `sIdx` from a computed pair. -/
theorem idx_parts {x : γ → ℕ × ℕ} (hx : ComputableInPolyTime x e encLN) :
    ComputableInPolyTime (fun a => (x a).1) e encNat ∧ ComputableInPolyTime (fun a => (x a).2) e encNat ∧
    ComputableInPolyTime (fun a => tb (x a).1 (x a).2) e encNat ∧
    (∀ d k, ComputableInPolyTime (fun a => sIdx (x a).1 ((x a).2 + d) k) e encNat) ∧
    ComputableInPolyTime (fun a => E (x a).1) e encNat ∧
    ComputableInPolyTime (fun a => sIdx (x a).1 (x a).2 0) e encNat := by
  refine ⟨ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.fst _ _).comp hx),
    (ComputableInPolyTime.snd _ _).comp hx, computable_tb.comp hx, fun d k => ?_,
    computable_E.comp ((ComputableInPolyTime.fst _ _).comp hx), ?_⟩
  · exact computable_sIdx3.comp (((ComputableInPolyTime.fst _ _).comp hx).prod
      ((by polytime : ComputableInPolyTime (fun n : ℕ => n + d) encNat encNat).comp ((ComputableInPolyTime.snd _ _).comp hx) |>.prod
        (.const k)))
  · exact computable_sIdx3.comp (((ComputableInPolyTime.fst _ _).comp hx).prod
      (((ComputableInPolyTime.snd _ _).comp hx).prod (.const 0)))

end

theorem computable_bConst : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℤ => bConst p.1 p.2) (encProd encLN encIntBin)
    (encList encAtom) := by
  obtain ⟨hL, -, ht, hs, -, h0⟩ := idx_parts (ComputableInPolyTime.fst encLN encIntBin)
  have a : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℤ => tb p.1.1 p.1.2 + (p.1.1 + 1)) (encProd encLN encIntBin) encNat := by
    polytime
  exact app (computable_pushCopies.comp (.fst _ _)) (computable_horner.comp
    (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod ((ComputableInPolyTime.snd _ _).prod (a.prod h0))))

theorem computable_bVar : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => bVar p.1 p.2) (encProd encLN encUnary)
    (encList encAtom) := by
  obtain ⟨hL, -, ht, hs, -, h0⟩ := idx_parts (ComputableInPolyTime.fst encLN encUnary)
  have hK := computable_Kb.comp ((ComputableInPolyTime.fst encUnary encNat).comp (ComputableInPolyTime.fst encLN encUnary))
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) (encProd encLN encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.snd _ _)
  have x : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => xIdx p.1.1 p.2) (encProd encLN encUnary) encNat := by
    unfold xIdx baseX; polytime
  have a : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => tb p.1.1 p.1.2 + (p.1.1 + 1)) (encProd encLN encUnary) encNat := by
    polytime
  exact app (computable_pushCopies.comp (.fst _ _)) (comp3 computable_copy x h0 a)

theorem computable_bAdd : ComputableInPolyTime bAdd encLN (encList encAtom) := by
  obtain ⟨hL, -, ht, hs, -, h0⟩ := idx_parts (ComputableInPolyTime.id' (encIn := encLN))
  have a : ComputableInPolyTime (fun p : ℕ × ℕ => tb p.1 p.2 + (p.1 + 1)) encLN encNat := by polytime
  exact app computable_opCopies (comp4 computable_sadd (hs 1 0) (hs 1 1) h0 a)

theorem computable_bMul : ComputableInPolyTime bMul encLN (encList encAtom) := by
  obtain ⟨hL, -, ht, hs, hE, h0⟩ := idx_parts (ComputableInPolyTime.id' (encIn := encLN))
  have a : ComputableInPolyTime (fun p : ℕ × ℕ => tb p.1 p.2 + (p.1 + 1)) encLN encNat := by polytime
  have a1 : ComputableInPolyTime (fun p : ℕ × ℕ => tb p.1 p.2 + (p.1 + 1) + 1) encLN encNat := by polytime
  have a62 : ComputableInPolyTime (fun p : ℕ × ℕ => tb p.1 p.2 + (p.1 + 1) + 62) encLN encNat := by polytime
  exact app (app computable_opCopies (comp4 computable_smul (hs 1 0) (hs 1 1) a a1))
    (comp4 computable_smul hE h0 a a62)

abbrev encLT : (ℕ × ℕ) × TermToken ↪ List Bool := encProd encLN encTermToken

theorem computable_tokenAtoms : ComputableInPolyTime (fun p : (ℕ × ℕ) × TermToken => tokenAtoms p.1.1 p.1.2 p.2) encLT
    (encList encAtom) := by
  have h3 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Unit ⊕ Unit) => p.2.elim (fun _ => bAdd p.1) (fun _ => bMul p.1))
      (encProd encLN (encSum encUnit encUnit)) (encList encAtom) :=
    ComputableInPolyTime.sumElimSnd (left := fun x _ => bAdd x) (right := fun x _ => bMul x)
      (computable_bAdd.comp (.fst _ _)) (computable_bMul.comp (.fst _ _))
  have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ ⊕ Unit ⊕ Unit) =>
      p.2.elim (bVar p.1) (fun r' => r'.elim (fun _ => bAdd p.1) (fun _ => bMul p.1)))
      (encProd encLN (encSum encUnary (encSum encUnit encUnit))) (encList encAtom) :=
    ComputableInPolyTime.sumElimSnd (left := bVar)
      (right := fun x (r' : Unit ⊕ Unit) => r'.elim (fun _ => bAdd x) (fun _ => bMul x)) computable_bVar h3
  have h1 := ComputableInPolyTime.sumElimSnd (left := bConst)
      (right := fun x (r : ℕ ⊕ Unit ⊕ Unit) => r.elim (bVar x) (fun r' => r'.elim (fun _ => bAdd x) (fun _ => bMul x)))
      computable_bConst h2
  refine (congrArg (fun f => ComputableInPolyTime f encLT (encList encAtom)) (funext fun p => ?_)).mpr h1
  exact tokenAtoms_eq p.1 p.2

abbrev encLτ : ℕ × List TermToken ↪ List Bool := encProd encUnary (encList encTermToken)

theorem computable_atoms : ComputableInPolyTime (fun p : ℕ × List TermToken => atoms p.1 p.2) encLτ (encList encAtom) := by
  have r : ComputableInPolyTime (fun p : ℕ × List TermToken => List.range p.2.length) encLτ (encList encNat) :=
    ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.length_list encTermToken).comp (.snd _ _))
  have g : ComputableInPolyTime (fun p : (ℕ × List TermToken) × ℕ => p.1.2.getD p.2 (.inl 0))
      (encProd encLτ encNat) encTermToken := by polytime
  have body : ComputableInPolyTime (fun p : (ℕ × List TermToken) × ℕ => tokenAtoms p.1.1 p.2 (p.1.2.getD p.2 (.inl 0)))
      (encProd encLτ encNat) (encList encAtom) :=
    computable_tokenAtoms.comp ((((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)).prod g)
  have f := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ℕ × List TermToken) (j : ℕ) => tokenAtoms p.1 j (p.2.getD j (.inl 0))) r body
  have hL : ComputableInPolyTime (fun p : ℕ × List TermToken => p.1) encLτ encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.fst _ _)
  have hS := computable_baseS.comp (ComputableInPolyTime.fst encUnary (encList encTermToken))
  have s0 : ComputableInPolyTime (fun p : ℕ × List TermToken => sIdx p.1 0 0) encLτ encNat := by unfold sIdx; polytime
  have fn : ComputableInPolyTime (fun p : ℕ × List TermToken => fin p.1) encLτ encNat := by
    unfold fin baseT BT; polytime
  exact app (app (app (.const constAtoms) (computable_chain.comp (.fst _ _))) f) (comp3 computable_copy (.const 5) s0 fn)

theorem computable_stageA : ComputableInPolyTime stageA encBits (encList encAtom) := by
  have v : ComputableInPolyTime valid encBits encBool :=
    ComputableInPolyTime.optionIsSome (Term.evalTermWord_polyTime (.const 1) (fun _ => one_pos) (.const []) .id')
  have t : ComputableInPolyTime tokens encBits (encList encTermToken) :=
    ComputableInPolyTime.optionGetDWithInput termTokensDecoder.computable (.const [])
  have a := computable_atoms.comp (ComputableInPolyTime.length_bits.prod t)
  exact ComputableInPolyTime.ite' v a (.const _)

end Doors.ETR
