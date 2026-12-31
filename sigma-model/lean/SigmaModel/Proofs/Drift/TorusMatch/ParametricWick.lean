module

public import SigmaModel.Proofs.Step.Expectation.Gaussian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Differentiating finite Gaussian polynomials with moving external legs,
L2231–L2236

The coefficients of a coordinate polynomial may be smooth functions of
the chart scale. Integration then commutes with the finitely many
derivatives of those coefficients.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical MeasureTheory MvPolynomial

noncomputable def smoothCoefficient (r : ℕ) : Subring (ℝ → ℝ) where
  carrier := {f | ContDiffAt ℝ r f 0}
  zero_mem' := by
    change ContDiffAt ℝ r (fun _ : ℝ => (0 : ℝ)) 0
    exact contDiffAt_const
  one_mem' := by
    change ContDiffAt ℝ r (fun _ : ℝ => (1 : ℝ)) 0
    exact contDiffAt_const
  add_mem' {a b} ha hb := by
    change ContDiffAt ℝ r a 0 at ha
    change ContDiffAt ℝ r b 0 at hb
    exact ha.add hb
  mul_mem' {a b} ha hb := by
    change ContDiffAt ℝ r a 0 at ha
    change ContDiffAt ℝ r b 0 at hb
    exact ha.mul hb
  neg_mem' {a} ha := by
    change ContDiffAt ℝ r a 0 at ha
    exact ha.neg

private noncomputable def constCoefficient (r : ℕ) : ℝ →+* smoothCoefficient r where
  toFun a := ⟨fun _ => a, by
    change ContDiffAt ℝ r (fun _ : ℝ => a) 0
    exact contDiffAt_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def atParameter (r : ℕ) (g : ℝ) : smoothCoefficient r →+* ℝ where
  toFun f := f.val g
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section CoordinatePolynomial

variable {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ}

noncomputable def paramEval (p : MvPolynomial κ (smoothCoefficient r))
    (g : ℝ) (z : κ → ℝ) : ℝ := p.eval₂ (atParameter r g) z

/-- A finite polynomial whose coefficients are smooth at zero can be
differentiated under its Gaussian integral. -/
theorem polynomial_parametric_integral (C : Matrix κ κ ℝ)
    (p : MvPolynomial κ (smoothCoefficient r)) :
    let μ := Bg.gaussianCoords 0 C
    (∀ z, ContDiffAt ℝ r (fun g => paramEval p g z) 0) ∧
      (∀ g, Integrable (paramEval p g) μ) ∧
      ContDiffAt ℝ r (fun g => ∫ z, paramEval p g z ∂μ) 0 ∧
      ∀ k ≤ r, Integrable (fun z => iteratedDeriv k (fun g => paramEval p g z) 0) μ ∧
        iteratedDeriv k (fun g => ∫ z, paramEval p g z ∂μ) 0 =
          ∫ z, iteratedDeriv k (fun g => paramEval p g z) 0 ∂μ := by
  dsimp only
  let μ := Bg.gaussianCoords 0 C
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    let P := MvPolynomial.monomial m (1:ℝ)
    have hP : Integrable (fun z => P.eval z) μ := Bg.WickStep.integrableEval C P
    have hA : ContDiffAt ℝ r a.val 0 := a.property
    have he (g : ℝ) (z : κ → ℝ) : paramEval (monomial m a) g z = a.val g * P.eval z := by
      unfold paramEval P atParameter
      simp [MvPolynomial.eval_monomial]
    simp only [he]
    have hmean : (fun g => ∫ z, a.val g * P.eval z ∂μ) =
        fun g => a.val g * ∫ z, P.eval z ∂μ := by
      funext g
      exact integral_const_mul _ _
    rw [hmean]
    refine ⟨fun z => hA.mul contDiffAt_const, fun g => by
      simpa only [show paramEval (monomial m a) g = (fun z => a.val g * P.eval z) from
        funext fun z => he g z] using hP.const_mul (a.val g), hA.mul
      contDiffAt_const, fun k hk => ?_⟩
    have hD (z : κ → ℝ) : iteratedDeriv k (fun g => a.val g * P.eval z) 0 =
      iteratedDeriv k a.val 0 * P.eval z := by rw [iteratedDeriv_mul_const_field]
    simp only [hD,iteratedDeriv_mul_const_field]
    exact ⟨hP.const_mul _, (integral_const_mul _ _).symm⟩
  | add p q hp hq =>
    have he (g : ℝ) (z : κ → ℝ) : paramEval (p+q) g z =
      paramEval p g z + paramEval q g z := by simp [paramEval]
    simp only [he]
    have hmean : (fun g => ∫ z, (paramEval p g z + paramEval q g z) ∂μ) =
        fun g => (∫ z, paramEval p g z ∂μ) + ∫ z, paramEval q g z ∂μ := by
      funext g
      exact integral_add (hp.2.1 g) (hq.2.1 g)
    rw [hmean]
    refine ⟨fun z => (hp.1 z).add (hq.1 z), fun g => by
      rw [show paramEval (p+q) g = (fun z => paramEval p g z + paramEval q g z) from
        funext fun z => he g z]
      exact (hp.2.1 g).add (hq.2.1 g),
      hp.2.2.1.add hq.2.2.1, fun k hk => ?_⟩
    have hD (z : κ → ℝ) : iteratedDeriv k (fun g => paramEval p g z + paramEval q g z) 0 =
      iteratedDeriv k (fun g => paramEval p g z) 0 +
        iteratedDeriv k (fun g => paramEval q g z) 0 :=
      iteratedDeriv_add ((hp.1 z).of_le (by exact_mod_cast hk))
        ((hq.1 z).of_le (by exact_mod_cast hk))
    simp only [hD]
    obtain ⟨hpI,hpE⟩ := hp.2.2.2 k hk
    obtain ⟨hqI,hqE⟩ := hq.2.2.2 k hk
    refine ⟨hpI.add hqI,?_⟩
    change iteratedDeriv k ((fun g => ∫ z, paramEval p g z ∂μ) +
      (fun g => ∫ z, paramEval q g z ∂μ)) 0 = _
    rw [iteratedDeriv_add (hp.2.2.1.of_le (by exact_mod_cast hk))
      (hq.2.2.1.of_le (by exact_mod_cast hk)), hpE,hqE,integral_add hpI hqI]

end CoordinatePolynomial

section GramPolynomial

variable {X Y : Type} {n r : ℕ}
    (e : ℝ → Amb n) (v : ℝ → Y → Amb n)
    (he : ContDiffAt ℝ r e 0) (hv : ∀ y, ContDiffAt ℝ r (fun g => v g y) 0)

private noncomputable def legCoord (a : Leg X Y) (i : Fin n) :
    MvPolynomial (X × Fin n) (smoothCoefficient r) :=
  match a with
  | .pole => MvPolynomial.C ⟨fun g => e g i, by
      change ContDiffAt ℝ r (fun g => e g i) 0
      exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp 0 he⟩
  | .out y => MvPolynomial.C
      ⟨fun g => v g y i, by
        change ContDiffAt ℝ r (fun g => v g y i) 0
        exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp 0 (hv y)⟩
  | .noise x => MvPolynomial.X (x,i)

private theorem legCoord_eval (a : Leg X Y) (i : Fin n) (g : ℝ) (z : X × Fin n → ℝ) :
    paramEval (legCoord e v he hv a i) g z =
      legValue (e g) (v g) (fun x => WithLp.toLp 2 fun i => z (x,i)) a i := by
  cases a <;> simp [legCoord,paramEval,atParameter,legValue]

private noncomputable def letterCoord (s : Sym2 (Leg X Y)) :
    MvPolynomial (X × Fin n) (smoothCoefficient r) :=
  s.lift ⟨fun a b => ∑ i, legCoord e v he hv a i * legCoord e v he hv b i,
    fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩

private theorem letterCoord_eval (s : Sym2 (Leg X Y)) (g : ℝ) (z : X × Fin n → ℝ) :
    paramEval (letterCoord e v he hv s) g z =
      letterEval (legValue (e g) (v g) (fun x => WithLp.toLp 2 fun i => z (x,i))) s := by
  induction s using Sym2.ind with
  | _ a b =>
    unfold letterCoord letterEval
    simp only [Sym2.lift_mk, paramEval]
    change (MvPolynomial.eval₂Hom (atParameter r g) z) (∑ i, _) = _
    rw [map_sum]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    have ha := legCoord_eval e v he hv a i g z
    have hb := legCoord_eval e v he hv b i g z
    rw [map_mul]
    change paramEval _ g z * paramEval _ g z = _
    rw [ha,hb]
    ring

/-- A Gram polynomial with smooth external fields has a finite coordinate
polynomial with smooth coefficients. -/
private noncomputable def gramCoord (p : MvPolynomial (Sym2 (Leg X Y)) ℝ) :
    MvPolynomial (X × Fin n) (smoothCoefficient r) :=
  p.eval₂ ((MvPolynomial.C (R := smoothCoefficient r)).comp (constCoefficient r))
    (letterCoord e v he hv)

private theorem gramCoord_eval (p : MvPolynomial (Sym2 (Leg X Y)) ℝ)
    (g : ℝ) (z : X × Fin n → ℝ) :
    paramEval (gramCoord e v he hv p) g z =
      p.eval (letterEval (legValue (e g) (v g) (fun x => WithLp.toLp 2 fun i => z (x,i)))) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [gramCoord,paramEval,atParameter,constCoefficient]
  | add p q hp hq => simp [gramCoord,paramEval] at hp hq ⊢; rw [hp,hq]
  | mul_X p s hp =>
    unfold gramCoord at hp ⊢
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul,
      MvPolynomial.eval_X, paramEval] at hp ⊢
    rw [hp]
    exact congrArg (_ * ·) (letterCoord_eval e v he hv s g z)

include he hv in
/-- Smooth external readouts commute with differentiation of the finite
Gaussian Gram expectation. -/
theorem gram_parametric_integral [Fintype X] [DecidableEq X]
    (C : Matrix (X × Fin n) (X × Fin n) ℝ)
    (p : MvPolynomial (Sym2 (Leg X Y)) ℝ) :
    let μ := Bg.gaussianCoords 0 C
    let f := fun g z => p.eval (letterEval
      (legValue (e g) (v g) (fun x => WithLp.toLp 2 fun i => z (x,i))))
    (∀ z, ContDiffAt ℝ r (fun g => f g z) 0) ∧
      (∀ g, Integrable (f g) μ) ∧
      ContDiffAt ℝ r (fun g => ∫ z, f g z ∂μ) 0 ∧
      ∀ k ≤ r, Integrable (fun z => iteratedDeriv k (fun g => f g z) 0) μ ∧
        iteratedDeriv k (fun g => ∫ z, f g z ∂μ) 0 =
          ∫ z, iteratedDeriv k (fun g => f g z) 0 ∂μ := by
  have h := polynomial_parametric_integral C (gramCoord e v he hv p)
  dsimp only
  have heval (g : ℝ) : paramEval (gramCoord e v he hv p) g =
      fun z => p.eval (letterEval (legValue (e g) (v g)
        (fun x => WithLp.toLp 2 fun i => z (x,i)))) :=
    funext fun z => gramCoord_eval e v he hv p g z
  simp only [heval] at h
  exact h

include he hv in
/-- Finite linear combinations with smooth scale-dependent weights have
the same differentiation-under-the-integral identity. -/
theorem gram_parametric_sum_integral [Fintype X] [DecidableEq X] {k : ℕ}
    (C : Matrix (X × Fin n) (X × Fin n) ℝ)
    (p : Fin k → MvPolynomial (Sym2 (Leg X Y)) ℝ)
    (a : Fin k → ℝ → ℝ) (ha : ∀ i, ContDiffAt ℝ r (a i) 0) :
    let μ := Bg.gaussianCoords 0 C
    let f := fun g z => ∑ i, a i g * (p i).eval (letterEval
      (legValue (e g) (v g) (fun x => WithLp.toLp 2 fun i => z (x,i))))
    (∀ z, ContDiffAt ℝ r (fun g => f g z) 0) ∧
      (∀ g, Integrable (f g) μ) ∧
      ContDiffAt ℝ r (fun g => ∫ z, f g z ∂μ) 0 ∧
      ∀ j ≤ r, Integrable (fun z => iteratedDeriv j (fun g => f g z) 0) μ ∧
        iteratedDeriv j (fun g => ∫ z, f g z ∂μ) 0 =
          ∫ z, iteratedDeriv j (fun g => f g z) 0 ∂μ := by
  let A (i : Fin k) : smoothCoefficient r := ⟨a i, ha i⟩
  let Q : MvPolynomial (X × Fin n) (smoothCoefficient r) :=
    ∑ i, MvPolynomial.C (A i) * gramCoord e v he hv (p i)
  have h := polynomial_parametric_integral C Q
  have hQ (g : ℝ) : paramEval Q g = fun z => ∑ i, a i g * (p i).eval (letterEval
      (legValue (e g) (v g) (fun x => WithLp.toLp 2 fun i => z (x,i)))) := by
    funext z
    change (MvPolynomial.eval₂Hom (atParameter r g) z) (∑ i, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    change paramEval (MvPolynomial.C (A i)) g z *
      paramEval (gramCoord e v he hv (p i)) g z = _
    rw [show paramEval (MvPolynomial.C (A i)) g z = a i g by
      simp [paramEval, atParameter, A]]
    rw [gramCoord_eval]
  simp only [hQ] at h
  exact h

end GramPolynomial

end SigmaModel.DriftTorusMatch


