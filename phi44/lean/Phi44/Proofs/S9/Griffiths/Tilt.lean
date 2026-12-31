module

public import Phi44.Proofs.S9.Griffiths.Sign
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-! Griffiths I and II for a finite collection of real spins, with a continuous
even site energy and a polynomial of nonnegative coefficients in the exponent. -/

public noncomputable section

open MeasureTheory MvPolynomial
open scoped ENNReal NNReal

namespace Phi44.Proofs.Griffiths

variable {V : Type*}

/-- The site-energy part of the exponent is invariant under the independent
sign changes, and its sum over two replicas is invariant under the replica actions. -/
structure EvenEnergy (E : (V → ℝ) → ℝ) : Prop where
  continuous : Continuous E
  sign (e : V → Bool) (z : V → ℝ) : E (signAction e z) = E z
  replica (e : V ⊕ V → Bool) (z : (V → ℝ) × (V → ℝ)) :
    E (replicaAction e z).1 + E (replicaAction e z).2 = E z.1 + E z.2

theorem EvenEnergy.const (c : ℝ) : EvenEnergy (fun _ : V → ℝ => c) :=
  ⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl⟩

theorem EvenEnergy.coordinate (f : ℝ → ℝ) (hc : Continuous f)
    (he : ∀ t, f (-t) = f t) (i : V) : EvenEnergy (fun z => f (z i)) :=
  ⟨hc.comp (continuous_apply i), fun e z => signAction_even f he e z i,
    fun e z => replicaAction_even_pair f he e z i⟩

theorem EvenEnergy.add {E F : (V → ℝ) → ℝ} (hE : EvenEnergy E) (hF : EvenEnergy F) :
    EvenEnergy (fun z => E z + F z) := by
  refine ⟨hE.continuous.add hF.continuous, fun e z => ?_, fun e z => ?_⟩
  · rw [hE.sign, hF.sign]
  · rw [add_add_add_comm, hE.replica, hF.replica, add_add_add_comm]

theorem EvenEnergy.sum {J : Type*} (s : Finset J) {E : J → (V → ℝ) → ℝ}
    (hE : ∀ j ∈ s, EvenEnergy (E j)) : EvenEnergy (fun z => ∑ j ∈ s, E j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (EvenEnergy.const (V := V) 0)
  | insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using
        (hE j (Finset.mem_insert_self ..)).add (ih fun i hi => hE i (Finset.mem_insert_of_mem hi))

variable [Fintype V]

private theorem integral_ofRealDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {w : Ω → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (f : Ω → ℝ) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∫ x, w x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

private theorem integrable_ofRealDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {w : Ω → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) {f : Ω → ℝ}
    (hf : Integrable f (μ.withDensity (fun x => ENNReal.ofReal (w x)))) :
    Integrable (fun x => w x * f x) μ := by
  simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf

private theorem replica_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (f * g) μ) :
    Integrable (fun z => (f z.1 - f z.2) * (g z.1 - g z.2)) (μ.prod μ) ∧
      (∫ z, (f z.1 - f z.2) * (g z.1 - g z.2) ∂μ.prod μ) =
        2 * ((∫ z, f z * g z ∂μ) - (∫ z, f z ∂μ) * ∫ z, g z ∂μ) := by
  have he (z : Ω × Ω) : (f z.1 - f z.2) * (g z.1 - g z.2) =
      ((f * g) z.1 - f z.1 * g z.2) - (g z.1 * f z.2 - (f * g) z.2) := by
    simp only [Pi.mul_apply]
    ring
  have h₁ := (hfg.comp_fst μ).sub (hf.mul_prod hg)
  have h₂ := (hg.mul_prod hf).sub (hfg.comp_snd μ)
  simp only [he]
  constructor
  · exact h₁.sub h₂
  · have h₁₂ := integral_sub h₁ h₂
    have hleft := integral_sub (hfg.comp_fst μ) (hf.mul_prod hg)
    have hright := integral_sub (hg.mul_prod hf) (hfg.comp_snd μ)
    simp only [Pi.sub_apply] at h₁₂
    rw [h₁₂, hleft, hright, integral_fun_fst, integral_fun_snd, integral_prod_mul, integral_prod_mul]
    simp only [probReal_univ, one_smul, Pi.mul_apply]
    ring

/-- The probability tilt of Lebesgue measure by the given exponent. -/
@[expose] def spinTilt (L : (V → ℝ) → ℝ) : Measure (V → ℝ) := volume.tilted L

theorem integrable_exp_of_spinTilt (L : (V → ℝ) → ℝ)
    (h : IsProbabilityMeasure (spinTilt L)) : Integrable (fun z => Real.exp (L z)) := by
  by_contra hn
  have hz : spinTilt L = 0 := tilted_of_not_integrable hn
  rw [hz] at h
  have hh : (0 : Measure (V → ℝ)) Set.univ = 1 := h.measure_univ
  exact zero_ne_one (show (0 : ℝ≥0∞) = 1 from hh)

private theorem spinTilt_density (L : (V → ℝ) → ℝ) :
    spinTilt L = (Measure.pi fun _ : V => (volume : Measure ℝ)).withDensity
      (fun z => ENNReal.ofReal (Real.exp (L z) / ∫ x, Real.exp (L x))) := by
  simp only [spinTilt, Measure.tilted, ← volume_pi]

private theorem exp_normalizer_pos (L : (V → ℝ) → ℝ)
    (h : IsProbabilityMeasure (spinTilt L)) : 0 < ∫ x, Real.exp (L x) :=
  integral_exp_pos (integrable_exp_of_spinTilt L h)

/-- Griffiths I for polynomial observables with nonnegative coefficients. -/
theorem integral_eval_nonneg (E : (V → ℝ) → ℝ) (hE : EvenEnergy E)
    (p q : MvPolynomial V ℝ≥0)
    (hμ : IsProbabilityMeasure (spinTilt (fun z => evalPos z q - E z)))
    (hp : Integrable (fun z => evalPos z p) (spinTilt (fun z => evalPos z q - E z))) :
    0 ≤ ∫ z, evalPos z p ∂spinTilt (fun z => evalPos z q - E z) := by
  let L : (V → ℝ) → ℝ := fun z => evalPos z q - E z
  let Z := ∫ x, Real.exp (L x)
  let w := fun z => Real.exp (L z) / Z
  have hZ : 0 < Z := exp_normalizer_pos L hμ
  have hw : Measurable w := (Real.continuous_exp.comp ((continuous_evalPos q).sub hE.continuous)).measurable.div_const _
  have hn (z) : 0 ≤ w z := div_nonneg (Real.exp_nonneg _) hZ.le
  change Integrable _ (spinTilt L) at hp
  change 0 ≤ ∫ z, evalPos z p ∂spinTilt L
  rw [spinTilt_density] at hp ⊢
  rw [integral_ofRealDensity _ hw hn]
  apply integral_nonneg_of_sign_symmetry signAction
    (measurePreserving_signAction volume (Measure.measurePreserving_neg volume)) id
    (fun z => Real.exp (-E z) / Z) _ (fun z => div_nonneg (Real.exp_nonneg _) hZ.le)
    p q (integrable_ofRealDensity hw hn hp)
  intro e z
  simp only [id_eq, w, L, hE.sign, sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
  ring

/-- Griffiths II in covariance form, with all three moments integrable. -/
theorem integral_eval_mul_le (E : (V → ℝ) → ℝ) (hE : EvenEnergy E)
    (p r q : MvPolynomial V ℝ≥0)
    (hμ : IsProbabilityMeasure (spinTilt (fun z => evalPos z q - E z)))
    (hp : Integrable (fun z => evalPos z p) (spinTilt (fun z => evalPos z q - E z)))
    (hr : Integrable (fun z => evalPos z r) (spinTilt (fun z => evalPos z q - E z)))
    (hpr : Integrable (fun z => evalPos z p * evalPos z r) (spinTilt (fun z => evalPos z q - E z))) :
    let μ := spinTilt (fun z => evalPos z q - E z)
    (∫ z, evalPos z p ∂μ) * (∫ z, evalPos z r ∂μ) ≤
      ∫ z, evalPos z p * evalPos z r ∂μ := by
  let L : (V → ℝ) → ℝ := fun z => evalPos z q - E z
  let μ := spinTilt L
  let Z := ∫ x, Real.exp (L x)
  let w := fun z => Real.exp (L z) / Z
  have hZ : 0 < Z := exp_normalizer_pos L hμ
  have hw : Measurable w := (Real.continuous_exp.comp ((continuous_evalPos q).sub hE.continuous)).measurable.div_const _
  have hn (z) : 0 ≤ w z := div_nonneg (Real.exp_nonneg _) hZ.le
  let f (z : (V → ℝ) × (V → ℝ)) :=
    (evalPos z.1 p - evalPos z.2 p) * (evalPos z.1 r - evalPos z.2 r)
  have : IsProbabilityMeasure μ := hμ
  have hprod : Integrable ((fun z => evalPos z p) * (fun z => evalPos z r)) μ := hpr
  obtain ⟨hf, hc⟩ := replica_integral μ hp hr hprod
  change Integrable f (μ.prod μ) at hf
  suffices hh : 0 ≤ ∫ z, f z ∂μ.prod μ by
    change (∫ z, f z ∂μ.prod μ) = _ at hc
    rw [hc] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by norm_num))
  let ρ := Measure.pi fun _ : V => (volume : Measure ℝ)
  have hd : μ.prod μ = (ρ.prod ρ).withDensity
      (fun z => ENNReal.ofReal (w z.1 * w z.2)) := by
    rw [show μ = ρ.withDensity (fun z => ENNReal.ofReal (w z)) from spinTilt_density L,
      prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (hn z.1)).symm
  have hwm : Measurable (fun z : (V → ℝ) × (V → ℝ) => w z.1 * w z.2) :=
    (hw.comp measurable_fst).mul (hw.comp measurable_snd)
  have hwn (z : (V → ℝ) × (V → ℝ)) : 0 ≤ w z.1 * w z.2 := mul_nonneg (hn _) (hn _)
  rw [hd] at hf ⊢
  rw [integral_ofRealDensity _ hwm hwn]
  obtain ⟨S, _, hS⟩ := exists_replica_polynomials q
  obtain ⟨_, P, hP⟩ := exists_replica_polynomials p
  obtain ⟨_, R, hR⟩ := exists_replica_polynomials r
  apply integral_nonneg_of_sign_symmetry replicaAction
    (measurePreserving_replicaAction volume (Measure.measurePreserving_neg volume))
    (fun z => replicaCoords z.1 z.2)
    (fun z => Real.exp (-(E z.1 + E z.2)) / Z ^ 2)
    _ (fun _ => div_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    (P * R) S (integrable_ofRealDensity hwm hwn hf)
  intro e z
  let a := replicaAction e z
  change (Real.exp (L a.1) / Z * (Real.exp (L a.2) / Z)) * f a = _
  have he : L a.1 + L a.2 =
      evalPos (signAction e (replicaCoords z.1 z.2)) S - (E z.1 + E z.2) := by
    simp only [L, sub_add_sub_comm, (hS a.1 a.2).1, a, replicaCoords_action, hE.replica]
  rw [div_mul_div_comm, ← Real.exp_add, he, sub_eq_add_neg, Real.exp_add, ← sq, map_mul]
  simp only [f, (hP a.1 a.2).2, (hR a.1 a.2).2, a, replicaCoords_action]
  ring

end Phi44.Proofs.Griffiths
