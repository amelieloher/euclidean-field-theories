module

public import Phi44Eps.Defs.S5.Moments
public import Mathlib.Probability.Moments.Basic
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.LogLaplace.Derivative
import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
# The one-spin law and its generating function

The law in paper lines 1945–1949 has quadratic coefficient `m` and quartic coefficient `g`.
Integration by parts gives both a recursion for its even moments and a differential equation
for its logarithmic moment-generating function.
-/

open MeasureTheory ProbabilityTheory Finset Phi44Eps.Proofs.OneSite
open scoped ENNReal ContDiff Topology

namespace Phi44Eps.Proofs.OneSpin

@[expose] public noncomputable def law (m g : ℝ) : Measure (Unit → ℝ) :=
  ferroLaw (ENNReal.ofReal g) 0 (fun _ _ => -m) 0

@[expose] public def spin (φ : Unit → ℝ) : ℝ := φ ()

@[expose] public noncomputable def response (m g : ℝ) : ℝ → ℝ :=
  deriv (cgf spin (law m g))

private theorem expBounded_exp (t : ℝ) : ExpBounded (fun φ => Real.exp (t * spin φ)) := by
  refine ⟨|t| + 1, fun φ => ?_⟩
  simp only [Real.abs_exp, Fintype.sum_unique, spin]
  have he : t * φ () ≤ (|t| + 1) * |φ ()| := by
    calc
      t * φ () ≤ |t * φ ()| := le_abs_self _
      _ = |t| * |φ ()| := abs_mul _ _
      _ ≤ _ := by linarith [abs_nonneg (φ ())]
  exact (Real.exp_le_exp.mpr he).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg t]))

private theorem exp_integrable {m g : ℝ} (hg : 0 < g) (t : ℝ) :
    Integrable (fun φ => Real.exp (t * spin φ)) (law m g) :=
  integrable_ferroLaw (ENNReal.ofReal_pos.mpr hg) 0 _ 0 (by unfold spin; fun_prop) (expBounded_exp t)

public theorem hasExpMoments {m g : ℝ} (hg : 0 < g) : HasExpMoments (law m g) := by
  refine ⟨isProbabilityMeasure_ferroLaw (ENNReal.ofReal_pos.mpr hg) 0 _ 0, fun s C => ?_⟩
  have hc : Continuous (fun φ : Unit → ℝ => Real.exp (C * ∑ x ∈ s, |φ x|)) := by fun_prop
  refine integrable_ferroLaw (ENNReal.ofReal_pos.mpr hg) 0 _ 0 hc ⟨|C| + 1, fun φ => ?_⟩
  rw [Real.abs_exp]
  have h0 := sum_nonneg (s := s) (f := fun x => |φ x|) fun x _ => abs_nonneg _
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ s) (f := fun x => |φ x|) fun x _ _ => abs_nonneg _
  have he := mul_le_mul (show C ≤ |C| + 1 by linarith [le_abs_self C]) hs h0 (by positivity)
  exact (Real.exp_le_exp.mpr he).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg C]))

private theorem interior_mem {m g : ℝ} (hg : 0 < g) (t : ℝ) :
    t ∈ interior (integrableExpSet spin (law m g)) := by
  have h : integrableExpSet spin (law m g) = Set.univ := Set.eq_univ_of_forall (exp_integrable hg)
  rw [h, interior_univ]
  trivial

private theorem cgf_smooth {m g : ℝ} (hg : 0 < g) : ContDiff ℝ ∞ (cgf spin (law m g)) :=
  contDiff_iff_contDiffAt.mpr fun t => (analyticAt_cgf (interior_mem hg t)).contDiffAt

public theorem response_smooth {m g : ℝ} (hg : 0 < g) : ContDiff ℝ ∞ (response m g) :=
  (cgf_smooth hg).deriv' (n := ∞)

private theorem cgf_even {m g : ℝ} (hg : 0 < g) (t : ℝ) :
    cgf spin (law m g) (-t) = cgf spin (law m g) t := by
  unfold cgf mgf law
  rw [integral_ferroLaw (ENNReal.ofReal_pos.mpr hg) 0 (fun _ _ : Unit => -m) 0 (fun φ => Real.exp (-t * spin φ)),
    integral_ferroLaw (ENNReal.ofReal_pos.mpr hg) 0 (fun _ _ : Unit => -m) 0 (fun φ => Real.exp (t * spin φ))]
  congr 2
  let e : (Unit → ℝ) ≃ᵐ (Unit → ℝ) := MeasurableEquiv.neg _
  have he : MeasurePreserving e (ferroRef (ENNReal.ofReal g) 0 Unit) (ferroRef (ENNReal.ofReal g) 0 Unit) := by
    apply measurePreserving_pi
    intro x
    exact ⟨measurable_neg, isEvenSpin_singleSpin (X := Unit) _ _ x⟩
  rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae (ae_of_all _ fun φ => ?_)
  change Real.exp (-t * spin (-φ)) * Real.exp (ferroExponent (fun _ _ => -m) 0 (-φ)) =
    Real.exp (t * spin φ) * Real.exp (ferroExponent (fun _ _ => -m) 0 φ)
  simp [spin, ferroExponent]

public theorem response_even_deriv_eq_zero {m g : ℝ} (hg : 0 < g) {r : ℕ} (hr : Even r) :
    iteratedDeriv r (response m g) 0 = 0 := by
  let K := cgf spin (law m g)
  change iteratedDeriv r (deriv K) 0 = 0
  rw [← iteratedDeriv_succ']
  have he : (fun x => K (-x)) = K := funext (cgf_even hg)
  have h := iteratedDeriv_comp_neg (r + 1) K (0 : ℝ)
  rw [he, neg_zero, pow_succ, hr.neg_one_pow, one_mul, smul_eq_mul, neg_one_mul] at h
  linarith

public theorem response_deriv_eq_cumulant {m g : ℝ} (hg : 0 < g) (r : ℕ) :
    iteratedDeriv r (response m g) 0 =
      jointCumulant (law m g) (fun (_ : Fin (r + 1)) => spin) := by
  have instOneSpinProbability : IsProbabilityMeasure (law m g) := (hasExpMoments hg).1
  let F : Unit → (Unit → ℝ) → ℝ := fun _ => spin
  have hD := jointCumulantDerivative (Unit → ℝ) (law m g) Unit F
    (fun _ => (measurable_pi_apply ()).aemeasurable)
    (fun t => by simpa only [Fintype.sum_unique] using exp_integrable (m := m) hg (t ()))
  let L : ℝ →L[ℝ] (Unit → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (fun _ => (1 : ℝ))
  have hL (t : ℝ) : L t = fun _ => t := by ext i; simp [L]
  have hK : cgf spin (law m g) = logLaplace (law m g) F ∘ L := by
    ext t
    simp only [cgf, mgf, Function.comp_apply, logLaplace, Fintype.sum_unique, hL, F]
  have hL0 : L 0 = 0 := map_zero L
  have hv : (fun _ : Fin (r + 1) => L 1) = fun _ => (Pi.single () (1 : ℝ) : Unit → ℝ) := by
    ext i j
    cases j
    simp [hL]
  have h := (hD.2 (r + 1) (by omega) (fun _ => ()) 0).2
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, tilted_const] at h
  rw [response, ← iteratedDeriv_succ', ← show iteratedFDeriv ℝ (r + 1) (cgf spin (law m g)) 0 (fun _ => 1) =
      iteratedDeriv (r + 1) (cgf spin (law m g)) 0 by simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod],
    hK, L.iteratedFDeriv_comp_right hD.1 0 (by exact_mod_cast le_top), ContinuousMultilinearMap.compContinuousLinearMap_apply,
    hL0, hv]
  exact h

public theorem pow_integrable {m g : ℝ} (hg : 0 < g) (k : ℕ) :
    Integrable (fun φ => spin φ ^ k) (law m g) :=
  integrable_ferroLaw (ENNReal.ofReal_pos.mpr hg) 0 _ 0 (by unfold spin; fun_prop)
    (expBounded_pow (expBounded_apply ()) k)

public theorem moment_recursion {m g : ℝ} (hg : 0 < g) (k : ℕ) :
    m * (∫ φ, spin φ ^ (2 * k + 2) ∂law m g) + g * (∫ φ, spin φ ^ (2 * k + 4) ∂law m g) =
      (2 * (k : ℝ) + 1) * (∫ φ, spin φ ^ (2 * k) ∂law m g) := by
  have hJ : Matrix.IsSymm (fun _ _ : Unit => -m) := by ext; rfl
  have hd (φ : Unit → ℝ) : HasDerivAt (fun s => spin (Function.update φ () s) ^ (2 * k + 1))
      ((2 * (k : ℝ) + 1) * spin φ ^ (2 * k)) (φ ()) := by
    simpa [spin, Nat.cast_add, Nat.cast_mul] using (hasDerivAt_pow (2 * k + 1) (φ ()))
  have h := (siteIntegrationByParts Unit (ENNReal.ofReal g) 0 _ 0 (ENNReal.ofReal_pos.mpr hg)
    ENNReal.ofReal_lt_top hJ () (fun φ => spin φ ^ (2 * k + 1))
    (fun φ => (2 * (k : ℝ) + 1) * spin φ ^ (2 * k)) (by unfold spin; fun_prop) (by unfold spin; fun_prop)
    (expBounded_pow (expBounded_apply ()) _) (expBounded_mul (expBounded_const _) (expBounded_pow (expBounded_apply ()) _)) hd).2.2
  change (∫ φ, (2 * (k : ℝ) + 1) * spin φ ^ (2 * k) ∂law m g) = _ at h
  rw [integral_const_mul] at h
  rw [h]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((pow_integrable hg _).const_mul _) ((pow_integrable hg _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [Fintype.sum_unique, Pi.zero_apply, ENNReal.toReal_ofReal hg.le, neg_mul, sub_neg_eq_add, sub_zero, spin,
    show 2 * k + 4 = (2 * k + 1) + 3 by omega, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_add, pow_one]
  ring

private theorem mgf_equation {m g : ℝ} (hg : 0 < g) (t : ℝ) :
    m * iteratedDeriv 1 (mgf spin (law m g)) t + g * iteratedDeriv 3 (mgf spin (law m g)) t =
      t * mgf spin (law m g) t := by
  have hJ : Matrix.IsSymm (fun _ _ : Unit => -m) := by ext; rfl
  have hd (φ : Unit → ℝ) : HasDerivAt (fun s => Real.exp (t * spin (Function.update φ () s)))
      (t * Real.exp (t * spin φ)) (φ ()) := by
    simpa [spin, mul_comm] using (((hasDerivAt_id (φ ())).const_mul t).exp)
  have h := (siteIntegrationByParts Unit (ENNReal.ofReal g) 0 _ 0 (ENNReal.ofReal_pos.mpr hg)
    ENNReal.ofReal_lt_top hJ () (fun φ => Real.exp (t * spin φ))
    (fun φ => t * Real.exp (t * spin φ)) (by unfold spin; fun_prop) (by unfold spin; fun_prop)
    (expBounded_exp t) (expBounded_mul (expBounded_const t) (expBounded_exp t)) hd).2.2
  change (∫ φ, t * Real.exp (t * spin φ) ∂law m g) = _ at h
  change m * iteratedDeriv 1 (mgf spin (law m g)) t + g * iteratedDeriv 3 (mgf spin (law m g)) t =
    t * (∫ φ, Real.exp (t * spin φ) ∂law m g)
  rw [← integral_const_mul, h, iteratedDeriv_mgf (interior_mem hg t), iteratedDeriv_mgf (interior_mem hg t)]
  have hi (k : ℕ) : Integrable (fun φ => spin φ ^ k * Real.exp (t * spin φ)) (law m g) :=
    integrable_ferroLaw (ENNReal.ofReal_pos.mpr hg) 0 _ 0 (by unfold spin; fun_prop)
      (expBounded_mul (expBounded_pow (expBounded_apply ()) _) (expBounded_exp t))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi 1).const_mul _) ((hi 3).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [Fintype.sum_unique, Pi.zero_apply, ENNReal.toReal_ofReal hg.le, neg_mul, sub_neg_eq_add, sub_zero, spin, pow_one]
  ring

public theorem response_equation {m g : ℝ} (hg : 0 < g) :
    (fun t => m * response m g t + g * (deriv (deriv (response m g)) t +
      3 * response m g t * deriv (response m g) t + response m g t ^ 3)) = fun t => t := by
  let K := cgf spin (law m g)
  let f := response m g
  let M := mgf spin (law m g)
  have instOneSpinProbability : IsProbabilityMeasure (law m g) := (hasExpMoments hg).1
  have hM (t : ℝ) : 0 < M t := mgf_pos' (NeZero.ne _) (exp_integrable hg t)
  have he : (fun t => Real.exp (K t)) = M := funext fun t => Real.exp_log (hM t)
  have hK (t : ℝ) : HasDerivAt K (f t) t := ((cgf_smooth hg).differentiable (by simp) t).hasDerivAt
  have hf (t : ℝ) : HasDerivAt f (deriv f t) t := ((response_smooth hg).differentiable (by simp) t).hasDerivAt
  have hf' (t : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (((response_smooth hg).deriv' (n := ∞)).differentiable (by simp) t).hasDerivAt
  have h1 : deriv M = fun t => f t * M t := by
    funext t
    have h := (hK t).exp
    rw [he] at h
    simpa only [show Real.exp (K t) = M t from congrFun he t, mul_comm] using h.deriv
  have hMd (t : ℝ) : HasDerivAt M (f t * M t) t := by
    rw [← congrFun h1 t]
    exact (differentiableAt_mgf (interior_mem hg t)).hasDerivAt
  have h2 : deriv (deriv M) = fun t => deriv f t * M t + f t * (f t * M t) := by
    funext t
    rw [h1]
    exact ((hf t).mul (hMd t)).deriv
  have h3 (t : ℝ) : iteratedDeriv 3 M t =
      (deriv (deriv f) t + 3 * f t * deriv f t + f t ^ 3) * M t := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h2]
    refine (((hf' t).mul (hMd t)).add ((hf t).mul ((hf t).mul (hMd t)))).deriv.trans ?_
    simp only [Pi.mul_apply]
    ring
  funext t
  change m * f t + g * (deriv (deriv f) t + 3 * f t * deriv f t + f t ^ 3) = t
  apply mul_right_cancel₀ (hM t).ne'
  have h := mgf_equation (m := m) hg t
  change m * iteratedDeriv 1 M t + g * iteratedDeriv 3 M t = t * M t at h
  rw [iteratedDeriv_one, h1, h3] at h
  linear_combination h

end Phi44Eps.Proofs.OneSpin
