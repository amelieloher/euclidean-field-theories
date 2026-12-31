module

public import SigmaModel.Proofs.Drift.FiniteConditional.Polynomial
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # DriftFiniteConditional, L2219–2236 and L2250–2263.
Differentiation of polynomial tests against a locally perturbed Gaussian density. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Small quadratic changes in the exponent preserve Gaussian polynomial domination. -/
@[expose] def SmallExponent (q : ℝ → (ι → ℝ) → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ t in 𝓝 0, ∀ z, |q t z| ≤ c * (1 + ‖z‖) ^ 2

private theorem exponential_poly_bound (C : Matrix ι ι ℝ)
    {q p : ℝ → (ι → ℝ) → ℝ} {n : ℕ} (hq : SmallExponent q) (hp : PolyPath n p) :
    ∃ B : (ι → ℝ) → ℝ, Integrable B (Bg.gaussianCoords 0 C) ∧
      ∀ᶠ t in 𝓝 0, ∀ z, ‖Real.exp (-q t z) * p t z‖ ≤ B z := by
  let μ := Bg.gaussianCoords 0 C
  obtain ⟨c, hc, hce⟩ := IsGaussian.exists_integrable_exp_sq μ
  obtain ⟨A, hA, k, hb⟩ := hp.bound
  let B (z : ι → ℝ) := A * ((1 + ‖z‖) ^ (2 * k) +
    Real.exp c * Real.exp (c * ‖z‖ ^ 2))
  refine ⟨B, ((Bg.Homotopy.gaussian_power_integrable 0 C (2 * k)).add
    (hce.const_mul (Real.exp c))).const_mul A, ?_⟩
  filter_upwards [hq (c / 4) (by positivity), hb] with t ht hpt
  intro z
  have h₁ : Real.exp (-q t z) ^ 2 ≤ Real.exp c * Real.exp (c * ‖z‖ ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq := (neg_le_abs (q t z)).trans (ht z)
    have hs : 0 ≤ c * (‖z‖ - 1) ^ 2 := by positivity
    push_cast
    nlinarith only [hq, hs]
  have h₂ : (1 + ‖z‖) ^ k * Real.exp (-q t z) ≤
      (1 + ‖z‖) ^ (2 * k) + Real.exp c * Real.exp (c * ‖z‖ ^ 2) := by
    rw [pow_mul', pow_two]
    nlinarith only [sq_nonneg ((1 + ‖z‖) ^ k - Real.exp (-q t z)), h₁,
      sq_nonneg ((1 + ‖z‖) ^ k), sq_nonneg (Real.exp (-q t z))]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-q t z) * (A * (1 + ‖z‖) ^ k) :=
      mul_le_mul_of_nonneg_left (hpt z) (Real.exp_nonneg _)
    _ = A * ((1 + ‖z‖) ^ k * Real.exp (-q t z)) := by ring
    _ ≤ B z := mul_le_mul_of_nonneg_left h₂ hA

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_derivative_point {q p r s : ℝ → (ι → ℝ) → ℝ}
    (hq : ∀ᶠ t in 𝓝 0, ∀ z, HasDerivAt (fun a => q a z) (r t z) t)
    (hp : ∀ᶠ t in 𝓝 0, ∀ z, HasDerivAt (fun a => p a z) (s t z) t) :
    ∀ᶠ t in 𝓝 0, ∀ z, HasDerivAt (fun a => Real.exp (-q a z) * p a z)
      (Real.exp (-q t z) * (s t z - r t z * p t z)) t := by
  filter_upwards [hq, hp] with t ht ht'
  intro z
  convert ((ht z).neg.exp.mul (ht' z)) using 1
  simp only [Pi.neg_apply]
  ring

private theorem weighted_hasDerivAt (C : Matrix ι ι ℝ)
    {q p r s : ℝ → (ι → ℝ) → ℝ} {n m : ℕ}
    (hq : PolyPath n q) (hp : PolyPath n p) (hr : PolyPath m r) (hs : PolyPath m s)
    (hm : m ≤ n) (hsmall : SmallExponent q)
    (hdq : ∀ᶠ t in 𝓝 0, ∀ z, HasDerivAt (fun a => q a z) (r t z) t)
    (hdp : ∀ᶠ t in 𝓝 0, ∀ z, HasDerivAt (fun a => p a z) (s t z) t) :
    ∀ᶠ t in 𝓝 0,
      HasDerivAt (fun a => ∫ z, Real.exp (-q a z) * p a z ∂Bg.gaussianCoords 0 C)
        (∫ z, Real.exp (-q t z) * (s t z - r t z * p t z) ∂Bg.gaussianCoords 0 C) t := by
  let μ := Bg.gaussianCoords 0 C
  let F (t : ℝ) (z : ι → ℝ) := Real.exp (-q t z) * p t z
  let D (t : ℝ) (z : ι → ℝ) := Real.exp (-q t z) * (s t z - r t z * p t z)
  have hD := hs.sub (hr.mul (hp.mono hm))
  obtain ⟨A, hA, hAb⟩ := exponential_poly_bound C hsmall hp
  obtain ⟨B, hB, hBb⟩ := exponential_poly_bound C hsmall hD
  have hder := weighted_derivative_point hdq hdp
  have he := hAb.and (hBb.and hder)
  obtain ⟨U, hU, hu, h0⟩ := mem_nhds_iff.mp he
  have hmF (t : ℝ) : Continuous (F t) :=
    ((hq.continuous t).neg.rexp).mul (hp.continuous t)
  have hmD (t : ℝ) : Continuous (D t) :=
    ((hq.continuous t).neg.rexp).mul (hD.continuous t)
  filter_upwards [hu.mem_nhds h0] with t ht
  have hAt := (hU ht).1
  have hi : Integrable (F t) μ := hA.mono' (hmF t).aestronglyMeasurable (ae_of_all _ hAt)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (s := U) (hu.mem_nhds ht)
    (Eventually.of_forall fun a => (hmF a).aestronglyMeasurable) hi
    (hmD t).aestronglyMeasurable
    (ae_of_all _ fun z a ha => (hU ha).2.1 z) hB
    (ae_of_all _ fun z a ha => (hU ha).2.2 z)).2

/-- Both time derivatives of a Gaussian expectation can be brought inside the integral. -/
theorem weighted_jet (C : Matrix ι ι ℝ)
    {q p : ℝ → (ι → ℝ) → ℝ} (hq : PolyPath 2 q) (hp : PolyPath 2 p)
    (hsmall : SmallExponent q) :
    let F (t : ℝ) (z : ι → ℝ) := Real.exp (-q t z) * p t z
    let I (t : ℝ) := ∫ z, F t z ∂Bg.gaussianCoords 0 C
    ∀ j : ℕ, j = 1 ∨ j = 2 →
      iteratedDeriv j I 0 = ∫ z, iteratedDeriv j (fun t => F t z) 0 ∂Bg.gaussianCoords 0 C := by
  intro F I
  obtain ⟨r, hr, hdr⟩ := hq.derivative (n := 1)
  obtain ⟨s, hs, hds⟩ := hp.derivative (n := 1)
  let p' (t : ℝ) (z : ι → ℝ) := s t z - r t z * p t z
  have hp' : PolyPath 1 p' := hs.sub (hr.mul (hp.mono (by decide)))
  obtain ⟨s', hs', hds'⟩ := hp'.derivative (n := 0)
  let G (t : ℝ) (z : ι → ℝ) := Real.exp (-q t z) * p' t z
  let J (t : ℝ) := ∫ z, G t z ∂Bg.gaussianCoords 0 C
  let H (t : ℝ) (z : ι → ℝ) := Real.exp (-q t z) * (s' t z - r t z * p' t z)
  have hdI := weighted_hasDerivAt C hq hp hr hs (by decide) hsmall hdr hds
  have hdJ := weighted_hasDerivAt C (hq.mono (by decide : 1 ≤ 2)) hp'
    (hr.mono (by decide : 0 ≤ 1)) hs' (by decide) hsmall hdr hds'
  have heI : deriv I =ᶠ[𝓝 0] J := hdI.mono fun t ht => ht.deriv
  have heF (z : ι → ℝ) : deriv (fun t => F t z) =ᶠ[𝓝 0] fun t => G t z :=
    (weighted_derivative_point hdr hds).mono fun t ht => (ht z).deriv
  intro j hj
  rcases hj with rfl | rfl
  · simp only [iteratedDeriv_one, heI.eq_of_nhds, fun z => (heF z).eq_of_nhds, J]
  · rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, heI.deriv_eq]
    have hJ : deriv J 0 = ∫ z, H 0 z ∂Bg.gaussianCoords 0 C := hdJ.self_of_nhds.deriv
    rw [hJ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change H 0 z = iteratedDeriv (1 + 1) (fun t => F t z) 0
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, (heF z).deriv_eq]
    exact ((weighted_derivative_point hdr hds').self_of_nhds z).deriv.symm

end

end SigmaModel.DriftFiniteConditionalAux
