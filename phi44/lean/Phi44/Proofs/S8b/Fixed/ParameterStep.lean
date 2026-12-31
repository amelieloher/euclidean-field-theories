module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bare-mass derivatives of one step

The two identities in `p.fixed`, line 2413, hold on an open interval
under the local domination required for differentiation of the tilted
mean. The normalizer and the moments in the identities are integrable.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs.Fixed

/-- Differentiate the normalized step twice, with the domination hypothesis of
the parameter-dependent tilted mean written for the step potential. -/
public theorem rgStep_mass_derivatives
    {b N : ℕ} [NeZero b] [NeZero N] {U : Set ℝ}
    (hU : IsOpen U) (hcU : Convex ℝ U)
    (hmean : TiltedMean.hasDerivWithinAt_family.Stmt)
    {H H₁ H₂ : ℝ → TorusField (b * N) → ℝ}
    (hd₁ : ∀ φ l, l ∈ U → HasDerivAt (fun u => H u φ) (H₁ l φ) l)
    (hd₂ : ∀ φ l, l ∈ U → HasDerivAt (fun u => H₁ u φ) (H₂ l φ) l)
    (hm₀ : ∀ l, Measurable (H l)) (hm₁ : ∀ l, Measurable (H₁ l))
    (hm₂ : ∀ l, Measurable (H₂ l))
    (ψ : TorusField N)
    (hdom : ∀ l ∈ U, ∃ ε > 0, ∃ G : TorusField (b * N) → ℝ, Integrable G ∧
      ∀ u ∈ U, |u - l| < ε → ∀ φ,
      Real.exp (-conditionalPotential b (H u) ψ φ) *
        ((1 + |H₁ u φ|) * (1 + |H₁ u φ|) + |H₂ u φ|) ≤ G φ)
    {l : ℝ} (hl : l ∈ U) :
    HasDerivAt (fun u => rgStep b N (H u) ψ) (∫ φ, H₁ l φ ∂conditionalLaw b (H l) ψ) l ∧
    HasDerivAt (deriv fun u => rgStep b N (H u) ψ)
      ((∫ φ, H₂ l φ ∂conditionalLaw b (H l) ψ) -
        jointCumulant (conditionalLaw b (H l) ψ) (![H₁ l, H₁ l])) l := by
  let V (u : ℝ) := conditionalPotential b (H u) ψ
  let Z (u : ℝ) := ∫ φ, Real.exp (-V u φ)
  let W (u : ℝ) := fun φ => Real.exp (-V u φ)
  let D (u : ℝ) := fun φ => -(H₁ u φ) * W u φ
  have hmV (u : ℝ) : Measurable (V u) := by
    unfold V conditionalPotential Matrix.mulVec dotProduct
    fun_prop (discharger := assumption)
  have hdV (φ : TorusField (b * N)) (u : ℝ) (hu : u ∈ U) :
      HasDerivAt (fun v => V v φ) (H₁ u φ) u :=
    (hd₁ φ u hu).add_const _
  have hx (u : ℝ) (hu : u ∈ U) :=
    hmean (TorusField (b * N)) volume V H₁ H₁ H₂ U u
      (by
        intro he
        have hn := isOpen_univ.measure_ne_zero (μ := (volume : Measure (TorusField (b * N)))) Set.univ_nonempty
        exact hn (by rw [he]; simp)) hcU hu hmV hm₁ hm₁ hm₂
      (fun φ v hv => (hdV φ v hv).hasDerivWithinAt)
      (fun φ v hv => (hd₂ φ v hv).hasDerivWithinAt) (hdom u hu)
  have hWL (u : ℝ) (hu : u ∈ U) : Integrable (W u) ∧ 0 < Z u :=
    (hx u hu).2.1
  have hfirst (u : ℝ) (hu : u ∈ U) :
      HasDerivAt (fun v => rgStep b N (H v) ψ)
        (∫ φ, H₁ u φ ∂conditionalLaw b (H u) ψ) u := by
    obtain ⟨ε, hε, G, hG, hbound⟩ := hdom u hu
    have hball : U ∩ Metric.ball u ε ∈ 𝓝 u :=
      inter_mem (hU.mem_nhds hu) (Metric.ball_mem_nhds _ hε)
    have hDm : AEStronglyMeasurable (D u) :=
      ((hm₁ u).neg.mul (hmV u).neg.exp).aestronglyMeasurable
    have hdW (φ : TorusField (b * N)) (v : ℝ) (hv : v ∈ U) :
        HasDerivAt (fun s => W s φ) (D v φ) v := by
      simpa only [W, D, mul_comm, Pi.neg_apply] using (hdV φ v hv).neg.exp
    have hdBound (φ : TorusField (b * N)) (v : ℝ) (hv : v ∈ U ∩ Metric.ball u ε) :
        ‖D v φ‖ ≤ G φ := by
      have hh := hbound v hv.1 (by simpa only [Metric.mem_ball, Real.dist_eq] using hv.2) φ
      simp only [D, Real.norm_eq_abs, abs_mul, abs_neg, W, abs_of_nonneg (Real.exp_nonneg _)]
      refine le_trans ?_ hh
      rw [mul_comm |H₁ v φ|]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg |H₁ v φ|, abs_nonneg (H₁ v φ), abs_nonneg (H₂ v φ)])
        (Real.exp_nonneg _)
    have hDerZ : HasDerivAt Z (∫ φ, D u φ) u :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
        (Eventually.of_forall fun v => (hmV v).neg.exp.aestronglyMeasurable) (hWL u hu).1 hDm
        (ae_of_all _ hdBound) hG (ae_of_all _ fun φ v hv => hdW φ v hv.1)).2
    have hr : (fun v => rgStep b N (H v) ψ) = (fun v => -Real.log (Z v)) := by
      funext v
      unfold rgStep Z V conditionalPotential
      simp only [neg_add_rev, add_comm, sub_eq_add_neg]
    have hValue : (∫ φ, H₁ u φ ∂conditionalLaw b (H u) ψ) = -(∫ φ, D u φ) / Z u := by
      rw [conditionalLaw, gibbsLaw, integral_tilted, ← integral_neg, ← integral_div]
      apply integral_congr_ae
      filter_upwards with φ
      change W u φ / Z u * H₁ u φ = -(D u φ) / Z u
      unfold D
      ring
    rw [hr, hValue, neg_div]
    exact (hDerZ.log (hWL u hu).2.ne').neg
  have hEq : (deriv fun u => rgStep b N (H u) ψ) =ᶠ[𝓝 l]
      (fun u => ∫ φ, H₁ u φ ∂conditionalLaw b (H u) ψ) :=
    Filter.mem_of_superset (hU.mem_nhds hl) fun u hu => (hfirst u hu).deriv
  have hSecond := (hx l hl).2.2.2.2.hasDerivAt (hU.mem_nhds hl)
  exact ⟨hfirst l hl, hSecond.congr_of_eventuallyEq hEq⟩

/-- A common quadratic lower bound and exponential bounds on the bare-mass
derivatives give the domination used in the one-step differentiation. -/
public theorem parameter_majorant_of_quadratic {X : Type*} [Fintype X]
    {U : Set ℝ} {V H₁ H₂ : ℝ → (X → ℝ) → ℝ} {c C A K : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hV : ∀ u ∈ U, ∀ φ, c * (∑ x, φ x ^ 2) - C ≤ V u φ)
    (h₁ : ∀ u ∈ U, ∀ φ, |H₁ u φ| ≤ K * Real.exp (A * ‖φ‖))
    (h₂ : ∀ u ∈ U, ∀ φ, |H₂ u φ| ≤ K * Real.exp (A * ‖φ‖)) :
    ∃ G : (X → ℝ) → ℝ, Integrable G ∧ ∀ u ∈ U, ∀ φ,
      Real.exp (-V u φ) * ((1 + |H₁ u φ|) * (1 + |H₁ u φ|) + |H₂ u φ|) ≤ G φ := by
  let L : ℝ := (1 + K) ^ 2 + K
  let G (φ : X → ℝ) := (L * Real.exp (C + 2 * A ^ 2 / c)) *
    Real.exp (-(c / 2) * ∑ x, φ x ^ 2)
  have hi : Integrable (fun φ : X → ℝ => ∏ x, Real.exp (-(c / 2) * φ x ^ 2)) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by positivity))
  have hiG : Integrable G := by
    simpa only [G, ← Real.exp_sum, ← Finset.mul_sum] using
      hi.const_mul (L * Real.exp (C + 2 * A ^ 2 / c))
  refine ⟨G, hiG, fun u hu φ => ?_⟩
  let E := Real.exp (A * ‖φ‖)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hA (norm_nonneg _))
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hfirst : 1 + |H₁ u φ| ≤ (1 + K) * E := by
    rw [add_mul, one_mul]
    exact add_le_add hE (h₁ u hu φ)
  have hsecond : |H₂ u φ| ≤ K * E ^ 2 :=
    (h₂ u hu φ).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hE (by decide)) hK)
  have hgrowth : (1 + |H₁ u φ|) * (1 + |H₁ u φ|) + |H₂ u φ| ≤ L * E ^ 2 := by
    calc
      _ ≤ ((1 + K) * E) * ((1 + K) * E) + K * E ^ 2 :=
        add_le_add (mul_le_mul hfirst hfirst (by positivity)
          (mul_nonneg (by positivity) hE₀)) hsecond
      _ = _ := by unfold L; ring
  have hnorm : ‖φ‖ ^ 2 ≤ ∑ x, φ x ^ 2 := by
    have hpos : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h : ‖φ‖ ≤ √(∑ x, φ x ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro x
      rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hpos, sq_abs]
      exact Finset.single_le_sum (f := fun x => φ x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hpos)
  have hcomplete : 2 * A * ‖φ‖ ≤ (c / 2) * ‖φ‖ ^ 2 + 2 * A ^ 2 / c := by
    have bound : 2 * A * ‖φ‖ - (c / 2) * ‖φ‖ ^ 2 ≤ 2 * A ^ 2 / c := by
      apply (le_div_iff₀ hc).2
      nlinarith only [sq_nonneg (c * ‖φ‖ - 2 * A)]
    linarith only [bound]
  have hexp : -V u φ + 2 * (A * ‖φ‖) ≤ C + 2 * A ^ 2 / c - (c / 2) * ∑ x, φ x ^ 2 := by
    linarith only [hV u hu φ, hcomplete, mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ c / 2)]
  calc
    _ ≤ Real.exp (-V u φ) * (L * E ^ 2) :=
      mul_le_mul_of_nonneg_left hgrowth (Real.exp_nonneg _)
    _ = L * Real.exp (-V u φ + 2 * (A * ‖φ‖)) := by
      rw [Real.exp_add, two_mul, Real.exp_add, pow_two]
      unfold E
      ring
    _ ≤ G φ := by
      unfold G
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hexp]))
        (by unfold L; positivity)

end Phi44.Proofs.Fixed
