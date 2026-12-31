module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.CorrectorColumns
import Phi44.Proofs.S1314.TwoGrad.RareEventShift

/-!
# The response increment on a rare event

The column representation in line 5266 transfers the weighted
moment estimates of Lemma 14.3(i) to the response increment.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem sq_linear_combination_le (a b u v : ℂ) {A : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
    ‖a * u - b * v‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2) * (‖u‖ₑ ^ 2 + ‖v‖ₑ ^ 2) := by
  have h₀ : 0 ≤ A := (norm_nonneg _).trans ha
  have h : ‖a * u - b * v‖ ≤ A * (‖u‖ + ‖v‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hs : ‖a * u - b * v‖ ^ 2 ≤ (2 * A ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg A) (sq_nonneg (‖u‖ - ‖v‖))]
  have hh := ENNReal.ofReal_le_ofReal hs
  rwa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm] at hh

/-- A weighted region integral of a linear combination of columns
is bounded by the sum of their weighted region integrals. -/
public theorem rare_column_combination_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := gibbsLaw (C.H j)
    let K := C.spinsLawGiven j hj
    ∀ (E : Set (TorusField (C.side j))) (w : TorusSite (C.side 0) → ℝ≥0∞)
      (G N₁ N₂ : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      (∀ x, MemLp (fun φ => N₁ φ x) 2 μ) → (∀ x, MemLp (fun φ => N₂ φ x) 2 μ) →
      ∀ (a b' : ℂ) (A : ℝ), ‖a‖ ≤ A → ‖b'‖ ≤ A →
      (∀ x, ∀ᵐ φ ∂μ, G φ x = a * N₁ φ x - b' * N₂ φ x) →
      (∫⁻ ψ in E, ∫⁻ φ, ∑ x, w x * ‖G φ x‖ₑ ^ 2 ∂K ψ ∂ν) ≤
        ENNReal.ofReal (2 * A ^ 2) *
          ((∫⁻ ψ in E, ∫⁻ φ, ∑ x, w x * ‖N₁ φ x‖ₑ ^ 2 ∂K ψ ∂ν) +
           (∫⁻ ψ in E, ∫⁻ φ, ∑ x, w x * ‖N₂ φ x‖ₑ ^ 2 ∂K ψ ∂ν)) := by
  intro C μ ν K E w G N₁ N₂ hN₁ hN₂ a b' A ha hb hG
  let S (N : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ) (φ : TorusField (C.side 0)) :=
    ∑ x, w x * ‖N φ x‖ₑ ^ 2
  let s := ENNReal.ofReal (2 * A ^ 2)
  obtain ⟨hm, hbnd⟩ := spinsLawGiven_marginal hD hCons b Q M mass g hg j hj
  change Measurable K at hm
  change ν.bind K = μ at hbnd
  have hAe : ∀ᵐ ψ ∂ν, ∀ᵐ φ ∂K ψ, ∀ x, G φ x = a * N₁ φ x - b' * N₂ φ x := by
    apply Measure.ae_ae_of_ae_bind hm.aemeasurable
    rw [hbnd]
    exact ae_all_iff.mpr hG
  have hSm (N : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (hN : ∀ x, MemLp (fun φ => N φ x) 2 μ) :
      AEMeasurable (S N) (ν.bind K) := by
    rw [hbnd]
    have hMeas (x) : AEMeasurable (fun φ => w x * ‖N φ x‖ₑ ^ 2) μ :=
      (((hN x).aestronglyMeasurable.aemeasurable.enorm).pow_const _).const_mul _
    dsimp only [S]
    fun_prop
  have hSm₁ := hSm N₁ hN₁
  have hSm₂ := hSm N₂ hN₂
  have hloc : ∀ᵐ ψ ∂ν, (∫⁻ φ, S G φ ∂K ψ) ≤
      s * ((∫⁻ φ, S N₁ φ ∂K ψ) + ∫⁻ φ, S N₂ φ ∂K ψ) := by
    filter_upwards [hAe, hm.aemeasurable.ae_of_bind hSm₁, hm.aemeasurable.ae_of_bind hSm₂] with ψ hh hm₁ hm₂
    have hpoint : ∀ᵐ φ ∂K ψ, S G φ ≤ s * (S N₁ φ + S N₂ φ) := hh.mono fun φ hφ => by
      simp only [S, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [hφ, ← mul_add, mul_left_comm s]
      gcongr
      exact sq_linear_combination_le _ _ _ _ ha hb
    have hMeas : AEMeasurable (fun x => S N₁ x + S N₂ x) (K ψ) := hm₁.add hm₂
    exact (lintegral_mono_ae hpoint).trans_eq (by
      rw [lintegral_const_mul'' _ hMeas, lintegral_add_left' hm₁])
  have hK₁ : AEMeasurable (fun ψ => ∫⁻ φ, S N₁ φ ∂K ψ) ν :=
    (Measure.aemeasurable_lintegral hSm₁).comp_aemeasurable hm.aemeasurable
  have hK₂ : AEMeasurable (fun ψ => ∫⁻ φ, S N₂ φ ∂K ψ) ν :=
    (Measure.aemeasurable_lintegral hSm₂).comp_aemeasurable hm.aemeasurable
  change (∫⁻ ψ in E, ∫⁻ φ, S G φ ∂K ψ ∂ν) ≤ s * _
  refine (lintegral_mono_ae (ae_restrict_of_ae hloc)).trans_eq ?_
  have hK' : AEMeasurable (fun ψ => (∫⁻ φ, S N₁ φ ∂K ψ) + ∫⁻ φ, S N₂ φ ∂K ψ) (ν.restrict E) :=
    hK₁.restrict.add hK₂.restrict
  rw [lintegral_const_mul'' _ hK', lintegral_add_left' hK₁.restrict]

end Phi44.Proofs.TwoGrad
