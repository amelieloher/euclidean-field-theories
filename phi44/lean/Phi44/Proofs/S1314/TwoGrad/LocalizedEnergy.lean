module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.BlockEnergy
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S1314.TwoGrad.SpatialLocalization
import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Localization for the full one-form energy

The bond identity at (5208) extends to the one-form domain.
The derivatives in field space and the diagonal part of the
Hessian localize exactly.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem hessian_pair_real (A : Matrix (TorusSite L) (TorusSite L) ℝ) (u : TorusSite L → ℂ) :
    (∑ x, ∑ y, conj (u x) * (A x y : ℂ) * u y).re =
      coerciveQ A (fun x => (u x).re) + coerciveQ A (fun x => (u x).im) := by
  simp only [Complex.re_sum, coerciveQ, dotProduct, mulVec, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem hessian_pair_eq (mass g : ℝ) (φ : TorusField L) (u : TorusSite L → ℂ) :
    (∑ x, ∑ y, conj (u x) * (gibbsHessian L mass g φ x y : ℂ) * u y).re =
      (∑ x, ∑ k : Fin 4, ‖u (x + unitSite k) - u x‖ ^ 2) +
      ∑ x, (mass + 3 * g * φ x ^ 2) * ‖u x‖ ^ 2 := by
  let D (x : TorusSite L) := mass + 3 * g * φ x ^ 2
  rw [hessian_pair_real]
  change coerciveQ (-laplacian L + Matrix.diagonal D) _ +
    coerciveQ (-laplacian L + Matrix.diagonal D) _ = _
  simp only [coercive_qadd, coercive_qdiag]
  simp only [coerciveQ, torusEnergy]
  rw [add_add_add_comm]
  congr 1
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [D]
    ring

/-- The pointwise density of the one-form energy. -/
@[expose] public noncomputable def energyAt (mass g : ℝ)
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ) (φ : TorusField L) : ℝ :=
  (∑ x, ∑ y, ‖U x φ y‖ ^ 2) +
    ((∑ x, ∑ k : Fin 4, ‖u φ (x + unitSite k) - u φ x‖ ^ 2) +
      ∑ x, (mass + 3 * g * φ x ^ 2) * ‖u φ x‖ ^ 2)

/-- On the form domain the pointwise energy is integrable. -/
public theorem energyAt_integrable (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : HVecDomain (torusGibbs L mass g) u U) :
    let μ := torusGibbs L mass g
    Integrable (energyAt mass g u U) μ ∧
      (hForm μ mass g u U u U).re = ∫ φ, energyAt mass g u U φ ∂μ := by
  intro μ
  let V (φ : TorusField L) :=
    ∑ x, ∑ y, conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * u φ y
  have hInt : Integrable V μ := by
    obtain ⟨_, hInt, _⟩ := hOne L mass g hg Finset.univ u (fun φ x y => U x φ y)
      (fun _ _ h => (h (Finset.mem_univ _)).elim) (fun x => (hu x).1)
    simpa only [V, gibbsHessian_eq] using hInt
  have hDeriv : Integrable (fun φ => ∑ x, ∑ y, ‖U x φ y‖ ^ 2) μ :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      OneForm.integrableNormSq ((hu x).1.2.1 y)
  have he (φ : TorusField L) : energyAt mass g u U φ =
      (∑ x, ∑ y, ‖U x φ y‖ ^ 2) + (V φ).re := by
    rw [energyAt, hessian_pair_eq mass g φ (u φ)]
  have hRe : Integrable (fun φ => (V φ).re) μ := hInt.re
  rw [funext he]
  refine ⟨hDeriv.add hRe, ?_⟩
  have hb : (∫ φ, V φ ∂μ).re = ∫ φ, (V φ).re ∂μ := (integral_re hInt).symm
  have hG (x) : (l2InnerField μ (U x) (U x)).re = ∑ y, ∫ φ, ‖U x φ y‖ ^ 2 ∂μ := by
    rw [l2InnerField_self_re μ (U x) (hu x).1.2.1]
    exact Finset.sum_congr rfl fun y _ => OneForm.sqNormReal ((hu x).1.2.1 y)
  change ((∑ x, l2InnerField μ (U x) (U x)) + ∫ φ, V φ ∂μ).re = _
  rw [Complex.add_re, Complex.re_sum, hb, integral_add hDeriv hRe,
    integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => OneForm.integrableNormSq ((hu x).1.2.1 y))]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (hG x).trans
    (integral_finsetSum _ (fun y _ => OneForm.integrableNormSq ((hu x).1.2.1 y))).symm

/-- Multiplication by a deterministic profile preserves the form
domain and multiplies each weak derivative by the same weight. -/
public theorem form_domain_spatial_cutoff {μ : Measure (TorusField L)}
    (χ : TorusSite L → ℝ)
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : HVecDomain μ u U) :
    HVecDomain μ (fun φ x => (χ x : ℂ) * u φ x) (fun x φ y => (χ x : ℂ) * U x φ y) := by
  intro x
  refine ⟨?_, ?_⟩
  · simpa only [zero_mul, add_zero] using weakGrad_lincomb (hu x).1 (hu x).1 (χ x : ℂ) 0
  · simpa only [mul_left_comm] using (hu x).2.const_mul (χ x : ℂ)

/-- Summing the localized energies yields the bound at (5208) for
any partition whose squared sum and bond variation obey the stated
deterministic bounds. -/
public theorem localized_form_bound (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {ι : Type*} [Fintype ι] (χ : ι → TorusSite L → ℝ) (A K : ℝ)
    (hχ : ∀ x, ∑ i, χ i x ^ 2 = A)
    (hK : ∀ x (k : Fin 4), ∑ i, (χ i (x + unitSite k) - χ i x) ^ 2 ≤ K)
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain (torusGibbs L mass g) u U) :
    let μ := torusGibbs L mass g
    let u' (i : ι) (φ : TorusField L) (x : TorusSite L) := (χ i x : ℂ) * u φ x
    let U' (i : ι) (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := (χ i x : ℂ) * U x φ y
    (∑ i, (hForm μ mass g (u' i) (U' i) (u' i) (U' i)).re) ≤
      A * (hForm μ mass g u U u U).re + 4 * K * (sqNormField μ u).toReal := by
  intro μ u' U'
  have hu' (i : ι) : HVecDomain μ (u' i) (U' i) := form_domain_spatial_cutoff (χ i) hu
  obtain ⟨hi, he⟩ := energyAt_integrable hOne mass g hg hu
  have hi' (i : ι) : Integrable (energyAt mass g (u' i) (U' i)) μ :=
    (energyAt_integrable hOne mass g hg (hu' i)).1
  have he' (i : ι) : (hForm μ mass g (u' i) (U' i) (u' i) (U' i)).re =
      ∫ φ, energyAt mass g (u' i) (U' i) φ ∂μ :=
    (energyAt_integrable hOne mass g hg (hu' i)).2
  have hsq : Integrable (fun φ => ∑ x, ‖u φ x‖ ^ 2) μ :=
    integrable_finsetSum _ fun x _ => OneForm.integrableNormSq (hu x).1.1
  have hD (φ : TorusField L) : (∑ i, ∑ x, ∑ y, ‖U' i x φ y‖ ^ 2) =
      A * ∑ x, ∑ y, ‖U x φ y‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [U', norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_mul, hχ]
  have hbound (φ : TorusField L) :
      (∑ i, energyAt mass g (u' i) (U' i) φ) ≤
        A * energyAt mass g u U φ + 4 * K * ∑ x, ‖u φ x‖ ^ 2 := by
    unfold energyAt
    rw [Finset.sum_add_distrib, hD]
    have h := localize_spatial_energy χ (u φ) (fun x => mass + 3 * g * φ x ^ 2) A K hχ hK
    change (∑ i, ((∑ x, ∑ k : Fin 4, ‖u' i φ (x + unitSite k) - u' i φ x‖ ^ 2) +
      ∑ x, (mass + 3 * g * φ x ^ 2) * ‖u' i φ x‖ ^ 2)) ≤ _ at h
    linarith only [h]
  have hL := integral_normsq_field (μ := μ) (v := u) (fun i => (hu i).1.1)
  have he'' : (∑ i, (hForm μ mass g (u' i) (U' i) (u' i) (U' i)).re) =
      ∫ φ, ∑ i, energyAt mass g (u' i) (U' i) φ ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hi' i)]
    exact Finset.sum_congr rfl fun i _ => he' i
  rw [he'', he, ← hL]
  calc
    _ ≤ ∫ φ, (A * energyAt mass g u U φ + (4 * K) * (∑ x, ‖u φ x‖ ^ 2)) ∂μ :=
      integral_mono (integrable_finsetSum _ fun i _ => hi' i) ((hi.const_mul A).add (hsq.const_mul _)) hbound
    _ = _ := by
      rw [integral_add (hi.const_mul A) (hsq.const_mul (4 * K)), integral_const_mul, integral_const_mul]

end Phi44.Proofs.TwoGrad
