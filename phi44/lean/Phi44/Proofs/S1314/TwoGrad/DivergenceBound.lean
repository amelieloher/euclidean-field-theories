module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.WeakAdjoint
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# The divergence in the corrector energy

The divergence in lines 5296–5305 is in (L²). Its pairing is
the adjoint of the weak gradient, and its squared norm is
controlled by the one-form energy.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (h : Integrable f μ) : Integrable (fun x => conj (f x)) μ := by
  refine ⟨(RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable h.1, ?_⟩
  simpa only [hasFiniteIntegral_iff_enorm, RCLike.enorm_conj] using h.2

public theorem weakGrad_conj {X : Type*} [Fintype X] [DecidableEq X]
    {μ : Measure (X → ℝ)} {u : (X → ℝ) → ℂ} {U : (X → ℝ) → X → ℂ}
    (hu : IsWeakGrad μ u U) :
    IsWeakGrad μ (fun x => conj (u x)) (fun x i => conj (U x i)) := by
  refine ⟨hu.1.star, fun x => (hu.2.1 x).star, ?_⟩
  intro ψ hs hc i
  obtain ⟨hi, hj, he⟩ := hu.2.2 ψ hs hc i
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_mul, Complex.conj_ofReal] using integrable_conj hi
  · simpa only [map_mul, Complex.conj_ofReal] using integrable_conj hj
  · simpa only [← integral_conj, map_mul, Complex.conj_ofReal, map_neg] using
      congrArg (conj : ℂ → ℂ) he

/-- The (L^2) divergence of a spin vector field, with the sign
convention of the adjoint `∂*`. -/
public noncomputable def spinDivergence (mass g : ℝ) (u : TorusField L → TorusSite L → ℂ)
    (U : TorusSite L → TorusField L → TorusSite L → ℂ) (φ : TorusField L) : ℂ :=
  ∑ x, (-U x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x)

private theorem div_column_memLp (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => u φ i) (U i)) :
    ∀ x, MemLp (fun φ => (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x)
      2 (torusGibbs L mass g) :=
  (hOne L mass g hg Finset.univ u (fun φ x y => U x φ y)
    (fun _ _ h => (h (Finset.mem_univ _)).elim) hu).1

/-- The identity used at line 5304, including the square-integrability
of the divergence. -/
public theorem spinDivergence_pairing (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (hD : HasGibbsDensity (gibbsEnergy L mass g))
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => u φ i) (U i)) :
    let μ := torusGibbs L mass g
    MemLp (spinDivergence mass g u U) 2 μ ∧
      ∀ (f : TorusField L → ℂ) (F : TorusField L → TorusSite L → ℂ),
        IsWeakGrad μ f F → l2InnerField μ u F = l2Inner μ (spinDivergence mass g u U) f := by
  let μ := torusGibbs L mass g
  let D (x : TorusSite L) (φ : TorusField L) :=
    -U x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x
  have hd := div_column_memLp hOne mass g hg hu
  have hDₓ (x) : MemLp (D x) 2 μ := ((hu x).2.1 x).neg.add (hd x)
  refine ⟨memLp_finsetSum _ (fun x _ => hDₓ x), ?_⟩
  intro f F hf
  unfold l2InnerField l2Inner
  change (∫ φ, ∑ x, conj (u φ x) * F φ x ∂μ) =
    ∫ φ, conj (∑ x, D x φ) * f φ ∂μ
  simp only [map_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => OneForm.integrableInner (hu i).1 (hf.2.1 i)),
    integral_finsetSum _ (fun i _ => OneForm.integrableInner (hDₓ i) hf.1)]
  apply Finset.sum_congr rfl
  intro i _
  have hx : MemLp (fun φ => (sitePartial i (gibbsEnergy L mass g) φ : ℂ) * conj (u φ i)) 2 μ := by
    have h := (hd i).star
    change MemLp (fun φ => conj ((sitePartial i (gibbsEnergy L mass g) φ : ℂ) * u φ i)) 2 μ at h
    simpa only [map_mul, Complex.conj_ofReal] using h
  have he := weak_adjoint (smoothGibbsEnergy mass g) hD (weakGrad_conj (hu i)) i hx hf
  change (∫ φ, conj (u φ i) * F φ i ∂μ) =
    ∫ φ, (-conj (U i φ i) + (sitePartial i (gibbsEnergy L mass g) φ : ℂ) * conj (u φ i)) * f φ ∂μ at he
  simpa only [D, map_add, map_neg, map_mul, Complex.conj_ofReal] using he

/-- The divergence bound used to pass from the energy to the
first term of (5219). -/
public theorem spinDivergence_sqNorm_le (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain (torusGibbs L mass g) u U) :
    (sqNorm (torusGibbs L mass g) (spinDivergence mass g u U)).toReal ≤
      (hForm (torusGibbs L mass g) mass g u U u U).re := by
  let μ := torusGibbs L mass g
  obtain ⟨_, hInt, hId⟩ := hOne L mass g hg Finset.univ u (fun φ x y => U x φ y)
    (fun _ _ h => (h (Finset.mem_univ _)).elim) (fun i => (hu i).1)
  have hG (i : TorusSite L) : (l2InnerField μ (U i) (U i)).re =
      ∑ j, (∫⁻ φ, ‖U i φ j‖ₑ ^ 2 ∂μ).toReal :=
    l2InnerField_self_re μ (U i) (hu i).1.2.1
  change (sqNorm μ (spinDivergence mass g u U)).toReal ≤ (hForm μ mass g u U u U).re
  unfold hForm
  rw [Complex.add_re, Complex.re_sum]
  simp_rw [hG, gibbsHessian_eq]
  let v (φ : TorusField L) :=
    ∑ x, ∑ y, conj (u φ x) * (hessian (gibbsEnergy L mass g) φ x y : ℂ) * u φ y
  have he : (∫ φ, v φ ∂μ).re = ∫ φ, (v φ).re ∂μ := (integral_re hInt).symm
  change (sqNorm μ (spinDivergence mass g u U)).toReal ≤
    (∑ x, ∑ j, (∫⁻ φ, ‖U x φ j‖ₑ ^ 2 ∂μ).toReal) + (∫ φ, v φ ∂μ).re
  rw [he]
  unfold spinDivergence
  linarith only [hId, show 0 ≤ (1 / 2 : ℝ) * ∑ x : TorusSite L, ∑ y : TorusSite L,
    (∫⁻ φ, ‖U x φ y - U y φ x‖ₑ ^ 2 ∂μ).toReal by positivity]

end Phi44.Proofs.TwoGrad
