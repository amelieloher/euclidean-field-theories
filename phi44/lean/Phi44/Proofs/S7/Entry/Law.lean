module

public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Entry.Gaussian
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first observation density, using the completed square at paper line 912
and the product of the one-site integrals in line 902. The matrix expansion is
adapted from the archived `Sec06/Leaves/Entry.lean`. -/

open MeasureTheory Matrix
open scoped Matrix ENNReal

namespace Phi44.Proofs.Entry

private theorem gradient_form {L : ℕ} [NeZero L] (s : TorusField L) :
    s ⬝ᵥ (-laplacian L *ᵥ s) = ∑ x, ∑ k, torusGrad L s x k ^ 2 := by
  have hdir (a : TorusSite L) :
      ∑ x, s x * (2 * s x - s (x + a) - s (x - a)) = ∑ x, (s (x + a) - s x) ^ 2 := by
    have hsq : ∑ x, s (x + a) ^ 2 = ∑ x, s x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => s x ^ 2)
    have hcross : ∑ x, s x * s (x - a) = ∑ x, s x * s (x + a) := by
      calc
        _ = ∑ x, s (x + a) * s (x + a - a) :=
          (Equiv.sum_comp (Equiv.addRight a) (fun x => s x * s (x - a))).symm
        _ = _ := by simp only [add_sub_cancel_right, mul_comm (s (_ + a))]
    have h₁ (x : TorusSite L) : s x * (2 * s x - s (x + a) - s (x - a)) =
        2 * s x ^ 2 - s x * s (x + a) - s x * s (x - a) := by ring
    have h₂ (x : TorusSite L) :
        (s (x + a) - s x) ^ 2 = s (x + a) ^ 2 + s x ^ 2 - 2 * (s x * s (x + a)) := by ring
    simp_rw [h₁, h₂, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross]
    ring
  simp only [dotProduct, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply, torusGrad]
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x k => (s (x + unitSite k) - s x) ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hdir]
  exact Finset.sum_congr rfl fun x _ => by ring

private noncomputable def siteExponent (mass g u s : ℝ) : ℝ :=
  -32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4

private noncomputable def entryQuadratic (L : ℕ) [NeZero L] (u : TorusField L) : ℝ :=
  (1 / 2) * u ⬝ᵥ ((-laplacian L * (smoothing L)⁻¹) *ᵥ u)

private theorem completed_square (L : ℕ) [NeZero L] (mass g : ℝ) (s u : TorusField L) :
    -gibbsEnergy L mass g s - (u - smoothing L *ᵥ s) ⬝ᵥ
      (((64 : ℝ)⁻¹ • smoothing L)⁻¹ *ᵥ (u - smoothing L *ᵥ s)) / 2 =
      -entryQuadratic L u + ∑ x, siteExponent mass g (u x) (s x) := by
  let S := smoothing L
  let A := -laplacian L
  let C := (64 : ℝ)⁻¹ • S
  change -gibbsEnergy L mass g s - (u - S *ᵥ s) ⬝ᵥ (C⁻¹ *ᵥ (u - S *ᵥ s)) / 2 = _
  have hS : S.PosDef := (referenceMatricesPosDef L).1
  have hSu := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hA : A + (64 : ℝ) • S = (64 : ℝ) • 1 := by
    dsimp only [A, S, smoothing]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (by norm_num : (64 : ℝ) ≠ 0), one_smul]
    abel
  let i64 : Invertible ((64 : ℝ)⁻¹) := invertibleOfNonzero (by norm_num)
  have hc : C⁻¹ = (64 : ℝ) • S⁻¹ := by
    change ((64 : ℝ)⁻¹ • S)⁻¹ = _
    let := i64
    rw [Matrix.inv_smul _ _ hSu, invOf_eq_inv, inv_inv]
  have hright : C⁻¹ * S = (64 : ℝ) • 1 := by
    rw [hc, Matrix.smul_mul, nonsing_inv_mul _ hSu]
  have hleft : S * C⁻¹ = (64 : ℝ) • 1 := by
    rw [hc, Matrix.mul_smul, mul_nonsing_inv _ hSu]
  have hsplit : A * S⁻¹ + (64 : ℝ) • 1 = C⁻¹ := by
    have hh := congrArg (fun M => M * S⁻¹) hA
    rw [hc]
    simpa only [add_mul, Matrix.smul_mul, mul_nonsing_inv _ hSu, Matrix.one_mul] using hh
  have hsym : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hmove (v : TorusField L) : (S *ᵥ s) ⬝ᵥ v = s ⬝ᵥ (S *ᵥ v) := by
    rw [← dotProduct_transpose_mulVec, hsym, dotProduct_comm v]
  have hx : s ⬝ᵥ (A *ᵥ s) + 64 * (s ⬝ᵥ (S *ᵥ s)) = 64 * (s ⬝ᵥ s) := by
    have hh := congrArg (fun M => s ⬝ᵥ (M *ᵥ s)) hA
    simpa only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] using hh
  have hy : u ⬝ᵥ (C⁻¹ *ᵥ u) = u ⬝ᵥ ((A * S⁻¹) *ᵥ u) + 64 * (u ⬝ᵥ u) := by
    rw [← hsplit, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hsq : ∑ x, (s x - u x) ^ 2 = (s ⬝ᵥ s) - (s ⬝ᵥ u) - (u ⬝ᵥ s) + (u ⬝ᵥ u) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he : s ⬝ᵥ (A *ᵥ s) + (u - S *ᵥ s) ⬝ᵥ (C⁻¹ *ᵥ (u - S *ᵥ s)) =
      u ⬝ᵥ ((A * S⁻¹) *ᵥ u) + 64 * ∑ x, (s x - u x) ^ 2 := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hmove, mulVec_mulVec, hleft, hright,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hy, hsq]
    linarith only [hx]
  change s ⬝ᵥ (-laplacian L *ᵥ s) + _ = _ at he
  rw [gradient_form] at he
  simp only [gibbsEnergy, entryQuadratic, siteExponent, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [he]

private theorem shear_preserving {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E] (μ : Measure E) [SFinite μ] [Measure.IsAddLeftInvariant μ]
    (T : E → E) (hT : Measurable T) :
    MeasurePreserving (fun p : E × E => (p.1, T p.1 + p.2)) (μ.prod μ) (μ.prod μ) := by
  let e (p : E × E) := (p.1, T p.1 + p.2)
  have hm : Measurable e := measurable_fst.prodMk ((hT.comp measurable_fst).add measurable_snd)
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm]
  change (∫⁻ p, (f ∘ e) p ∂(μ.prod μ)) = _
  rw [lintegral_prod _ (hf.comp hm).aemeasurable, lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun x => lintegral_add_left_eq_self (μ := μ) (f := fun y => f (x, y)) (T x)

public theorem firstObservation_marginal (h1 : FirstObservationPosterior.Stmt)
    (h2 : FirstObservationPosterior.site.Stmt) (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g) :
    Integrable (fun φ => Real.exp (-firstEnergy L mass g φ)) ∧
      firstObservationLaw L mass g = (volume : Measure (TorusField L)).tilted
        (fun φ => -firstEnergy L mass g φ) := by
  classical
  let E := TorusField L
  let μ : Measure E := volume
  let S := smoothing L
  let T (s : E) := S *ᵥ s
  let C := (64 : ℝ)⁻¹ • S
  have hC : C.PosDef := (referenceMatricesPosDef L).1.smul (by norm_num)
  obtain ⟨c, hc, hnoise⟩ := gaussian_density hC
  change noiseLaw L = μ.withDensity (fun x => ENNReal.ofReal
    (c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2))) at hnoise
  have hgibbs := (h1 L mass g hg).1
  let Z := ∫ s : E, Real.exp (-gibbsEnergy L mass g s)
  have hZ : 0 < Z := integral_exp_pos hgibbs
  let a := c / Z
  have ha : 0 < a := div_pos hc hZ
  let F (s u : E) := Real.exp (-entryQuadratic L u) *
    ∏ x, Real.exp (siteExponent mass g (u x) (s x))
  have hF : Measurable (fun p : E × E => F p.1 p.2) := by
    dsimp only [F, entryQuadratic, dotProduct, mulVec, siteExponent]
    fun_prop
  let dens (p : E × E) := ENNReal.ofReal (a * F p.1 p.2)
  have hdens : Measurable dens := (hF.const_mul a).ennreal_ofReal
  let shear (p : E × E) := (p.1, T p.1 + p.2)
  have hT : Measurable T := by dsimp only [T, mulVec, dotProduct]; fun_prop
  have hshear : MeasurePreserving shear (μ.prod μ) (μ.prod μ) := shear_preserving μ T hT
  have hjoint :
      (torusGibbs L mass g).prod (noiseLaw L) =
        (μ.prod μ).withDensity (dens ∘ shear) := by
    rw [hnoise, torusGibbs, Measure.tilted, prod_withDensity]
    · congr 1
      funext p
      rw [← ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal
          (Real.exp (-gibbsEnergy L mass g p.1) / Z *
            (c * Real.exp (-(p.2 ⬝ᵥ (C⁻¹ *ᵥ p.2)) / 2))) =
        ENNReal.ofReal (a * F p.1 (T p.1 + p.2))
      congr 1
      have hh := completed_square L mass g p.1 (T p.1 + p.2)
      change -gibbsEnergy L mass g p.1 -
          (T p.1 + p.2 - T p.1) ⬝ᵥ (C⁻¹ *ᵥ (T p.1 + p.2 - T p.1)) / 2 = _ at hh
      rw [add_sub_cancel_left] at hh
      unfold F a
      rw [← Real.exp_sum, ← Real.exp_add, ← hh, sub_eq_add_neg, Real.exp_add]
      ring_nf
    · unfold gibbsEnergy torusGrad
      fun_prop
    · unfold dotProduct mulVec
      fun_prop
  have hshearD : ((μ.prod μ).withDensity (dens ∘ shear)).map shear =
      (μ.prod μ).withDensity dens := by
    ext s hs
    rw [Measure.map_apply hshear.measurable hs, withDensity_apply _ (hshear.measurable hs),
      withDensity_apply _ hs]
    change (∫⁻ p in shear ⁻¹' s, dens (shear p) ∂(μ.prod μ)) = _
    rw [← setLIntegral_map hs hdens hshear.measurable, hshear.map_eq]
  have hobs : firstObservationLaw L mass g =
      ((μ.prod μ).withDensity dens).map Prod.snd := by
    unfold firstObservationLaw
    rw [hjoint, ← hshearD, Measure.map_map measurable_snd hshear.measurable]
    rfl
  have hsite (u : ℝ) : Integrable (fun s => Real.exp (siteExponent mass g u s)) :=
    (h2.1 L mass g hg (fun _ => u) (0 : TorusSite L)).1
  have hslice (u : E) : Integrable (fun s => F s u) := by
    exact (Integrable.fintype_prod (f := fun x s => Real.exp (siteExponent mass g (u x) s))
      fun x => hsite (u x)).const_mul _
  have hslice_eq (u : E) : (∫ s, F s u) = Real.exp (-firstEnergy L mass g u) := by
    have hz (v : ℝ) :
        Real.exp (-singleSitePotential mass g v) = ∫ s, Real.exp (siteExponent mass g v s) := by
      rw [singleSitePotential, neg_neg]
      exact Real.exp_log (integral_exp_pos (hsite v))
    unfold F firstEnergy
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun x s => Real.exp (siteExponent mass g (u x) s)), neg_add, Real.exp_add,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    simp_rw [hz]
    rfl
  have hExp : Measurable (fun u => Real.exp (-firstEnergy L mass g u)) := by
    simp_rw [← hslice_eq]
    exact hF.stronglyMeasurable.integral_prod_left'.measurable
  have hobsD : firstObservationLaw L mass g = μ.withDensity
      (fun u => ENNReal.ofReal (a * Real.exp (-firstEnergy L mass g u))) := by
    rw [hobs]
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf measurable_snd]
    change (∫⁻ p, (f ∘ Prod.snd) p ∂(μ.prod μ).withDensity dens) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens (hf.comp measurable_snd),
      lintegral_withDensity_eq_lintegral_mul _ (hExp.const_mul a).ennreal_ofReal hf]
    rw [lintegral_prod_symm _ (hdens.mul (hf.comp measurable_snd)).aemeasurable]
    apply lintegral_congr
    intro u
    simp only [Pi.mul_apply]
    have hm : Measurable (fun x : E => dens (x, u)) :=
      hdens.comp (measurable_id.prodMk measurable_const)
    change (∫⁻ x, dens (x, u) * f u ∂μ) = _
    rw [lintegral_mul_const'' _ hm.aemeasurable]
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal ((hslice u).const_mul a)
      (Filter.Eventually.of_forall fun s => mul_nonneg ha.le
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))),
      integral_const_mul, hslice_eq]
  have hgprob : IsProbabilityMeasure (torusGibbs L mass g) := isProbabilityMeasure_tilted hgibbs
  have hnoiseprob : IsProbabilityMeasure (noiseLaw L) := by
    unfold noiseLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hprob : IsProbabilityMeasure (firstObservationLaw L mass g) := by
    unfold firstObservationLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((hT.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance
  have hu := hprob.measure_univ
  rw [hobsD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  simp_rw [ENNReal.ofReal_mul ha.le] at hu
  rw [lintegral_const_mul'' _ hExp.ennreal_ofReal.aemeasurable] at hu
  have hi : Integrable (fun u => Real.exp (-firstEnergy L mass g u)) := by
    refine ⟨hExp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr ?_⟩
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr ha).ne')] at hu
    exact ENNReal.top_ne_one hu
  have hnorm := integral_exp_pos hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), ← ENNReal.ofReal_mul ha.le] at hu
  have hmul : a * (∫ u, Real.exp (-firstEnergy L mass g u)) = 1 :=
    (ENNReal.ofReal_eq_one.mp hu)
  have he : a = (∫ u, Real.exp (-firstEnergy L mass g u))⁻¹ := by
    rw [← one_div, eq_div_iff hnorm.ne']
    exact hmul
  refine ⟨hi, ?_⟩
  rw [hobsD, Measure.tilted]
  congr 1
  funext u
  rw [he, div_eq_inv_mul]

end Phi44.Proofs.Entry
