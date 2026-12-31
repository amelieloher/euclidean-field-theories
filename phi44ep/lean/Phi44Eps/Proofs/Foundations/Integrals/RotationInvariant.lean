module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measures on `ℝ³` that are invariant under rotations

Background for A1 (`Phi44Eps.HomogeneousMeasure.Stmt`, paper line 3892). Two measures on `ℝ³` that are finite on balls, invariant under linear isometries and equal on
all closed balls with the centre `0` are equal (`ext_of_closedBall`).

For finite measures `μ`, `ν` let `D` be the difference of the characteristic functions. It is continuous and invariant. For a ball `K` with the centre `0` the function
`Φ(x) = ∫_K e^{i⟨x,t⟩} conj D(t) dt` depends on `|x|` only, so it has the same integral for `μ` and `ν`; by Fubini `∫_K |D|² = ∫ Φ dμ - ∫ Φ dν = 0`. This takes the place of
the Haar measure of the group `O(3)`.
-/

public section

open MeasureTheory Set Metric
open scoped ComplexConjugate RealInnerProductSpace

namespace Phi44Eps.Proofs.RotationInvariant

/-- Linear isometries act transitively on spheres. -/
private theorem exists_isometry {x y : Space} (h : ‖x‖ = ‖y‖) : ∃ U : Space ≃ₗᵢ[ℝ] Space, U x = y :=
  ⟨(Submodule.span ℝ {x - y})ᗮ.reflection, Submodule.reflection_sub h⟩

private theorem preimage_closedBall (U : Space ≃ₗᵢ[ℝ] Space) (r : ℝ) : U ⁻¹' closedBall 0 r = closedBall 0 r := by
  ext x
  simp

/-- The restriction of an invariant measure to a centred ball is invariant. -/
private theorem map_restrict {μ : Measure Space} (hμ : ∀ U : Space ≃ₗᵢ[ℝ] Space, μ.map U = μ) (r : ℝ) (U : Space ≃ₗᵢ[ℝ] Space) :
    (μ.restrict (closedBall 0 r)).map U = μ.restrict (closedBall 0 r) := by
  have h : MeasurePreserving U μ μ := ⟨U.continuous.measurable, hμ U⟩
  have h2 := (h.restrict_preimage (measurableSet_closedBall (x := (0 : Space)) (ε := r))).map_eq
  rwa [preimage_closedBall] at h2

/-- Integration of a function of an invariant measure along an isometry. -/
private theorem integral_comp {μ : Measure Space} (hμ : ∀ U : Space ≃ₗᵢ[ℝ] Space, μ.map U = μ) (U : Space ≃ₗᵢ[ℝ] Space) (f : Space → ℂ) :
    ∫ x, f (U x) ∂μ = ∫ x, f x ∂μ :=
  (⟨U.continuous.measurable, hμ U⟩ : MeasurePreserving U μ μ).integral_comp U.toHomeomorph.measurableEmbedding f

/-- An invariant function has the same integral for two finite measures that agree on centred balls. -/
private theorem integral_eq_of_invariant {μ ν : Measure Space} [IsFiniteMeasure μ] (hb : ∀ r : ℝ, μ (closedBall 0 r) = ν (closedBall 0 r)) {Φ : Space → ℂ}
    (hm : StronglyMeasurable Φ) (hΦ : ∀ (U : Space ≃ₗᵢ[ℝ] Space) (x : Space), Φ (U x) = Φ x) : ∫ x, Φ x ∂μ = ∫ x, Φ x ∂ν := by
  have hn : Measurable fun x : Space => ‖x‖ := measurable_norm
  have hmap : μ.map (fun x : Space => ‖x‖) = ν.map (fun x : Space => ‖x‖) := by
    refine Measure.ext_of_Iic _ _ fun r => ?_
    have e : (fun x : Space => ‖x‖) ⁻¹' Iic r = closedBall 0 r := by
      ext x
      simp
    rw [Measure.map_apply hn measurableSet_Iic, Measure.map_apply hn measurableSet_Iic, e, hb]
  set e : Space := EuclideanSpace.single 0 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  have hg : StronglyMeasurable fun r : ℝ => Φ (r • e) := hm.comp_measurable (by fun_prop)
  have hr : ∀ x : Space, Φ x = Φ (‖x‖ • e) := fun x => by
    obtain ⟨U, hU⟩ := exists_isometry (x := x) (y := ‖x‖ • e) (by rw [norm_smul, norm_norm, hen, mul_one])
    rw [← hU, hΦ]
  calc ∫ x, Φ x ∂μ = ∫ x, Φ (‖x‖ • e) ∂μ := integral_congr_ae (.of_forall hr)
    _ = ∫ r, Φ (r • e) ∂(μ.map fun x : Space => ‖x‖) := (integral_map hn.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ r, Φ (r • e) ∂(ν.map fun x : Space => ‖x‖) := by rw [hmap]
    _ = ∫ x, Φ (‖x‖ • e) ∂ν := integral_map hn.aemeasurable hg.aestronglyMeasurable
    _ = ∫ x, Φ x ∂ν := integral_congr_ae (.of_forall fun x => (hr x).symm)

private theorem charFun_isometry {μ : Measure Space} (hμ : ∀ U : Space ≃ₗᵢ[ℝ] Space, μ.map U = μ) (U : Space ≃ₗᵢ[ℝ] Space) (t : Space) :
    charFun μ (U t) = charFun μ t := by
  rw [charFun_apply, charFun_apply, ← integral_comp hμ U]
  simp only [LinearIsometryEquiv.inner_map_map]

/-- The integral of the characteristic function against a bounded function. -/
private theorem integral_charFun_mul (μ γ : Measure Space) [IsFiniteMeasure μ] [IsFiniteMeasure γ] {ψ : Space → ℂ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ t, ‖ψ t‖ ≤ M) :
    ∫ t, charFun μ t * ψ t ∂γ = ∫ x, ∫ t, Complex.exp (⟪x, t⟫ * Complex.I) * ψ t ∂γ ∂μ := by
  have hc : Continuous (Function.uncurry fun x t : Space => Complex.exp (⟪x, t⟫ * Complex.I) * ψ t) := by
    unfold Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry fun x t : Space => Complex.exp (⟪x, t⟫ * Complex.I) * ψ t) (μ.prod γ) := by
    refine Integrable.of_bound hc.aestronglyMeasurable M (.of_forall fun p => ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hM p.2
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [charFun_apply, integral_mul_const]

/-- **Finite invariant measures that agree on centred balls are equal.** -/
private theorem ext_finite {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ U : Space ≃ₗᵢ[ℝ] Space, μ.map U = μ)
    (hν : ∀ U : Space ≃ₗᵢ[ℝ] Space, ν.map U = ν) (hb : ∀ r : ℝ, μ (closedBall 0 r) = ν (closedBall 0 r)) : μ = ν := by
  refine Measure.ext_of_charFun ?_
  set D : Space → ℂ := fun t => charFun μ t - charFun ν t with hD
  have hDc : Continuous D := continuous_charFun.sub continuous_charFun
  have hψ : Continuous fun t => conj (D t) := Complex.continuous_conj.comp hDc
  have hM : ∀ t, ‖conj (D t)‖ ≤ μ.real univ + ν.real univ := fun t => by
    rw [RCLike.norm_conj]
    exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le t) (norm_charFun_le t))
  have hDU : ∀ (U : Space ≃ₗᵢ[ℝ] Space) (t : Space), D (U t) = D t := fun U t => by
    simp only [hD, charFun_isometry hμ, charFun_isometry hν]
  have key : ∀ R : ℝ, ∀ᵐ t ∂(volume.restrict (closedBall (0 : Space) R)), D t = 0 := fun R => by
    set γ : Measure Space := volume.restrict (closedBall 0 R) with hγ
    have : IsFiniteMeasure γ := ⟨by rw [hγ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hγU : ∀ U : Space ≃ₗᵢ[ℝ] Space, γ.map U = γ := map_restrict (fun U => U.measurePreserving.map_eq) R
    have hΦm : StronglyMeasurable fun x : Space => ∫ t, Complex.exp (⟪x, t⟫ * Complex.I) * conj (D t) ∂γ := by
      refine StronglyMeasurable.integral_prod_right (f := fun x t : Space => Complex.exp (⟪x, t⟫ * Complex.I) * conj (D t)) (Continuous.stronglyMeasurable ?_)
      unfold Function.uncurry
      fun_prop
    have hΦ := integral_eq_of_invariant hb hΦm fun U x => by
      rw [← integral_comp hγU U]
      simp only [LinearIsometryEquiv.inner_map_map, hDU]
    rw [← integral_charFun_mul μ γ hψ hM, ← integral_charFun_mul ν γ hψ hM] at hΦ
    have hint : ∀ (κ : Measure Space) [IsFiniteMeasure κ], Integrable (fun t => charFun κ t * conj (D t)) γ := fun κ _ => by
      refine Integrable.of_bound (continuous_charFun.mul hψ).aestronglyMeasurable (κ.real univ * (μ.real univ + ν.real univ)) (.of_forall fun t => ?_)
      rw [norm_mul]
      exact mul_le_mul (norm_charFun_le t) (hM t) (norm_nonneg _) measureReal_nonneg
    have h0 : ∫ t, ((‖D t‖ ^ 2 : ℝ) : ℂ) ∂γ = 0 := by
      rw [← sub_eq_zero.2 hΦ, ← integral_sub (hint μ) (hint ν)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [← sub_mul]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
    have hi : Integrable (fun t => ‖D t‖ ^ 2) γ := by
      refine Integrable.of_bound (hDc.norm.pow 2).aestronglyMeasurable ((μ.real univ + ν.real univ) ^ 2) (.of_forall fun t => ?_)
      rw [norm_pow, norm_norm, ← RCLike.norm_conj (D t)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM t) 2
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖D t‖) hi).1 h0] with t ht
    simpa using ht
  have hall : ∀ᵐ t ∂(volume : Measure Space), D t = 0 := by
    have hU : ⋃ n : ℕ, closedBall (0 : Space) n = univ := iUnion_closedBall_nat 0
    rw [← Measure.restrict_univ (μ := (volume : Measure Space)), ← hU, ae_restrict_iUnion_iff]
    exact fun n => key n
  have hz : D = fun _ => 0 := (hDc.ae_eq_iff_eq volume continuous_const).1 hall
  exact funext fun t => sub_eq_zero.1 (congrFun hz t)

/-- **Invariant measures that agree on centred balls are equal.** The measures are finite on balls. -/
theorem ext_of_closedBall {μ ν : Measure Space} (hμ : ∀ U : Space ≃ₗᵢ[ℝ] Space, μ.map U = μ) (hν : ∀ U : Space ≃ₗᵢ[ℝ] Space, ν.map U = ν)
    (hfin : ∀ r : ℝ, μ (closedBall 0 r) < ⊤) (hb : ∀ r : ℝ, μ (closedBall 0 r) = ν (closedBall 0 r)) : μ = ν := by
  refine Measure.ext_of_iUnion_eq_univ (iUnion_closedBall_nat (0 : Space)) fun n => ?_
  have : IsFiniteMeasure (μ.restrict (closedBall 0 (n : ℝ))) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin n⟩
  have : IsFiniteMeasure (ν.restrict (closedBall 0 (n : ℝ))) := ⟨by rw [Measure.restrict_apply_univ, ← hb]; exact hfin n⟩
  refine ext_finite (map_restrict hμ n) (map_restrict hν n) fun r => ?_
  have e : closedBall (0 : Space) r ∩ closedBall 0 (n : ℝ) = closedBall 0 (min r n) := by
    ext x
    simp
  rw [Measure.restrict_apply measurableSet_closedBall, Measure.restrict_apply measurableSet_closedBall, e, hb]

end Phi44Eps.Proofs.RotationInvariant
