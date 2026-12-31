module

public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Phi44.Proofs.S9.FKG.FourFunctions

/-!
# The continuous-spin FKG inequality

The Gibbs energy of paper lines 2701–2703 is submodular with fixed exterior
spins. Applied to its Boltzmann weight, the continuous four functions
inequality gives the positive correlations used at line 2775.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

private theorem fkg_glue_continuous (U : Finset Site) (η : Field) :
    Continuous (fun z : U → ℝ => glue U z η) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ U
  · simpa only [glue, dite_eq_left hx] using (continuous_apply (⟨x, hx⟩ : U))
  · simpa only [glue, dite_eq_right hx] using
      (continuous_const : Continuous (fun _ : U → ℝ => η x))

private theorem fkg_glue_monotone (U : Finset Site) (η : Field) :
    Monotone (fun z : U → ℝ => glue U z η) := by
  intro z w hzw x
  by_cases hx : x ∈ U
  · simpa only [glue, dite_eq_left hx] using hzw (⟨x, hx⟩ : U)
  · simp only [glue, dite_eq_right hx, le_refl]

private theorem fkg_glue_inf (U : Finset Site) (η : Field) (z w : U → ℝ) :
    glue U (z ⊓ w) η = glue U z η ⊓ glue U w η := by
  ext x
  by_cases hx : x ∈ U
  · simp only [glue, dite_eq_left hx, Pi.inf_apply]
  · simp only [glue, dite_eq_right hx, Pi.inf_apply, inf_idem]

private theorem fkg_glue_sup (U : Finset Site) (η : Field) (z w : U → ℝ) :
    glue U (z ⊔ w) η = glue U z η ⊔ glue U w η := by
  ext x
  by_cases hx : x ∈ U
  · simp only [glue, dite_eq_left hx, Pi.sup_apply]
  · simp only [glue, dite_eq_right hx, Pi.sup_apply, sup_idem]

private theorem fkg_localEnergy_continuous (g lam h : ℝ) (U : Finset Site) :
    Continuous (localEnergy g lam h U) := by
  have hb (x : Site) (k : Fin 4) :
      Continuous (fun φ : Field => latticeGrad k φ x ^ 2 / 2) := by
    unfold latticeGrad
    fun_prop
  unfold localEnergy
  apply continuous_finsetSum
  intro x _
  refine (((continuous_finsetSum _ (fun k _ => (hb x k).add ?_)).add ?_).add ?_).sub ?_
  · by_cases hk : x - unitVec k ∈ U
    · simp only [ite_eq_left hk]
      exact continuous_const
    · simpa only [ite_eq_right hk] using hb (x - unitVec k) k
  all_goals fun_prop

private theorem fkg_sq_gap (a b c d : ℝ) :
    (min a c - min b d) ^ 2 / 2 + (max a c - max b d) ^ 2 / 2 ≤
      (a - b) ^ 2 / 2 + (c - d) ^ 2 / 2 := by
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
  · simp only [min_eq_left hac, min_eq_left hbd, max_eq_right hac, max_eq_right hbd, le_refl]
  · simp only [min_eq_left hac, min_eq_right hdb, max_eq_right hac, max_eq_left hdb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hdb)]
  · simp only [min_eq_right hca, min_eq_left hbd, max_eq_left hca, max_eq_right hbd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hbd)]
  · simp only [min_eq_right hca, min_eq_right hdb, max_eq_left hca, max_eq_left hdb, add_comm, le_refl]

private theorem fkg_localEnergy_submodular (g lam h : ℝ) (U : Finset Site) (φ ψ : Field) :
    localEnergy g lam h U (φ ⊓ ψ) + localEnergy g lam h U (φ ⊔ ψ) ≤
      localEnergy g lam h U φ + localEnergy g lam h U ψ := by
  have hb (x : Site) (k : Fin 4) :
      latticeGrad k (φ ⊓ ψ) x ^ 2 / 2 + latticeGrad k (φ ⊔ ψ) x ^ 2 / 2 ≤
        latticeGrad k φ x ^ 2 / 2 + latticeGrad k ψ x ^ 2 / 2 :=
    fkg_sq_gap (φ (x + unitVec k)) (φ x) (ψ (x + unitVec k)) (ψ x)
  let V (t : ℝ) := lam / 2 * t ^ 2 + g / 4 * t ^ 4 - h * t
  let B (v : Field) (x : Site) (k : Fin 4) := latticeGrad k v x ^ 2 / 2 +
    if x - unitVec k ∈ U then 0 else latticeGrad k v (x - unitVec k) ^ 2 / 2
  have henergy (v : Field) : localEnergy g lam h U v =
      ∑ x ∈ U, ((∑ k, B v x k) + V (v x)) := by
    unfold localEnergy
    exact Finset.sum_congr rfl fun x _ => by dsimp only [V, B]; ring
  simp only [henergy, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hv : V ((φ ⊓ ψ) x) + V ((φ ⊔ ψ) x) = V (φ x) + V (ψ x) := by
    change V (min (φ x) (ψ x)) + V (max (φ x) (ψ x)) = _
    rcases le_total (φ x) (ψ x) with hx | hx
    · rw [min_eq_left hx, max_eq_right hx]
    · rw [min_eq_right hx, max_eq_left hx, add_comm]
  have hB (k : Fin 4) : B (φ ⊓ ψ) x k + B (φ ⊔ ψ) x k ≤ B φ x k + B ψ x k := by
    by_cases hk : x - unitVec k ∈ U
    · simpa only [B, ite_eq_left hk, add_zero] using hb x k
    · simp only [B, ite_eq_right hk]
      linarith only [hb x k, hb (x - unitVec k) k]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hB k)
  simp only [Finset.sum_add_distrib] at hs
  linarith only [hv, hs]

private theorem fkg_exp_supermodular (g lam h : ℝ) (U : Finset Site) (η : Field)
    (z w : U → ℝ) :
    Real.exp (-localEnergy g lam h U (glue U z η)) *
        Real.exp (-localEnergy g lam h U (glue U w η)) ≤
      Real.exp (-localEnergy g lam h U (glue U (z ⊓ w) η)) *
        Real.exp (-localEnergy g lam h U (glue U (z ⊔ w) η)) := by
  simp only [fkg_glue_inf, fkg_glue_sup, ← Real.exp_add, Real.exp_le_exp]
  linarith only [fkg_localEnergy_submodular g lam h U (glue U z η) (glue U w η)]

private theorem fkg_of_weight {ι : Type*} [Fintype ι] {ρ f g : (ι → ℝ) → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (iρ : Integrable ρ)
    (hρl : ∀ x y, ρ x * ρ y ≤ ρ (x ⊓ y) * ρ (x ⊔ y))
    (hf : Continuous f) (hg : Continuous g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hfm : Monotone f) (hgm : Monotone g)
    (Cf Cg : ℝ) (hfb : ∀ x, f x ≤ Cf) (hgb : ∀ x, g x ≤ Cg) :
    (∫ x, ρ x * f x) * (∫ x, ρ x * g x) ≤ (∫ x, ρ x) * (∫ x, ρ x * (f x * g x)) := by
  have hint {k : (ι → ℝ) → ℝ} (hk : Continuous k) (hk₀ : ∀ x, 0 ≤ k x)
      (K : ℝ) (hkK : ∀ x, k x ≤ K) : Integrable (fun x => ρ x * k x) :=
    (iρ.mul_const K).mono' (hρ.mul hk).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ₀ x) (hk₀ x))]
      exact mul_le_mul_of_nonneg_left (hkK x) (hρ₀ x))
  refine FKG.integral_four_functions (hρ.mul hf) (hρ.mul hg) hρ (hρ.mul (hf.mul hg))
    (fun x => mul_nonneg (hρ₀ x) (hf₀ x)) (fun x => mul_nonneg (hρ₀ x) (hg₀ x)) hρ₀
    (fun x => mul_nonneg (hρ₀ x) (mul_nonneg (hf₀ x) (hg₀ x)))
    (hint hf hf₀ Cf hfb) (hint hg hg₀ Cg hgb) iρ
    (hint (hf.mul hg) (fun x => mul_nonneg (hf₀ x) (hg₀ x)) (Cf * Cg)
      (fun x => mul_le_mul (hfb x) (hgb x) (hg₀ x) ((hf₀ x).trans (hfb x)))) ?_
  intro x y
  calc
    (ρ x * f x) * (ρ y * g y) = (ρ x * ρ y) * (f x * g y) := by ring
    _ ≤ (ρ (x ⊓ y) * ρ (x ⊔ y)) * (f (x ⊔ y) * g (x ⊔ y)) :=
      mul_le_mul (hρl x y) (mul_le_mul (hfm le_sup_left) (hgm le_sup_right)
        (hg₀ y) (hf₀ _)) (mul_nonneg (hf₀ x) (hg₀ y)) (mul_nonneg (hρ₀ _) (hρ₀ _))
    _ = ρ (x ⊓ y) * (ρ (x ⊔ y) * (f (x ⊔ y) * g (x ⊔ y))) := by ring

/-- FKG for bounded continuous increasing observables of the finite-volume specification. -/
public theorem fkgContinuous_of (h : DataGibbsIsProbability.Stmt) : FKGContinuous.Stmt := by
  intro g hg lam H U η s F G hFc hGc hFm hGm hFb hGb
  obtain ⟨Cf, hCf⟩ := hFb
  obtain ⟨Cg, hCg⟩ := hGb
  let μ := specification g lam H U η
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (specification g lam H U η)
    rw [← dataSpecification_uniform]
    exact ((h g hg).1 _ _ _).1
  let ρ (z : U → ℝ) := Real.exp (-localEnergy g lam H U (glue U z η))
  let w := boltzmannWeight g lam H U η
  let Z := ∫⁻ z, w z
  have hρ : Continuous ρ :=
    Real.continuous_exp.comp
      (((fkg_localEnergy_continuous g lam H U).comp (fkg_glue_continuous U η)).neg)
  have hρ₀ (z : U → ℝ) : 0 ≤ ρ z := Real.exp_nonneg _
  have hw : w = fun z => ENNReal.ofReal (ρ z) := rfl
  have hwmeas : Measurable w := hw ▸ hρ.measurable.ennreal_ofReal
  have hZ : Z⁻¹ * Z = 1 := by
    have hu := hprob.measure_univ
    change ((∫⁻ z, w z)⁻¹ • (volume.withDensity w).map (fun z => glue U z η)) Set.univ = 1 at hu
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue U η) MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu
  have hZfin : Z ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.inv_top, zero_mul] at hZ
    exact zero_ne_one hZ
  have iρ : Integrable ρ :=
    (lintegral_ofReal_ne_top_iff_integrable hρ.aestronglyMeasurable (ae_of_all _ hρ₀)).mp
      (by change (∫⁻ z, ENNReal.ofReal (ρ z)) ≠ ⊤; rw [← hw]; exact hZfin)
  have hread (J : Field → ℝ) (hJ : Continuous J) :
      (∫ φ, J φ ∂μ) = (Z⁻¹).toReal * ∫ z, ρ z * J (glue U z η) := by
    change (∫ φ, J φ ∂Z⁻¹ • (volume.withDensity w).map (fun z => glue U z η)) = _
    rw [integral_smul_measure, integral_map (measurable_glue U η).aemeasurable
      hJ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hwmeas
      (ae_of_all _ fun z => by rw [hw]; exact ENNReal.ofReal_lt_top)]
    simp only [hw, ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul]
  have hnorm : (Z⁻¹).toReal * ∫ z, ρ z = 1 := by
    simpa only [integral_const, measureReal_def, hprob.measure_univ,
      ENNReal.toReal_one, one_smul, mul_one] using (hread (fun _ => 1) continuous_const).symm
  let f (φ : Field) := F (restrictTo s φ)
  let k (φ : Field) := G (restrictTo s φ)
  have hr : Continuous (restrictTo s) := continuous_pi fun x => continuous_apply (x : Site)
  have hf : Continuous f := hFc.comp hr
  have hk : Continuous k := hGc.comp hr
  let fp (φ : Field) := f φ + Cf
  let kp (φ : Field) := k φ + Cg
  have hfp : Continuous fp := hf.add continuous_const
  have hkp : Continuous kp := hk.add continuous_const
  have hfp₀ (φ : Field) : 0 ≤ fp φ := by
    change 0 ≤ F (restrictTo s φ) + Cf
    linarith only [(abs_le.mp (hCf (restrictTo s φ))).1]
  have hkp₀ (φ : Field) : 0 ≤ kp φ := by
    change 0 ≤ G (restrictTo s φ) + Cg
    linarith only [(abs_le.mp (hCg (restrictTo s φ))).1]
  have himp := fkg_of_weight hρ hρ₀ iρ (fkg_exp_supermodular g lam H U η)
    (hfp.comp (fkg_glue_continuous U η)) (hkp.comp (fkg_glue_continuous U η))
    (fun z => hfp₀ (glue U z η)) (fun z => hkp₀ (glue U z η))
    (fun z w hzw => add_le_add_left (hFm (fun x => fkg_glue_monotone U η hzw x)) _)
    (fun z w hzw => add_le_add_left (hGm (fun x => fkg_glue_monotone U η hzw x)) _)
    (Cf + Cf) (Cg + Cg)
    (fun z => add_le_add_left (abs_le.mp (hCf (restrictTo s (glue U z η)))).2 _)
    (fun z => add_le_add_left (abs_le.mp (hCg (restrictTo s (glue U z η)))).2 _)
  have hshift : (∫ φ, fp φ ∂μ) * (∫ φ, kp φ ∂μ) ≤ ∫ φ, fp φ * kp φ ∂μ := by
    rw [hread fp hfp, hread kp hkp, hread (fun φ => fp φ * kp φ) (hfp.mul hkp)]
    calc
      _ = (Z⁻¹).toReal ^ 2 * ((∫ z, ρ z * fp (glue U z η)) * ∫ z, ρ z * kp (glue U z η)) := by
        ring
      _ ≤ (Z⁻¹).toReal ^ 2 * ((∫ z, ρ z) * ∫ z, ρ z * (fp (glue U z η) * kp (glue U z η))) :=
        mul_le_mul_of_nonneg_left himp (sq_nonneg _)
      _ = _ := by
        rw [sq, mul_assoc (Z⁻¹).toReal, ← mul_assoc (Z⁻¹).toReal (∫ z, ρ z), hnorm, one_mul]
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable Cf
      (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hCf (restrictTo s φ))
  have hk_int : Integrable k μ :=
    Integrable.of_bound hk.aestronglyMeasurable Cg
      (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hCg (restrictTo s φ))
  have hfk_int : Integrable (fun φ => f φ * k φ) μ :=
    Integrable.of_bound (hf.mul hk).aestronglyMeasurable (Cf * Cg)
      (ae_of_all _ fun φ => by
        simp only [Real.norm_eq_abs, abs_mul]
        have hfφ : |f φ| ≤ Cf := hCf (restrictTo s φ)
        have hkφ : |k φ| ≤ Cg := hCg (restrictTo s φ)
        exact mul_le_mul hfφ hkφ (abs_nonneg (k φ)) ((abs_nonneg (f φ)).trans hfφ))
  have hprod (φ : Field) :
      fp φ * kp φ = f φ * k φ + f φ * Cg + Cf * k φ + Cf * Cg := by
    dsimp only [fp, kp]
    ring
  simp only [hprod] at hshift
  change (∫ φ, f φ + Cf ∂μ) * (∫ φ, k φ + Cg ∂μ) ≤ _ at hshift
  have hsum : Integrable (fun φ => f φ * k φ + f φ * Cg) μ :=
    hfk_int.add (hf_int.mul_const Cg)
  have hsum' : Integrable (fun φ => f φ * k φ + f φ * Cg + Cf * k φ) μ :=
    hsum.add (hk_int.const_mul Cf)
  rw [integral_add hf_int (integrable_const Cf), integral_add hk_int (integrable_const Cg),
    integral_add hsum' (integrable_const _), integral_add hsum (hk_int.const_mul Cf),
    integral_add hfk_int (hf_int.mul_const Cg), integral_mul_const, integral_const_mul] at hshift
  simp only [integral_const, measureReal_def, hprob.measure_univ, ENNReal.toReal_one, one_smul] at hshift
  change (∫ φ, f φ ∂μ) * (∫ φ, k φ ∂μ) ≤ ∫ φ, f φ * k φ ∂μ
  linarith only [hshift]

end Phi44.Proofs
