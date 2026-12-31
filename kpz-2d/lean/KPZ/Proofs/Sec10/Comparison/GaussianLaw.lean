module

public import KPZ.Defs.Noise
public import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Gaussian.Poincare
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Sec10.Comparison.GaussianIBP
import Mathlib.Analysis.InnerProductSpace.ProdL2
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Ehrhard.GaussianLinearForm
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Finite white-noise laws in Gaussian coordinates

Equality of Gram matrices identifies the laws by testing against each real
linear functional. This includes singular matrices and repeated tests.
-/

open Filter MeasureTheory ProbabilityTheory
open KPZ.Ehrhard.Gaussian
open scoped ENNReal InnerProductSpace

namespace KPZ.PeriodicComparison

private theorem clm_apply_eq_sum {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (Fin n → ℝ) →L[ℝ] E) (x : Fin n → ℝ) :
    L x = ∑ i, x i • L (Pi.single i 1) := by
  conv_lhs => arg 2; rw [KPZ.PeriodicComparison.eq_sum_single x]
  simp only [map_sum, map_smul]

private theorem ae_eval_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {ι : Type*} (s : Finset ι) (f : ι → NoiseSpace l) (a : ι → ℝ) :
    ξ (∑ i ∈ s, a i • f i) =ᵐ[P] fun ω => ∑ i ∈ s, a i * ξ (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω h
      simp only [one_smul, add_zero, one_mul] at h
      linarith
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [hξ.ae_eval_smul_add (a i) (f i) (∑ j ∈ s, a j • f j), ih]
        with ω hadd hsum
      rw [hadd, hsum]

/-- A linear image of independent standard normals with the same Gram matrix
as the white-noise test family has the law of that family. -/
public theorem hasLaw_whiteNoise_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {n m : ℕ} (f : Fin m → NoiseSpace l) (A : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (hA : ∀ j k, (∑ i, A (Pi.single i 1) j * A (Pi.single i 1) k) = ⟪f j, f k⟫_ℝ) :
    HasLaw (fun ω j => ξ (f j) ω) ((standardGaussianMeasure n).map A) P := by
  let X (ω : Ω) (j : Fin m) := ξ (f j) ω
  have hm : Measurable X := Measurable.of_eval fun _ => hξ.measurable_uncurry.of_uncurry_left
  refine ⟨hm.aemeasurable, Measure.ext_of_charFunDual ?_⟩
  ext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hm,
    Measure.map_map L.continuous.measurable A.continuous.measurable]
  let a (j : Fin m) := L (Pi.single j 1)
  let c (i : Fin n) := L (A (Pi.single i 1))
  let h := ∑ j, a j • f j
  have hX : HasLaw (L ∘ X) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) P := by
    refine (hξ.hasLaw_eval h).congr ?_
    filter_upwards [ae_eval_weighted_sum hξ Finset.univ f a] with ω hω
    change L (X ω) = ξ h ω
    rw [clm_apply_eq_sum L, hω]
    simp only [X, a, smul_eq_mul, mul_comm]
  have hG : HasLaw (L ∘ A) (gaussianReal 0 (∑ i, c i ^ 2).toNNReal) (standardGaussianMeasure n) := by
    convert Ehrhard.hasLaw_coordinateForm c using 1
    ext z
    change (L.comp A) z = Ehrhard.coordinateForm c z
    rw [Ehrhard.coordinateForm_apply, clm_apply_eq_sum (L.comp A)]
    simp only [ContinuousLinearMap.comp_apply, c, smul_eq_mul, mul_comm]
  have hvar : ‖h‖ ^ 2 = ∑ i, c i ^ 2 := by
    have hc (i : Fin n) : c i = ∑ j, a j * A (Pi.single i 1) j := by
      change L (A (Pi.single i 1)) = _
      rw [clm_apply_eq_sum L]
      simp only [a, smul_eq_mul, mul_comm]
    have hh : ‖h‖ ^ 2 = ∑ j, ∑ k, (a j * a k) * ⟪f j, f k⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [h, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [real_inner_comm (f k) (f j)]
    rw [hh]
    simp only [← hA, Finset.mul_sum]
    calc
      _ = ∑ j, ∑ i, ∑ k, a j * a k * (A (Pi.single i 1) j * A (Pi.single i 1) k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hX.map_eq, hG.map_eq, hvar]

private theorem realize_joint_grams {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} (a : Fin m → E) (b : Fin m → F) :
    ∃ (n : ℕ) (A B : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)),
      (∀ j k, (∑ i, A (Pi.single i 1) j * A (Pi.single i 1) k) = ⟪a j, a k⟫_ℝ) ∧
      (∀ j k, (∑ i, B (Pi.single i 1) j * B (Pi.single i 1) k) = ⟪b j, b k⟫_ℝ) ∧
      (∀ j k, (∑ i, A (Pi.single i 1) j * B (Pi.single i 1) k) = 0) := by
  let u (j : Fin m) : WithLp 2 (E × F) := WithLp.toLp 2 (a j, 0)
  let v (j : Fin m) : WithLp 2 (E × F) := WithLp.toLp 2 (0, b j)
  let W := Submodule.span ℝ (Set.range u ∪ Set.range v)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ
    ((Set.finite_range u).union (Set.finite_range v))
  let n := Module.finrank ℝ W
  let e : OrthonormalBasis (Fin n) ℝ W := stdOrthonormalBasis ℝ W
  let u' (j : Fin m) : W := ⟨u j, Submodule.subset_span (Or.inl ⟨j, rfl⟩)⟩
  let v' (j : Fin m) : W := ⟨v j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  let M (w : Fin m → W) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j => ∑ i, ⟪e i, w j⟫_ℝ • ContinuousLinearMap.proj i
  have hm (w : Fin m → W) (i : Fin n) (j : Fin m) :
      M w (Pi.single i 1) j = ⟪e i, w j⟫_ℝ := by
    classical
    simp [M, sum_apply, Pi.single_apply, smul_apply, smul_eq_mul]
  have hg (w w' : Fin m → W) (j k : Fin m) :
      (∑ i, M w (Pi.single i 1) j * M w' (Pi.single i 1) k) = ⟪w j, w' k⟫_ℝ := by
    simp only [hm]
    simpa only [real_inner_comm (w j) (e _)] using e.sum_inner_mul_inner (w j) (w' k)
  refine ⟨n, M u', M v', ?_, ?_, ?_⟩
  · intro j k
    rw [hg, Submodule.coe_inner]
    simp [u', u]
  · intro j k
    rw [hg, Submodule.coe_inner]
    simp [v', v]
  · intro j k
    rw [hg, Submodule.coe_inner]
    simp [u', v', u, v]

/-- Comparison of a bounded smooth test on two finite families of white-noise
evaluations. The diagonal covariances must agree and the mixed derivatives
of the test must be nonpositive. -/
public theorem whiteNoise_fin_comparison {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {l₁ l₂ : ℝ≥0∞} {ξ₁ : NoiseSpace l₁ → Ω₁ → ℝ} {ξ₂ : NoiseSpace l₂ → Ω₂ → ℝ}
    (hξ₁ : IsWhiteNoise l₁ ξ₁ P₁) (hξ₂ : IsWhiteNoise l₂ ξ₂ P₂)
    {m : ℕ} (a : Fin m → NoiseSpace l₁) (b : Fin m → NoiseSpace l₂)
    (hdiag : ∀ j, ⟪a j, a j⟫_ℝ = ⟪b j, b j⟫_ℝ)
    (hle : ∀ j k, ⟪a j, a k⟫_ℝ ≤ ⟪b j, b k⟫_ℝ)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ x, |F x| ≤ C) (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hmixed : ∀ x j k, j ≠ k →
      fderiv ℝ (fderiv ℝ F) x (Pi.single j 1) (Pi.single k 1) ≤ 0) :
    (∫ ω, F (fun j => ξ₂ (b j) ω) ∂P₂) ≤ ∫ ω, F (fun j => ξ₁ (a j) ω) ∂P₁ := by
  obtain ⟨n, A, B, hA, hB, hAB⟩ := realize_joint_grams a b
  have hLA := hasLaw_whiteNoise_fin hξ₁ a A hA
  have hLB := hasLaw_whiteNoise_fin hξ₂ b B hB
  have hfm : Measurable F := hF.continuous.measurable
  change (∫ ω, (F ∘ (fun ω j => ξ₂ (b j) ω)) ω ∂P₂) ≤
    ∫ ω, (F ∘ (fun ω j => ξ₁ (a j) ω)) ω ∂P₁
  rw [hLB.integral_comp hfm.aestronglyMeasurable, hLA.integral_comp hfm.aestronglyMeasurable,
    integral_map B.continuous.measurable.aemeasurable hfm.aestronglyMeasurable,
    integral_map A.continuous.measurable.aemeasurable hfm.aestronglyMeasurable]
  exact gaussian_map_comparison A B hAB
    (fun j => by rw [hA, hB, hdiag]) (fun j k => by rw [hA, hB]; exact hle j k)
    hF hC h₀ h₁ h₂ hmixed

end KPZ.PeriodicComparison
