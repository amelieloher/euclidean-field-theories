module

public import KPZ.Proofs.Sec06.Expansion.PolynomialComparison
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Sec05.Trial.Signed

/-! Passing from pointwise and Gaussian bounds on trial summands to
normalized adjoint test rows (Step 4 of the proof of Theorem 6.4). -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

open Trial OneStep

public theorem integrateSigned_test_mul {E : Type*} [MeasurableSpace E]
    (ν : SignedMeasure E) (c : ℝ) (f : E → ℝ) :
    integrateSigned ν (fun X => c * f X) = c * integrateSigned ν f := by
  unfold integrateSigned
  exact VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ) c f

public theorem integrateSigned_sum_test {E ι : Type*} [MeasurableSpace E]
    (ν : SignedMeasure E) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i)) (hB : ∀ i ∈ s, ∃ M, ∀ X, |f i X| ≤ M) :
    integrateSigned ν (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, integrateSigned ν (f i) := by
  unfold integrateSigned
  apply VectorMeasure.integral_finsetSum
  intro i hi
  obtain ⟨_,hM⟩ := hB i hi
  exact signedIntegrable_bdd ν (hf i hi) hM

/-- Summing adjoint terms with shared scalar coefficients preserves both
the pointwise bounds and the Gaussian comparison with the same prefactor. -/
public theorem sumRow_bounds {E ι : Type*} [MeasurableSpace E] (Q : Measure E) [IsFiniteMeasure Q]
    (S : Finset ι) (c M : ι → ℝ) (F G : ι → E → ℝ)
    (hF : ∀ i ∈ S, Measurable (F i)) (hG : ∀ i ∈ S, Measurable (G i))
    (hFb : ∀ i ∈ S, ∀ X, |F i X| ≤ M i ∧ |G i X| ≤ M i)
    {D C : ℝ} (hD : 0 ≤ D)
    (hL1 : ∀ i ∈ S, (∫ X, |F i X-G i X| ∂Q) ≤ M i * D)
    (hSum : ∑ i ∈ S, |c i| * M i ≤ C) :
    let F' X := ∑ i ∈ S, c i * F i X
    let G' X := ∑ i ∈ S, c i * G i X
    (∀ X, |F' X| ≤ C ∧ |G' X| ≤ C) ∧ (∫ X, |F' X-G' X| ∂Q) ≤ C*D := by
  intro F' G'
  constructor
  · intro X
    have hh (H : ι → E → ℝ) (hH : ∀ i ∈ S, |H i X| ≤ M i) :
        |∑ i ∈ S, c i * H i X| ≤ C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (fun i hi => ?_)).trans hSum)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hH i hi) (abs_nonneg _)
    exact ⟨hh F (fun i hi => (hFb i hi X).1),hh G (fun i hi => (hFb i hi X).2)⟩
  have hI (i : ι) (hi : i ∈ S) : Integrable (fun X => |F i X-G i X|) Q :=
    (integrable_bounded ((hF i hi).sub (hG i hi)) (fun X =>
      (abs_sub _ _).trans ((add_le_add (hFb i hi X).1 (hFb i hi X).2)))).abs
  have hIF : Integrable F' Q := integrable_finsetSum _ fun i hi =>
    (integrable_bounded (hF i hi) (fun X => (hFb i hi X).1)).const_mul _
  have hIG : Integrable G' Q := integrable_finsetSum _ fun i hi =>
    (integrable_bounded (hG i hi) (fun X => (hFb i hi X).2)).const_mul _
  calc
    _ ≤ ∫ X, ∑ i ∈ S, |c i| * |F i X-G i X| ∂Q := by
      apply integral_mono (hIF.sub hIG).abs (integrable_finsetSum _ fun i hi => (hI i hi).const_mul _)
      intro X
      change |(∑ i ∈ S, c i * F i X)-(∑ i ∈ S, c i * G i X)| ≤ _
      simp only [← Finset.sum_sub_distrib,← mul_sub]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ i ∈ S, |c i| * ∫ X, |F i X-G i X| ∂Q := by
      rw [integral_finsetSum _ (fun i hi => (hI i hi).const_mul _)]
      simp only [integral_const_mul]
    _ ≤ ∑ i ∈ S, (|c i| * M i)*D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL1 i hi) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hSum hD

/-- Normalize a pair of rows whose pointwise and Gaussian estimates are
already expressed with the same prefactor. -/
public theorem controlledMap_of_rows {m n : ℕ} {l L : ℝ≥0∞}
    {P : Measure (Fin m → Plane)} {Q : Measure (Fin n → Plane)}
    {F G : PositionMeasures n →ₗ[ℝ] PositionMeasures m} {C ε : ℝ} (hC : 0 < C)
    (hprojF : ∀ ν, IsProjectedMeasure l ν → IsProjectedMeasure l (F ν))
    (hprojG : ∀ ν, IsProjectedMeasure L ν → IsProjectedMeasure L (G ν))
    (hrows : ∀ f ∈ unitTests l m, ∀ g ∈ unitTests L m,
      ∃ (R S : (Fin n → Plane) → ℝ), Measurable R ∧ IsPeriodicTest l R ∧
        Measurable S ∧ IsPeriodicTest L S ∧
        (∀ X, |R X| ≤ C ∧ |S X| ≤ C) ∧
        (∀ ν, IsProjectedMeasure l ν → integrateSigned (F ν) f = integrateSigned ν R) ∧
        (∀ ν, IsProjectedMeasure L ν → integrateSigned (G ν) g = integrateSigned ν S) ∧
        (∫ X, |R X-S X| ∂Q) ≤ C * ((∫ X, |f X-g X| ∂P) + ε)) :
    ControlledMap l L P Q F G C ε := by
  refine ⟨hprojF,hprojG,?_⟩
  intro f hf g hg
  obtain ⟨R,S,hR,hRp,hS,hSp,hB,hRf,hSg,hL1⟩ := hrows f hf g hg
  have hInv : 0 ≤ C⁻¹ := inv_nonneg.mpr hC.le
  let R' (X) := C⁻¹ * R X
  let S' (X) := C⁻¹ * S X
  refine ⟨R',S',⟨hR.const_mul _,fun β hβ X => congrArg (C⁻¹ * ·) (hRp β hβ X),?_⟩,
    ⟨hS.const_mul _,fun β hβ X => congrArg (C⁻¹ * ·) (hSp β hβ X),?_⟩,?_,?_,?_⟩
  · intro X
    rw [show R' X = C⁻¹ * R X from rfl,abs_mul,abs_of_nonneg hInv,← div_eq_inv_mul,div_le_one₀ hC]
    exact (hB X).1
  · intro X
    rw [show S' X = C⁻¹ * S X from rfl,abs_mul,abs_of_nonneg hInv,← div_eq_inv_mul,div_le_one₀ hC]
    exact (hB X).2
  · intro ν hν
    rw [hRf _ hν,show integrateSigned ν R' = C⁻¹ * integrateSigned ν R from
      integrateSigned_test_mul ν C⁻¹ R,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]
  · intro ν hν
    rw [hSg _ hν,show integrateSigned ν S' = C⁻¹ * integrateSigned ν S from
      integrateSigned_test_mul ν C⁻¹ S,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]
  · simp only [R',S',← mul_sub,abs_mul,abs_of_nonneg hInv,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hL1 hInv).trans_eq (by rw [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul])

end KPZ.Expansion
