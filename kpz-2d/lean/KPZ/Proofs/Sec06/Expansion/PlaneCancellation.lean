module

public import KPZ.Proofs.Sec06.Expansion.LimitProperties
public import KPZ.Proofs.Sec06.Expansion.FiniteCancellation
import KPZ.Proofs.Sec06.Expansion.OutputWindow
import KPZ.Proofs.Sec06.Expansion.ControlledRows
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Centred products pass to the plane by recentering projected tests
at each finite period (Step 5 of the proof of Theorem 6.4). -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Expansion
open Foundations OneStep

private theorem varying_test_zero {m : ℕ} (P : ℕ → PositionMeasures m) (B : PositionMeasures m)
    (hP : Tendsto (fun N => weightedVariation 1 (P N-B)) atTop (𝓝 0))
    (g : ℕ → (Fin m → Plane) → ℝ) (f : (Fin m → Plane) → ℝ)
    (hg : ∀ N, Measurable (g N)) (hb : ∀ N X, |g N X| ≤ 1)
    (ht : ∀ X, Tendsto (fun N => g N X) atTop (𝓝 (f X)))
    (hz : ∀ N, integrateSigned (P N) (g N) = 0) : integrateSigned B f = 0 := by
  have : IsFiniteMeasure B.variation := by rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have hd : Tendsto (fun N => integrateSigned B (g N)) atTop (𝓝 (integrateSigned B f)) := by
    apply VectorMeasure.tendsto_integral_of_dominated_convergence (bound := fun _ => 1)
    · exact fun N => (hg N).aestronglyMeasurable
    · exact integrable_const _
    · exact fun N => ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hb N X)
    · exact ae_of_all _ ht
  apply tendsto_nhds_unique hd
  have he : Tendsto (fun N => (weightedVariation 1 (P N-B)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  apply squeeze_zero_norm _ he
  intro N
  have h := signedIntegral_bound (P N-B) (b := 1) (hb N)
  change ENNReal.ofReal |integrateSigned (P N-B) (g N)| ≤ weightedVariation 1 (P N-B) at h
  have h' := ENNReal.toReal_mono (by rw [ordinaryVariation_mass]; exact measure_ne_top _ _) h
  rw [ENNReal.toReal_ofReal (abs_nonneg _),show integrateSigned (P N-B) (g N) =
    integrateSigned (P N) (g N)-integrateSigned B (g N) from VectorMeasure.integral_sub_vectorMeasure
      (signedIntegrable_bdd _ (hg N) (hb N)) (signedIntegrable_bdd _ (hg N) (hb N)),
    hz,zero_sub,abs_neg] at h'
  exact (Real.norm_eq_abs _).trans_le h'

private theorem diagonalTest (N : ℕ) {f : Plane → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    let l := diagonalPeriod N
    let g := f ∘ torusRepresentative l
    Measurable g ∧ IsPeriodic l g ∧ ∀ x, |g x| ≤ 1 := by
  let l := diagonalPeriod N
  have hl := (diagonalWindow le_rfl N).2.2.1
  have hlt := (diagonalWindow le_rfl N).2.2.2.1
  have hm : Measurable (torusRepresentative l) :=
    (measurable_pi_apply (0 : Fin 1)).comp
      ((torusPositionProjection_measurable l 1).comp (measurable_pi_iff.mpr fun _ => measurable_id))
  refine ⟨hf.comp hm,?_,fun _ => hb _⟩
  intro β hβ x
  exact congrArg f (congrFun ((projectedPositionVariation.1 l hl hlt 1).2.2.1
    (fun _ => β) (fun _ => hβ) (fun _ => x)) 0)

private theorem diagonalTest_tendsto (f : Plane → ℝ) (x : Plane) :
    Tendsto (fun N => f (torusRepresentative (diagonalPeriod N) x)) atTop (𝓝 (f x)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (4*‖x‖))
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M,fun N hN => ?_⟩)
  have he : (diagonalPeriod N).toReal = (2:ℝ)^(N+3) := ENNReal.toReal_ofReal (by positivity)
  have hp : 0 < (diagonalPeriod N).toReal := by rw [he]; positivity
  exact congrArg f (representative_eq_in_window hp (by rw [he]; linarith [hM (N+3) (by omega)])).symm

private theorem centered_approximation {μ : Measure Plane} [IsProbabilityMeasure μ]
    {f : Plane → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (p : Prop)
    (hc : p → ∫ x, f x ∂μ = 0) :
    ∃ g : ℕ → Plane → ℝ, (∀ N, Measurable (g N) ∧ IsPeriodic (diagonalPeriod N) (g N) ∧
      ∀ x, |g N x| ≤ 1) ∧ (p → ∀ N, ∫ x, g N x ∂μ = 0) ∧
      ∀ x, Tendsto (fun N => g N x) atTop (𝓝 ((2:ℝ)⁻¹*f x)) := by
  classical
  let G (N : ℕ) := f ∘ torusRepresentative (diagonalPeriod N)
  have hG (N) := diagonalTest N hf hb
  let M (N : ℕ) := if p then ∫ x, G N x ∂μ else 0
  have hnorm (N) (x) : ‖G N x‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hb _)
  have hM (N) : |M N| ≤ 1 := by
    dsimp only [M]
    split
    · simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
        norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (hnorm N))
    · norm_num
  have hlim : Tendsto M atTop (𝓝 0) := by
    by_cases h : p
    · simp only [M,ite_eq_left h]
      rw [← hc h]
      exact tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun N => (hG N).1.aestronglyMeasurable) (integrable_const _)
        (fun N => ae_of_all _ (hnorm N)) (ae_of_all _ (diagonalTest_tendsto f))
    · simp only [M,ite_eq_right h]; exact tendsto_const_nhds
  refine ⟨fun N x => (2:ℝ)⁻¹*(G N x-M N),fun N => ⟨((hG N).1.sub_const _).const_mul _,?_,?_⟩,?_,?_⟩
  · intro β hβ x
    exact congrArg (fun y => (2:ℝ)⁻¹*(y-M N)) ((hG N).2.1 β hβ x)
  · intro x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith only [abs_sub (G N x) (M N),show |G N x| ≤ 1 from hb _,hM N]
  · intro h N
    have hi : Integrable (G N) μ := Integrable.of_bound (hG N).1.aestronglyMeasurable 1
      (ae_of_all _ (hnorm N))
    rw [integral_const_mul,integral_sub hi (integrable_const _),integral_const,
      probReal_univ,one_smul,show M N = _ from ite_eq_left h,sub_self,mul_zero]
  · intro x
    simpa only [sub_zero,G,Function.comp_apply] using ((diagonalTest_tendsto f x).sub hlim).const_mul (2:ℝ)⁻¹

public theorem plane_product_zero {m : ℕ} (P : ℕ → PositionMeasures m) (B : PositionMeasures m)
    (hP : Tendsto (fun N => weightedVariation 1 (P N-B)) atTop (𝓝 0))
    (μ : Fin m → Measure Plane) [∀ i, IsProbabilityMeasure (μ i)] (J : Finset (Fin m))
    (hz : ∀ N (g : Fin m → Plane → ℝ),
      (∀ i, Measurable (g i) ∧ IsPeriodic (diagonalPeriod N) (g i) ∧ ∀ x, |g i x| ≤ 1) →
      (∀ i ∈ J, ∫ x, g i x ∂μ i = 0) → integrateSigned (P N) (fun X => ∏ i, g i (X i)) = 0)
    (f : Fin m → Plane → ℝ) (hf : ∀ i, Measurable (f i) ∧ IsPeriodic ⊤ (f i) ∧ ∀ x, |f i x| ≤ 1)
    (hc : ∀ i ∈ J, ∫ x, f i x ∂μ i = 0) : integrateSigned B (fun X => ∏ i, f i (X i)) = 0 := by
  choose g hg hgc hgt using fun i => centered_approximation (μ := μ i) (hf i).1 (hf i).2.2
    (i ∈ J) (hc i)
  have hu (N) := centered_product_unit (fun i => g i N) (fun i => (hg i N).1)
    (fun i => (hg i N).2.1) (fun i => (hg i N).2.2)
  have h := varying_test_zero P B hP (fun N X => ∏ i, g i N (X i))
    (fun X => ∏ i, ((2:ℝ)⁻¹*f i (X i))) (fun N => (hu N).1) (fun N => (hu N).2.2)
    (fun X => tendsto_finsetProd _ fun i _ => hgt i (X i))
    (fun N => hz N _ (fun i => hg i N) (fun i hi => hgc i hi N))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    integrateSigned_test_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

end KPZ.Expansion
