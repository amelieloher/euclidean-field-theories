module

public import KPZ.Statements.PathMass
import KPZ.Proofs.Sec10.Comparison.Covariance
import KPZ.Proofs.Sec08.InverseMoments.Mass
import KPZ.Proofs.Sec08.TailsHeight.MassLimit
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Law.Approx
import Mathlib.Analysis.Convex.Integral

/-! # Integrability for planar or torus masses and their logarithms

A reciprocal moment follows by Jensen from the reciprocal weight of a single
path. This uses the same fixed diagonal variance as the comparison.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PeriodicComparison

private theorem inv_integral_le_integral_inv {U : Type*} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : U → ℝ} (hf : ∀ x, 0 < f x)
    (hi : Integrable f μ) (hj : Integrable (fun x => (f x)⁻¹) μ) :
    (∫ x, f x ∂μ)⁻¹ ≤ ∫ x, (f x)⁻¹ ∂μ := by
  let m := ∫ x, f x ∂μ
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi).2
    have he : Function.support f = univ := eq_univ_of_forall (fun x => (hf x).ne')
    rw [he, measure_univ]
    exact zero_lt_one
  have ht (x : U) : 2 / m - f x / m ^ 2 ≤ (f x)⁻¹ := by
    rw [← one_div, le_div_iff₀ (hf x)]
    have he : ((2 / m - f x / m ^ 2) * f x) * m ^ 2 ≤ 1 * m ^ 2 := by
      field_simp
      nlinarith only [sq_nonneg (f x - m)]
    exact le_of_mul_le_mul_right he (by positivity)
  have hb := integral_mono ((integrable_const (2 / m)).sub (hi.div_const (m ^ 2))) hj ht
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, integral_div,
    probReal_univ, one_smul] at hb
  change 2 / m - m / m ^ 2 ≤ _ at hb
  have he : 2 / m - m / m ^ 2 = m⁻¹ := by field_simp; norm_num
  rwa [he] at hb

/-- The mixture of bridge laws for a deterministic endpoint law. -/
public theorem mass_const_eq_lawMass {Ω : Type*} [MeasurableSpace Ω]
    {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    {I : Set ℝ} {s t : ℝ} (ν : Measure (Plane × Plane))
    (hW : ∀ ω, Measurable fun X => weight η d v ξ (I ∩ Icc s t) X ω) :
    mass η d v ξ I s t (Kernel.const Ω ν) = lawMass η d v ξ I s t (bridgeKernel s t ∘ₘ ν) := by
  rw [mass_eq_pathMass]
  funext ω
  have h := pathMass_const_eq_lawMass ξ I s t ν (fun _ => 1) ω
    (Foundations.Measurability.bridgeKernel_apply s t) measurable_const (hW ω)
  rw [show (fun _ : Path => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at h
  exact h

private theorem integrable_profile_weight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {μ : Measure Path} [IsProbabilityMeasure μ] {g : Path → NoiseSpace l}
    (hg : Measurable g) {v₀ : ℝ} (hgNorm : ∀ X, ‖g X‖ ^ 2 = v₀) (k : ℝ) :
    Integrable (fun p : Path × Ω => TailsHeight.testWeight ξ k (g p.1) p.2)
      (μ.prod P) := by
  have hmeas : Measurable (fun p : Path × Ω => TailsHeight.testWeight ξ k (g p.1) p.2) :=
    ((Foundations.Law.measurable_eval hξ hg).sub_const k).exp
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ fun X =>
      ((hξ.integrable_exp_eval (g X)).mul_const (Real.exp (-k))).congr
        (ae_of_all _ fun ω => by
          change Real.exp (ξ (g X) ω) * Real.exp (-k) = Real.exp (ξ (g X) ω - k)
          rw [sub_eq_add_neg, Real.exp_add])
  · have hq (X : Path) :
        (∫ ω, ‖TailsHeight.testWeight ξ k (g X) ω‖ ∂P) = Real.exp (v₀ / 2 - k) := by
      have heq (ω : Ω) : ‖TailsHeight.testWeight ξ k (g X) ω‖ =
          TailsHeight.testWeight ξ k (g X) ω := Real.norm_of_nonneg (Real.exp_pos _).le
      simp_rw [heq]
      rw [TailsHeight.integral_testWeight hξ, hgNorm]
    simp only [hq]
    exact integrable_const _

private theorem ae_eval_neg_sections {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {μ : Measure Path} [IsProbabilityMeasure μ] {f : Path → NoiseSpace l}
    (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ᵐ X ∂μ, ξ (-f X) ω = -ξ (f X) ω := by
  have hneg (X : Path) : ξ (-f X) =ᵐ[P] fun ω => -ξ (f X) ω := by
    have h := hξ.ae_eval_smul_add (-1) (f X) 0
    have hzero := hξ.ae_eval_smul_add 1 0 0
    filter_upwards [h, hzero] with ω hω hz
    simp only [one_smul, add_zero, one_mul] at hz
    simp only [neg_one_smul, add_zero, neg_one_mul] at hω
    linarith
  have hs : MeasurableSet {p : Ω × Path | ξ (-f p.2) p.1 = -ξ (f p.2) p.1} :=
    measurableSet_eq_fun
      ((Foundations.Law.measurable_eval hξ hf.neg).comp measurable_swap)
      (((Foundations.Law.measurable_eval hξ hf).comp measurable_swap).neg)
  exact (Measure.ae_ae_comm hs).mpr (ae_of_all _ hneg)

/-- A deterministic-prior mass is positive and finite a.s., with integrable mass
and reciprocal on the noise space. -/
public theorem lawMass_integrable_and_inv {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ) (μ : Measure Path) [IsProbabilityMeasure μ] :
    let M := lawMass η d v ξ I s t μ
    Measurable M ∧ (∀ᵐ ω ∂P, 0 < M ω ∧ M ω < ⊤) ∧
      Integrable (fun ω => (M ω).toReal) P ∧ Integrable (fun ω => ((M ω).toReal)⁻¹) P := by
  let J := I ∩ Icc s t
  have hJ : MeasurableSet J := hI.inter measurableSet_Icc
  have hJf : volume J < ⊤ :=
    ((Metric.isBounded_Icc s t).subset inter_subset_right : Bornology.IsBounded J).measure_lt_top
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let c := (volume J).toReal * pairPotential η d v 0 / 2
  let f := pathProfile η d v l J
  have hf : Measurable f := (Foundations.pathProfile η d v l hd hv hl J hJ hJf).2.1.measurable
  have hn (X : Path) : ‖f X‖ ^ 2 = 2 * c := by
    rw [pathProfile_norm_sq_eq η hd hv hdl hJ hJf]
    dsimp only [c]
    ring
  have hb (X : Path) : ‖f X‖ ≤ Real.sqrt (2 * c) := by rw [← hn X, Real.sqrt_sq_eq_abs, abs_norm]
  have hw (X : Path) (ω : Ω) : weight η d v ξ J X ω = TailsHeight.testWeight ξ c (f X) ω := by
    unfold weight TailsHeight.testWeight
    congr 2
    dsimp only [c]
    ring
  have hM := InverseMoments.measurable_lawMass (η := η) hd hv hdl hξ hI s t μ
  have hm := InverseMoments.lintegral_lawMass (η := η) hd hv hdl hξ hI s t μ
  have hpf : ∀ᵐ ω ∂P, 0 < lawMass η d v ξ I s t μ ω ∧ lawMass η d v ξ I s t μ ω < ⊤ := by
    filter_upwards [ae_lt_top hM (by rw [hm]; exact ENNReal.one_ne_top)] with ω hω
    exact ⟨InverseMoments.lawMass_pos hd hv hdl hξ hI s t μ ω, hω⟩
  have he := TailsHeight.ae_testMass_eq_lintegral (μ := μ) hξ.toIsWhiteNoise hf c _ hb
  simp_rw [← hw] at he
  change (fun ω => ENNReal.ofReal (TailsHeight.testMass ξ c μ f ω)) =ᵐ[P]
    lawMass η d v ξ I s t μ at he
  have hreal : (fun ω => (lawMass η d v ξ I s t μ ω).toReal) =ᵐ[P]
      TailsHeight.testMass ξ c μ f := by
    filter_upwards [he, hpf] with ω hω hpos
    rw [← hω, ENNReal.toReal_ofReal (by
      by_contra hneg
      rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hneg)] at hω
      exact hpos.1.ne' hω.symm)]
  refine ⟨hM, hpf, (TailsHeight.integrable_testMass hξ.toIsWhiteNoise hf c _ hb).congr hreal.symm, ?_⟩
  have hinv : Integrable (TailsHeight.testMass ξ (-c) μ (fun X => -f X)) P :=
    TailsHeight.integrable_testMass hξ.toIsWhiteNoise hf.neg (-c) (Real.sqrt (2 * c))
      (fun X => by simpa only [Pi.neg_apply, norm_neg] using hb X)
  have hWp := integrable_profile_weight (μ := μ) hξ.toIsWhiteNoise hf hn c
  have hn' (X : Path) : ‖(-f) X‖ ^ 2 = 2 * c := by simpa only [Pi.neg_apply, norm_neg] using hn X
  have hWi := integrable_profile_weight (μ := μ) hξ.toIsWhiteNoise hf.neg hn' (-c)
  have hprod := ae_eval_neg_sections (μ := μ) hξ.toIsWhiteNoise hf
  refine hinv.mono' hM.ennreal_toReal.inv.aestronglyMeasurable ?_
  filter_upwards [hreal, hpf, hWp.prod_left_ae, hWi.prod_left_ae, hprod]
    with ω hω hpos hP hQ hN
  have heq : (fun X => (TailsHeight.testWeight ξ c (f X) ω)⁻¹) =ᵐ[μ]
      fun X => TailsHeight.testWeight ξ (-c) (-f X) ω := by
    filter_upwards [hN] with X hX
    change (Real.exp (ξ (f X) ω - c))⁻¹ = Real.exp (ξ (-f X) ω - (-c))
    rw [hX, ← Real.exp_neg]
    congr 1
    ring
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg), hω, TailsHeight.testMass,
    TailsHeight.testMass, ← integral_congr_ae heq]
  exact inv_integral_le_integral_inv (fun _ => Real.exp_pos _) hP (hQ.congr heq.symm)

end KPZ.PeriodicComparison
