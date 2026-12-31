module

public import KPZ.Statements.Sec10.Comparison
import KPZ.Proofs.Sec10.Comparison.TestComparison
import KPZ.Proofs.Sec10.Comparison.MassMoments
import KPZ.Proofs.Sec10.Comparison.LogTests
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Lemma 10.1: torus and plane

The comparison uses a common prior on paths. Finite interpolation compares
the two noise laws, and the shifted logarithm test gives the positive-part
norm estimate.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open PeriodicComparison

private theorem softLog_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hm : Measurable M) (hpos : ∀ᵐ ω ∂P, 0 < M ω)
    {p : ℝ} (hp : 1 ≤ p) (u : ℝ)
    (hi : Integrable (fun ω => softLog p u (M ω) ^ p) P) :
    MemLp (fun ω => softLog p u (M ω)) (ENNReal.ofReal p) P := by
  have hs : Measurable (fun ω => softLog p u (M ω)) :=
    (Real.measurable_log.comp (hm.const_add _)).sub_const _
  have hp' : 0 < p := zero_lt_one.trans_le hp
  refine (integrable_norm_rpow_iff hs.aestronglyMeasurable (by simp [hp']) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp'.le]
  exact hi.congr (hpos.mono fun ω hω => by
    dsimp only
    rw [Real.norm_of_nonneg ((le_max_right _ _).trans (softLog_bounds hp u hω).1)])

private theorem softLog_norm_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hm : Measurable M) (hpos : ∀ᵐ ω ∂P, 0 < M ω)
    {p : ℝ} (hp : 1 ≤ p) (u : ℝ)
    (hi : Integrable (fun ω => softLog p u (M ω) ^ p) P) :
    eLpNorm (fun ω => softLog p u (M ω)) (ENNReal.ofReal p) P ^ p =
      ENNReal.ofReal (∫ ω, softLog p u (M ω) ^ p ∂P) := by
  let S (ω : Ω) := softLog p u (M ω)
  have hs : Measurable S := (Real.measurable_log.comp (hm.const_add _)).sub_const _
  have hSn : ∀ᵐ ω ∂P, 0 ≤ S ω :=
    hpos.mono fun ω hω => (le_max_right _ _).trans (softLog_bounds hp u hω).1
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hnorm := eLpNorm_norm_rpow (μ := P) (p := 1) S hs.aestronglyMeasurable hp'
  rw [one_mul] at hnorm
  have he : (fun ω => ‖S ω‖ ^ p) =ᵐ[P] fun ω => S ω ^ p :=
    hSn.mono fun ω hω => by dsimp only; rw [Real.norm_of_nonneg hω]
  rw [← hnorm, eLpNorm_congr_ae he, eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (hSn.mono fun _ h => Real.rpow_nonneg h _)]
  exact lintegral_congr_ae (hSn.mono fun ω h => by
    change ‖S ω ^ p‖ₑ = ENNReal.ofReal (S ω ^ p)
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg h _)])

private theorem positivePart_norm_comparison {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {M₁ : Ω₁ → ℝ} {M₂ : Ω₂ → ℝ} (hm₁ : Measurable M₁) (hm₂ : Measurable M₂)
    (hp₁ : ∀ᵐ ω ∂P₁, 0 < M₁ ω) (hp₂ : ∀ᵐ ω ∂P₂, 0 < M₂ ω)
    {p : ℝ} (hp : 1 ≤ p) (u : ℝ)
    (hi₁ : Integrable (fun ω => softLog p u (M₁ ω) ^ p) P₁)
    (hi₂ : Integrable (fun ω => softLog p u (M₂ ω) ^ p) P₂)
    (hle : (∫ ω, softLog p u (M₂ ω) ^ p ∂P₂) ≤ ∫ ω, softLog p u (M₁ ω) ^ p ∂P₁) :
    let V₁ := fun ω => max (Real.log (M₁ ω) - u) 0
    let V₂ := fun ω => max (Real.log (M₂ ω) - u) 0
    MemLp V₂ (ENNReal.ofReal p) P₂ ∧ MemLp V₁ (ENNReal.ofReal p) P₁ ∧
      eLpNorm V₂ (ENNReal.ofReal p) P₂ ≤ eLpNorm V₁ (ENNReal.ofReal p) P₁ + ENNReal.ofReal (p + 1) := by
  let V₁ := fun ω => max (Real.log (M₁ ω) - u) 0
  let V₂ := fun ω => max (Real.log (M₂ ω) - u) 0
  let S₁ := fun ω => softLog p u (M₁ ω)
  let S₂ := fun ω => softLog p u (M₂ ω)
  let q := ENNReal.ofReal p
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hq : 1 ≤ q := by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hS₁ : MemLp S₁ q P₁ := softLog_memLp hm₁ hp₁ hp u hi₁
  have hS₂ : MemLp S₂ q P₂ := softLog_memLp hm₂ hp₂ hp u hi₂
  have hV₁ : AEStronglyMeasurable V₁ P₁ := ((hm₁.log.sub_const _).max measurable_const).aestronglyMeasurable
  have hV₂ : AEStronglyMeasurable V₂ P₂ := ((hm₂.log.sub_const _).max measurable_const).aestronglyMeasurable
  have hVS₁ : ∀ᵐ ω ∂P₁, ‖V₁ ω‖ ≤ S₁ ω := hp₁.mono fun ω hω => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact (softLog_bounds hp u hω).1
  have hVS₂ : ∀ᵐ ω ∂P₂, ‖V₂ ω‖ ≤ S₂ ω := hp₂.mono fun ω hω => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact (softLog_bounds hp u hω).1
  refine ⟨hS₂.mono' hV₂ hVS₂, hS₁.mono' hV₁ hVS₁, ?_⟩
  have hs : eLpNorm S₂ q P₂ ≤ eLpNorm S₁ q P₁ := by
    apply (ENNReal.rpow_le_rpow_iff hp').mp
    rw [softLog_norm_pow hm₂ hp₂ hp u hi₂, softLog_norm_pow hm₁ hp₁ hp u hi₁]
    exact ENNReal.ofReal_le_ofReal hle
  have hnorm : eLpNorm (fun _ : Ω₁ => p + 1) q P₁ = ENNReal.ofReal (p + 1) := by
    rw [eLpNorm_const (p + 1) hq0 (IsProbabilityMeasure.ne_zero P₁)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg (by linarith : 0 ≤ p + 1)]
  calc
    _ ≤ eLpNorm S₂ q P₂ := eLpNorm_mono_ae_real hV₂ hVS₂
    _ ≤ eLpNorm S₁ q P₁ := hs
    _ ≤ eLpNorm (V₁ + fun _ => p + 1) q P₁ := by
      apply eLpNorm_mono_ae_real hS₁.aestronglyMeasurable
      filter_upwards [hp₁] with ω hω
      obtain ⟨hlo, hup⟩ := softLog_bounds hp u hω
      rw [Real.norm_of_nonneg ((le_max_right _ _).trans hlo)]
      exact hup
    _ ≤ _ := (eLpNorm_add_le hq).trans_eq (by rw [hnorm])

/-- Lemma 10.1. -/
public theorem periodicMassComparison : PeriodicMassComparison.Stmt := by
  intro η p hp l hlt Ωl _ Pl _ ξl hξl Ω _ P _ ξ hξ d v hd hv hdl s t _ I hI ν hν
  dsimp only
  let : IsProbabilityMeasure ν := hν
  have hIm : MeasurableSet I := by
    obtain ⟨J, hJ, rfl⟩ := hI
    exact MeasurableSet.sUnion J.finite_toSet.countable (fun K hK => (hJ K hK).1.measurableSet)
  let μ := bridgeKernel s t ∘ₘ ν
  let : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hJb : Bornology.IsBounded (I ∩ Icc s t) := (Metric.isBounded_Icc s t).subset inter_subset_right
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  rw [mass_const_eq_lawMass ν
      (Foundations.Measurability.measurable_weight_path η hd hv hl hξl.measurable_uncurry
        (hIm.inter measurableSet_Icc) hJb),
    mass_const_eq_lawMass ν
      (Foundations.Measurability.measurable_weight_path η hd hv ENNReal.zero_lt_top hξ.measurable_uncurry
        (hIm.inter measurableSet_Icc) hJb)]
  obtain ⟨hm₁, hp₁, _, _⟩ := lawMass_integrable_and_inv (η := η) hξ hd hv le_top hIm s t μ
  obtain ⟨hm₂, hp₂, _, _⟩ := lawMass_integrable_and_inv (η := η) hξl hd hv hdl hIm s t μ
  have htests (φ : ℝ → ℝ) (C : ℝ) (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
      (hc : ConcaveOn ℝ (Ioi 0) φ)
      (hg : ∀ z > 0, |φ z| + z * |deriv φ z| + z ^ 2 * |deriv (deriv φ) z| ≤
        C * (1 + z + |Real.log z|)) :=
    lawMass_test_comparison (η := η) hξ hξl hd hv hdl hlt hIm s t μ hφ hc
      (fun z hz => (by
        have h₁ := mul_nonneg hz.le (abs_nonneg (deriv φ z))
        have h₂ := mul_nonneg (sq_nonneg z) (abs_nonneg (deriv (deriv φ) z))
        linarith only [h₁, h₂] : |φ z| ≤ _).trans (hg z hz))
  have hlog := htests Real.log 2 log_test.1 log_test.2.1 log_test.2.2
  refine ⟨hp₂, hp₁, htests, hlog.1, hlog.2.1, hlog.2.2, ?_⟩
  intro u
  obtain ⟨C, hφ, hc, hg⟩ := softLog_power_test hp u
  obtain ⟨hi₂, hi₁, hle⟩ := htests (fun z => softLog p u z ^ p) C hφ hc hg
  exact positivePart_norm_comparison hm₁.ennreal_toReal hm₂.ennreal_toReal
    (hp₁.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne)
    (hp₂.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne) hp u hi₁ hi₂ hle

end KPZ
