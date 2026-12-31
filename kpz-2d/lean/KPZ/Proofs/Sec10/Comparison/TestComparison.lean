module

public import KPZ.Statements.PathMass
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
import KPZ.Proofs.Sec10.Comparison.BoundedComparison
import KPZ.Proofs.Sec10.Comparison.MassMoments
import KPZ.Proofs.Sec10.Comparison.ScalarApproximation
import KPZ.Proofs.Sec08.InverseMoments.Mass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KPZ.Proofs.Common.Moments

/-! # Comparison for the unbounded tests of Lemma 10.1

Pass from the bounded tests to the original test using the two integrable
envelopes given by its growth bound and its tangent at 1.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.PeriodicComparison

private theorem integrable_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hm : Measurable M) (hpos : ∀ᵐ ω ∂P, 0 < M ω)
    (hi : Integrable M P) (hj : Integrable (fun ω => (M ω)⁻¹) P)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z > 0, |φ z| ≤ C * (1 + z + |Real.log z|)) :
    Integrable (fun ω => φ (M ω)) P := by
  classical
  have hmeas : AEStronglyMeasurable (fun ω => φ (M ω)) P := by
    have hh := hφ.measurable_piecewise (g := fun _ => 0)
      continuousOn_const measurableSet_Ioi
    refine (hh.comp hm).aestronglyMeasurable.congr ?_
    filter_upwards [hpos] with ω hω
    exact piecewise_eq_of_mem (s := Ioi 0) _ _ hω
  refine ((((integrable_const (1 : ℝ)).add hi).add (hi.add hj)).const_mul C).mono' hmeas ?_
  filter_upwards [hpos] with ω hω
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact (hb _ hω).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (KPZ.abs_log_le_add_inv hω) _) hC)

private theorem test_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hm : Measurable M)
    (hpos : ∀ᵐ ω ∂P, 0 < M ω) (hi : Integrable M P)
    {φ : ℝ → ℝ} (hφ : Integrable (fun ω => φ (M ω)) P)
    {U : ℕ → ℝ → ℝ} (hU : ∀ n, Continuous (U n)) (A B : ℕ → ℝ)
    {a b : ℝ}
    (hbound : ∀ n z, 0 < z → φ z ≤ U n z + (A n + B n * z) ∧
      U n z + (A n + B n * z) ≤ a + b * (z - 1))
    (hlim : ∀ z > 0, ∀ᶠ n in atTop, U n z + (A n + B n * z) = φ z) :
    Tendsto (fun n => ∫ ω, U n (M ω) + (A n + B n * M ω) ∂P) atTop
      (𝓝 (∫ ω, φ (M ω) ∂P)) := by
  have ht : Integrable (fun ω => a + b * (M ω - 1)) P :=
    (integrable_const a).add ((hi.sub (integrable_const 1)).const_mul b)
  refine tendsto_integral_of_dominated_convergence
    (fun ω => |φ (M ω)| + |a + b * (M ω - 1)|) (fun n => ?_)
    (hφ.abs.add ht.abs) (fun n => ?_) ?_
  · exact (((hU n).measurable.comp hm).add (measurable_const.add (hm.const_mul _))).aestronglyMeasurable
  · filter_upwards [hpos] with ω hω
    obtain ⟨hlo, hup⟩ := hbound n (M ω) hω
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hlo, neg_abs_le (φ (M ω)), abs_nonneg (a + b * (M ω - 1))],
      by linarith only [hup, le_abs_self (a + b * (M ω - 1)), abs_nonneg (φ (M ω))]⟩
  · exact hpos.mono fun ω hω => tendsto_const_nhds.congr' ((hlim (M ω) hω).mono fun _ h => h.symm)

private theorem integral_of_test_add_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Integrable M P) (hmean : ∫ ω, M ω ∂P = 1)
    {f : Ω → ℝ} (hf : Integrable f P) (a b : ℝ) :
    (∫ ω, f ω + (a + b * M ω) ∂P) = (∫ ω, f ω ∂P) + (a + b) := by
  have hab : Integrable (fun ω => a + b * M ω) P :=
    (integrable_const a).add (hM.const_mul b)
  rw [integral_add hf hab, integral_add (integrable_const a) (hM.const_mul b),
    integral_const_mul, hmean, mul_one]
  simp only [integral_const, probReal_univ, one_smul]

public theorem lawMass_test_comparison {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {ξ₁ : NoiseSpace ⊤ → Ω₁ → ℝ} {ξ₂ : NoiseSpace l → Ω₂ → ℝ}
    (hξ₁ : IsRegularWhiteNoise ⊤ ξ₁ P₁) (hξ₂ : IsRegularWhiteNoise l ξ₂ P₂)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ) (μ : Measure Path) [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {C : ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hconc : ConcaveOn ℝ (Ioi 0) φ)
    (hb : ∀ z > 0, |φ z| ≤ C * (1 + z + |Real.log z|)) :
    Integrable (fun ω => φ (lawMass η d v ξ₂ I s t μ ω).toReal) P₂ ∧
      Integrable (fun ω => φ (lawMass η d v ξ₁ I s t μ ω).toReal) P₁ ∧
      (∫ ω, φ (lawMass η d v ξ₂ I s t μ ω).toReal ∂P₂) ≤
        ∫ ω, φ (lawMass η d v ξ₁ I s t μ ω).toReal ∂P₁ := by
  obtain ⟨U, D, Q, K, C', A, B, hU, hbound, hlim⟩ := exists_bounded_concave_approximation hφ hconc
  let M₁ (ω : Ω₁) := (lawMass η d v ξ₁ I s t μ ω).toReal
  let M₂ (ω : Ω₂) := (lawMass η d v ξ₂ I s t μ ω).toReal
  obtain ⟨hm₁, hp₁, hi₁, hj₁⟩ := lawMass_integrable_and_inv (η := η) hξ₁ hd hv le_top hI s t μ
  obtain ⟨hm₂, hp₂, hi₂, hj₂⟩ := lawMass_integrable_and_inv (η := η) hξ₂ hd hv hdl hI s t μ
  have hp₁' : ∀ᵐ ω ∂P₁, 0 < M₁ ω := hp₁.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne
  have hp₂' : ∀ᵐ ω ∂P₂, 0 < M₂ ω := hp₂.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne
  have hC : 0 ≤ C := by
    have hh := hb 1 one_pos
    rw [Real.log_one, abs_zero, add_zero] at hh
    linarith only [hh, abs_nonneg (φ 1)]
  have hφ₁ := integrable_test hm₁.ennreal_toReal hp₁' hi₁ hj₁ hφ.continuousOn hC hb
  have hφ₂ := integrable_test hm₂.ennreal_toReal hp₂' hi₂ hj₂ hφ.continuousOn hC hb
  refine ⟨hφ₂, hφ₁, ?_⟩
  have hmean₁ : ∫ ω, M₁ ω ∂P₁ = 1 := by
    dsimp only [M₁]
    rw [integral_toReal hm₁.aemeasurable (hp₁.mono fun _ h => h.2),
      InverseMoments.lintegral_lawMass hd hv le_top hξ₁ hI s t μ, ENNReal.toReal_one]
  have hmean₂ : ∫ ω, M₂ ω ∂P₂ = 1 := by
    dsimp only [M₂]
    rw [integral_toReal hm₂.aemeasurable (hp₂.mono fun _ h => h.2),
      InverseMoments.lintegral_lawMass hd hv hdl hξ₂ hI s t μ, ENNReal.toReal_one]
  have hUcont (n : ℕ) : Continuous (U n) := (hU n).2.1.continuous
  refine le_of_tendsto_of_tendsto' (test_tendsto hm₂.ennreal_toReal hp₂' hi₂ hφ₂ hUcont A B hbound hlim)
    (test_tendsto hm₁.ennreal_toReal hp₁' hi₁ hφ₁ hUcont A B hbound hlim) ?_
  intro n
  obtain ⟨hC', hLip, hsm, hval, h₁, h₂, hneg, hgrowth⟩ := hU n
  have hj {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {M : Ω → ℝ} (hm : Measurable M) : Integrable (fun ω => U n (M ω)) P :=
    (integrable_const (C' n)).mono' ((hUcont n).measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hval (M ω))
  rw [integral_of_test_add_affine hi₂ hmean₂ (hj (P := P₂) hm₂.ennreal_toReal),
    integral_of_test_add_affine hi₁ hmean₁ (hj (P := P₁) hm₁.ennreal_toReal)]
  exact add_le_add_left
    (bounded_lawMass_comparison (η := η) hξ₁.toIsWhiteNoise hξ₂.toIsWhiteNoise hd hv hdl hlt hI s t μ
      hsm hLip hC' hval h₁ h₂ hneg hgrowth) _

end KPZ.PeriodicComparison
