module

public import Phi44Eps.Proofs.S1112.Limit.Cutoff
public import Phi44Eps.Statements.Foundations.FndA.Convergence
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S1112.Moments.RemoveCutoff
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-! Joint convergence from the scalar Laplace transforms (paper line 3839),
including convergence for the fields with a cutoff (line 3846). -/

public section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingLimit

open ScalingMoments

variable {ι : Type} [Fintype ι]

private theorem common_cube (f : ι → Space → ℝ) (hf : ∀ i, IsCc (f i)) :
    ∃ a : ℝ, ∀ i, SupportedInCube a (f i) := by
  classical
  choose a ha using fun i => test_bounds (hf i)
  refine ⟨∑ i, |a i|, fun i x ⟨j, hj⟩ => (ha i).2.1 x ⟨j, ?_⟩⟩
  exact ((le_abs_self (a i)).trans (single_le_sum (fun k _ => abs_nonneg (a k)) (mem_univ i))).trans_lt hj

theorem rescaledField_continuous {ε R : ℝ} (hR : 1 ≤ R) {f : Space → ℝ} (hf : IsCc f) :
    Continuous (rescaledField ε R f) := by
  obtain ⟨a, -, ha, -⟩ := test_bounds hf
  rw [show rescaledField ε R f = linearSum (testBox a R) (unitSource ε R f) from funext (rescaledField_eq ha hR)]
  exact (GrowingSource.isLocal_linearSum _ _).continuous

theorem rescaledField_linear {ε R : ℝ} (hR : 1 ≤ R) (f : ι → Space → ℝ)
    (hf : ∀ i, IsCc (f i)) (t : ι → ℝ) (φ : Field) :
    rescaledField ε R (fun x => ∑ i, t i * f i x) φ = ∑ i, t i * rescaledField ε R (f i) φ := by
  classical
  obtain ⟨a, ha⟩ := common_cube f hf
  have ha' : SupportedInCube a (fun x => ∑ i, t i * f i x) := fun x hx =>
    sum_eq_zero fun i _ => by rw [ha i x hx, mul_zero]
  rw [rescaledField_eq ha' hR]
  simp only [rescaledField_eq (ha _) hR, linearSum, unitSource, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

/-- A finite family of averages of a field with exponential moments has exponential moments. -/
theorem joint_expMoments {ε R : ℝ} {μ : Measure Field} (hμ : HasExpMoments μ) (hR : 1 ≤ R)
    (f : ι → Space → ℝ) (hf : ∀ i, IsCc (f i)) :
    HasExpMoments (μ.map fun φ i => rescaledField ε R (f i) φ) := by
  classical
  let V : Field → ι → ℝ := fun φ i => rescaledField ε R (f i) φ
  have hV : Measurable V := Measurable.of_eval fun i => (rescaledField_continuous hR (hf i)).measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 hμ.1, fun s C => ?_⟩
  have hc : Continuous fun y : ι → ℝ => Real.exp (C * ∑ i ∈ s, |y i|) := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable hV.aemeasurable).2 ?_
  obtain ⟨a, ha⟩ := common_cube f hf
  let S := testBox a R
  let B (i : ι) := ∑ x ∈ S, |unitSource ε R (f i) x|
  have bound (φ : Field) (i : ι) : |V φ i| ≤ B i * ∑ x ∈ S, |φ x| := by
    change |rescaledField ε R (f i) φ| ≤ _
    rw [rescaledField_eq (ha i) hR, linearSum, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun z _ => abs_nonneg (unitSource ε R (f i) z)) hx) (abs_nonneg _)
  let D := |C| * ∑ i ∈ s, B i
  refine (hμ.2 S D).mono' (hc.measurable.comp hV).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
  apply Real.exp_le_exp.2
  calc C * ∑ i ∈ s, |V φ i| ≤ |C| * ∑ i ∈ s, |V φ i| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ |C| * ∑ i ∈ s, (B i * ∑ x ∈ S, |φ x|) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => bound φ i) (abs_nonneg _)
    _ = D * ∑ x ∈ S, |φ x| := by
      rw [← sum_mul]
      exact (mul_assoc _ _ _).symm

theorem critical_expMoments {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞}
    (hg : 0 < g) : HasExpMoments (criticalLaw ε g) :=
  (absQuadratic_le hε (susceptibilityThresholdDivergence ε hε g hg).1 le_rfl ∅ 0).1

theorem cut_expMoments {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞}
    (hg : 0 < g) {r : ℝ} (hr : 0 < r) : HasExpMoments (criticalCutLaw ε g r 0) := by
  have hgb := (susceptibilityThresholdDivergence ε hε g hg).1
  have hJ := LatticeChain.isInteractionKernel_cut hε (criticalMass ε g) hr
  exact Sources.hasExpMoments_freeState (freeStateLimit g (-criticalMass ε g) _ hgb hJ).1

theorem laplace_map {ε R : ℝ} (hR : 1 ≤ R) (μ : Measure Field) (f : ι → Space → ℝ)
    (hf : ∀ i, IsCc (f i)) (t : ι → ℝ) :
    ∫ y, Real.exp (∑ i, t i * y i) ∂(μ.map fun φ i => rescaledField ε R (f i) φ) =
      ∫ φ, Real.exp (rescaledField ε R (fun x => ∑ i, t i * f i x) φ) ∂μ := by
  have hm : Measurable (fun (φ : Field) i => rescaledField ε R (f i) φ) :=
    Measurable.of_eval fun i => (rescaledField_continuous hR (hf i)).measurable
  rw [integral_map hm.aemeasurable (by fun_prop : Continuous (fun y : ι → ℝ => Real.exp (∑ i, t i * y i))).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun φ => congrArg Real.exp (rescaledField_linear hR f hf t φ).symm)

theorem exp_integrable {ε R : ℝ} {μ : Measure Field} (hμ : HasExpMoments μ)
    (hR : 1 ≤ R) {f : Space → ℝ} (hf : IsCc f) :
    Integrable (fun φ => Real.exp (rescaledField ε R f φ)) μ := by
  obtain ⟨a, -, ha, -⟩ := test_bounds hf
  simp only [rescaledField_eq ha hR]
  exact (GrowingSource.isLocal_exp_linearSum _ _).integrable hμ

theorem weak_of_moments {X κ : Type} [Fintype X] {μ : κ → Measure (X → ℝ)}
    {l : Filter κ} {ν : Measure (X → ℝ)} (hν : IsProbabilityMeasure ν)
    (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) (h : ConvergesWithMoments μ l ν) :
    Tendsto (fun i => toFinite (μ i)) l (𝓝 (⟨ν, inferInstance⟩ : FiniteMeasure (X → ℝ))) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
  let C := max 1 ‖F‖
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hF : ExpBounded F := ⟨C, fun z => (F.norm_coe_le_norm z).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by positivity))))⟩
  refine (h F F.continuous hF).2.2.congr' ?_
  filter_upwards [hμ] with i hi
  have hfin : IsFiniteMeasure (μ i) := inferInstance
  have ht : toFinite (μ i) = ⟨μ i, hfin⟩ := dite_eq_left hfin
  rw [ht]
  rfl

/-- Line 3837, with the integrability and positivity needed to exponentiate. -/
theorem all_log_limits {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    {C : ℝ → ℝ} {R₀ : ℝ}
    (hcut : ∀ g : ℝ≥0∞, 0 < g → ∀ (a : ℝ) (f : Space → ℝ), 1 ≤ a → IsCc f →
      SupportedInCube a f → (∀ x, |f x| ≤ a) → ∀ R ℓ : ℝ, 1 ≤ R → 1 ≤ ℓ → R₀ ≤ ℓ * R →
        |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) -
          Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalCutLaw ε g (ℓ * R) 0)| ≤
          C a * ℓ ^ (-((3 - alphaExp ε) / 2)))
    (hW : ∀ g : ℝ≥0∞, 0 < g → ∀ q, IsCc q →
      Tendsto (fun R : ℝ => runningW ε g (criticalMass ε g) R q) atTop (𝓝 (fixedW ε q))) :
    ∀ f, IsCc f → ∃ w : ℝ,
      (∀ g : ℝ≥0∞, 0 < g → Tendsto (fun R : ℝ => ∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g)
        atTop (𝓝 (Real.exp w))) ∧
      Tendsto (fun ℓ : ℝ => fixedW ε (dilateTest ε ℓ⁻¹ f)) atTop (𝓝 w) := by
  intro f hf
  obtain ⟨a, ha, hfa, hM⟩ := test_bounds hf
  obtain ⟨w, hw, hlim⟩ := log_limits hε hf (fun g hg => hcut g hg a f ha hf hfa hM) hW
  refine ⟨w, fun g hg => ((Real.continuous_exp.tendsto w).comp (hw g hg)).congr' ?_, hlim⟩
  have hE := critical_expMoments hε hg
  have hP := hE.1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact Real.exp_log (integral_exp_pos (exp_integrable hE hR hf))

/-- The limit law of every critical family, with all exponential moments, is the literal law. -/
theorem critical_joint_limits {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hL : ∀ f, IsCc f → ∃ w : ℝ, ∀ g : ℝ≥0∞, 0 < g →
      Tendsto (fun R : ℝ => ∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) atTop (𝓝 w))
    (f : ι → Space → ℝ) (hf : ∀ i, IsCc (f i)) :
    HasExpMoments (scalingLaw ε f) ∧ ∀ g : ℝ≥0∞, 0 < g →
      ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R f) atTop (scalingLaw ε f) := by
  have hE (g : ℝ≥0∞) (hg : 0 < g) : ∀ᶠ R in atTop, HasExpMoments (rescaledLaw ε g R f) :=
    (eventually_ge_atTop 1).mono fun R hR => joint_expMoments (critical_expMoments hε hg) hR f hf
  have hLap (t : ι → ℝ) : ∃ w : ℝ, ∀ g : ℝ≥0∞, 0 < g →
      Tendsto (fun R : ℝ => ∫ y, Real.exp (∑ i, t i * y i) ∂rescaledLaw ε g R f) atTop (𝓝 w) := by
    obtain ⟨w, hw⟩ := hL _ (isCc_linear f hf t)
    refine ⟨w, fun g hg => (hw g hg).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (laplace_map hR (criticalLaw ε g) f hf t).symm
  obtain ⟨ν, hν, hconv, -⟩ := convergenceFromLaplace ι ℝ atTop (fun R => rescaledLaw ε 1 R f)
    (hE 1 one_pos) (fun t => (hLap t).imp fun _ h => h 1 one_pos)
  have hP := hν.1
  have hνeq : scalingLaw ε f = ν := by
    have H := weak_of_moments hP ((hE 1 one_pos).mono fun _ h => h.1) hconv
    rw [scalingLaw, H.limUnder_eq]
    rfl
  rw [hνeq]
  refine ⟨hν, fun g hg => ?_⟩
  obtain ⟨ν', hν', hconv', huniq'⟩ := convergenceFromLaplace ι ℝ atTop (fun R => rescaledLaw ε g R f)
    (hE g hg) (fun t => (hLap t).imp fun _ h => h g hg)
  have heq := huniq' ν hν (fun t => ?_)
  · rwa [heq]
  · obtain ⟨w, hw⟩ := hLap t
    have hF : ExpBounded (fun y : ι → ℝ => Real.exp (∑ i, t i * y i)) := Convergence.linear_expBound t
    have he := tendsto_nhds_unique (hconv _ (by fun_prop) hF).2.2 (hw 1 one_pos)
    rw [he]
    exact hw g hg

end Phi44Eps.Proofs.ScalingLimit
