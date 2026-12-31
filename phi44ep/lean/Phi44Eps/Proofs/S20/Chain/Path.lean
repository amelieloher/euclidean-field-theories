module

public import Phi44Eps.Defs.S9.Chain
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The noise of the observations as a random continuous path

Paper `paper/phi44eps.tex`, lines 8660 and 8681: the functionals of the section depend on the observations at a compact interval of lengths, and they grow polynomially in the supremum norm. Here a Gaussian noise `ζ` on `[r,u₁]` is read as a
random element `V` of `C([0,1])`, `V(t) = ζ_{r + t(u₁ - r)}` almost surely (`exists_path`). Its law is Gaussian: a continuous linear functional of `V` is the limit of its values on the Bernstein polynomials of `V`, and an almost sure limit of
centred Gaussian variables is Gaussian. So all moments of the supremum are finite by Fernique's theorem. `V` is independent of every variable that is independent of the noise.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.LowerChainPath

variable {X Ω : Type} [Fintype X] [MeasurableSpace Ω] {P : Measure Ω}

/-- An almost sure limit of centred Gaussian variables is Gaussian. -/
private theorem hasGaussianLaw_of_tendsto [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hZ : ∀ n, HasGaussianLaw (Z n) P) (h0 : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) : HasGaussianLaw Y P := by
  have mY : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hZ n).aemeasurable) hl
  have hPY : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff mY).2 inferInstance
  have hZc (n : ℕ) (θ : ℝ) : charFun (P.map (Z n)) θ = ((Real.exp (-(Var[Z n; P] * θ ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [(hZ n).map_eq_gaussianReal, h0, charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]
    push_cast
    congr 1
    ring
  have hlim (θ : ℝ) : Tendsto (fun n => ((Real.exp (-(Var[Z n; P] * θ ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 (charFun (P.map Y) θ)) := by
    simp only [← hZc]
    simp only [charFun_apply_real]
    rw [integral_map mY (by fun_prop)]
    simp_rw [fun n => integral_map (hZ n).aemeasurable (f := fun x : ℝ => Complex.exp (θ * x * Complex.I)) (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I)).comp_aestronglyMeasurable (hZ n).aemeasurable.aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hl] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I)).tendsto _).comp hω
  have hre (θ : ℝ) : Tendsto (fun n => Real.exp (-(Var[Z n; P] * θ ^ 2 / 2))) atTop (𝓝 (charFun (P.map Y) θ).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp (hlim θ)
  -- the characteristic function of the limit is not zero near the origin
  obtain ⟨θ, hθ, hpos⟩ : ∃ θ : ℝ, θ ≠ 0 ∧ 0 < (charFun (P.map Y) θ).re := by
    have hc : ContinuousAt (fun θ => (charFun (P.map Y) θ).re) 0 := (Complex.continuous_re.comp continuous_charFun).continuousAt
    have h1 : 0 < (charFun (P.map Y) 0).re := by simp
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h1))
    exact ⟨δ / 2, by positivity, h (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)⟩
  have hθ2 : 0 < θ ^ 2 := by positivity
  let v : ℝ := -Real.log (charFun (P.map Y) θ).re * 2 / θ ^ 2
  have hv : Tendsto (fun n => Var[Z n; P]) atTop (𝓝 v) := by
    have h := (((Real.continuousAt_log hpos.ne').tendsto.comp (hre θ)).neg.mul_const 2).div_const (θ ^ 2)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Real.log_exp]
    field_simp
  have hv0 : 0 ≤ v := ge_of_tendsto' hv fun n => variance_nonneg _ _
  have hlaw : P.map Y = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun η => ?_)
    refine tendsto_nhds_unique (hlim η) ?_
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hv0]
    have h := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((hv.mul_const (η ^ 2)).div_const 2).neg)
    have e : Complex.exp (η * (0 : ℝ) * Complex.I - (v : ℂ) * η ^ 2 / 2) = ((Real.exp (-(v * η ^ 2 / 2)) : ℝ) : ℂ) := by
      push_cast
      congr 1
      ring
    rw [e]
    exact h
  exact ⟨mY, by rw [hlaw]; infer_instance⟩

/-- A random path with jointly Gaussian centred values has a Gaussian law on `C([0,1])`. -/
private theorem isGaussian_path [DecidableEq X] {V : Ω → C(unitInterval, X → ℝ)} (hV : Measurable V) (hG : IsGaussianProcess (fun (p : unitInterval × X) ω => V ω p.1 p.2) P)
    (h0 : ∀ t x, ∫ ω, V ω t x ∂P = 0) : IsGaussian (P.map V) := by
  have hP := hG.isProbabilityMeasure
  refine isGaussian_of_isGaussian_map fun Λ => ?_
  rw [Measure.map_map Λ.continuous.measurable hV]
  let a (n : ℕ) (q : Fin (n + 1) × X) : ℝ := Λ (bernstein n q.1 • ContinuousMap.const unitInterval (Pi.single q.2 1))
  let Z (n : ℕ) (ω : Ω) : ℝ := ∑ q : Fin (n + 1) × X, a n q • V ω (bernstein.z q.1) q.2
  have hZe (n : ℕ) (ω : Ω) : Z n ω = Λ (bernsteinApproximation n (V ω)) := by
    simp only [Z]
    rw [bernsteinApproximation, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : bernstein n k • ContinuousMap.const unitInterval (V ω (bernstein.z k)) =
        ∑ x, V ω (bernstein.z k) x • (bernstein n k • ContinuousMap.const unitInterval (Pi.single x 1 : X → ℝ)) := by
      ext t y
      simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hZG (n : ℕ) : HasGaussianLaw (Z n) P :=
    ((hG.comp_right fun q : Fin (n + 1) × X => (bernstein.z q.1, q.2)).smul (a n)).hasGaussianLaw_fun_sum
  have hZ0 (n : ℕ) : ∫ ω, Z n ω ∂P = 0 := by
    have hi (q : Fin (n + 1) × X) : Integrable (fun ω => a n q • V ω (bernstein.z q.1) q.2) P :=
      ((hG.hasGaussianLaw_eval (bernstein.z q.1, q.2)).memLp_two.integrable one_le_two).smul (a n q)
    simp only [Z]
    rw [integral_finsetSum _ fun q _ => hi q]
    exact Finset.sum_eq_zero fun q _ => by rw [integral_smul, h0, smul_zero]
  refine (hasGaussianLaw_of_tendsto hZG hZ0 (.of_forall fun ω => ?_)).isGaussian_map
  simp only [hZe]
  exact (Λ.continuous.tendsto _).comp (bernsteinApproximation_uniform (V ω))

/-- The point `r + t (u₁ - r)` of the interval `[r,u₁]`. -/
@[expose] def seg (r u₁ t : ℝ) : ℝ := r + t * (u₁ - r)

theorem seg_mem {r u₁ : ℝ} (h : r ≤ u₁) (t : unitInterval) : seg r u₁ t ∈ Icc r u₁ := by
  have h1 := t.2.1
  have h2 := t.2.2
  constructor <;> unfold seg <;> nlinarith

theorem continuous_seg (r u₁ : ℝ) : Continuous fun t : unitInterval => seg r u₁ t := by
  unfold seg
  fun_prop

/-- **The noise as a random continuous path**, with all moments of the supremum. -/
theorem exists_path {S : Set ℝ} {C : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ} (hn : IsGaussianNoise S C ζ P) (hm : ∀ s ∈ S, Measurable (ζ s)) {r u₁ : ℝ} (hr : r ≤ u₁)
    (hS : Icc r u₁ ⊆ S) :
    ∃ V : Ω → C(unitInterval, X → ℝ), Measurable V ∧ (∀ᵐ ω ∂P, ∀ t : unitInterval, V ω t = ζ (seg r u₁ t) ω) ∧ (∀ n : ℕ, Integrable (fun ω => ‖V ω‖ ^ n) P) ∧
      ∀ {E : Type} [MeasurableSpace E] {W : Ω → E}, IndepFun W (obsPath ζ S) P → IndepFun W V P := by
  classical
  have hP := hn.gaussian.isProbabilityMeasure
  obtain ⟨G, hG, hGm, hGc⟩ := hn.continuous.exists_measurable_mem
  have hc (ω : Ω) (hω : ω ∈ G) : Continuous fun t : unitInterval => ζ (seg r u₁ t) ω :=
    continuous_pi fun x => (hGc ω hω x).comp_continuous (continuous_seg r u₁) fun t => hS (seg_mem hr t)
  let V : Ω → C(unitInterval, X → ℝ) := fun ω => if hω : ω ∈ G then ⟨_, hc ω hω⟩ else 0
  have hVe (ω : Ω) (hω : ω ∈ G) (t : unitInterval) : V ω t = ζ (seg r u₁ t) ω := by simp only [V, dite_eq_left hω]; rfl
  have hV : Measurable V := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have e : (fun ω => V ω t) = fun ω => if ω ∈ G then ζ (seg r u₁ t) ω else 0 := by
      funext ω
      by_cases hω : ω ∈ G
      · rw [hVe ω hω, ite_eq_left hω]
      · simp only [V, dite_eq_right hω, ite_eq_right hω]
        rfl
    rw [e]
    exact Measurable.ite hGm (hm _ (hS (seg_mem hr t))) measurable_const
  have hae : ∀ᵐ ω ∂P, ∀ t : unitInterval, V ω t = ζ (seg r u₁ t) ω := by
    filter_upwards [hG] with ω hω
    exact hVe ω hω
  have hVG : IsGaussian (P.map V) := by
    refine isGaussian_path hV ?_ fun t x => ?_
    · refine (hn.gaussian.comp_right fun p : unitInterval × X => ((⟨seg r u₁ p.1, hS (seg_mem hr p.1)⟩ : S), p.2)).congr fun p => ?_
      filter_upwards [hae] with ω hω
      exact (congrFun (hω p.1) p.2).symm
    · rw [← hn.mean_zero _ (hS (seg_mem hr t)) x]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [hω t]
  refine ⟨V, hV, hae, fun n => ?_, fun {E} _ {W} hW => ?_⟩
  · have h1 := (IsGaussian.memLp_id (P.map V) (n : ℝ≥0∞) (ENNReal.natCast_ne_top n)).integrable_norm_pow'
    exact (integrable_map_measure (continuous_norm.pow n).aestronglyMeasurable hV.aemeasurable).1 h1
  · have hsub : Measurable fun (f : S → X → ℝ) (t : unitInterval) => f ⟨seg r u₁ t, hS (seg_mem hr t)⟩ := Measurable.of_eval fun t => measurable_pi_apply _
    have h1 : IndepFun W (fun ω (t : unitInterval) => ζ (seg r u₁ t) ω) P := hW.comp measurable_id hsub
    have h2 : IndepFun W (fun ω (t : unitInterval) => V ω t) P := h1.process_congr_right fun t => by
      filter_upwards [hae] with ω hω
      exact (hω t).symm
    have h3 : MeasurableSpace.comap V inferInstance ≤ MeasurableSpace.comap (fun ω (t : unitInterval) => V ω t) inferInstance := by
      change MeasurableSpace.comap V ContinuousMap.measurableSpace ≤ _
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      refine iSup_le fun t => ?_
      rw [MeasurableSpace.comap_comp]
      exact ((measurable_pi_apply t).comp (comap_measurable fun ω (t : unitInterval) => V ω t)).comap_le
    rw [IndepFun_iff_Indep] at h2 ⊢
    exact indep_of_indep_of_le_right h2 h3

end Phi44Eps.Proofs.LowerChainPath
