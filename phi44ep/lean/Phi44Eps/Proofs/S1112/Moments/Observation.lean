module

public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S1112.Moments.Kernel
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.LatticeChain.Main
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# The exponential moments of the observations

Paper `paper/phi44eps.tex`, lines 3783–3791 (e.scal.obs). Let `h_r = D_r φ + ζ_r` be the observation of the free state at a mass `λ ≥ λ_c`. By (e.ferro.gauss) and the infrared bound the
exponential moments of `(D_r φ)(x)` are at most those of a centred Gaussian variable with the variance `⟨D_r(x,·), A⁻¹ D_r(x,·)⟩ ≤ C r^{-3-α}`, first for finite sums and then in the
limit by Fatou's lemma. The noise `ζ_r(x)` is independent of the field and has the variance `D_r(0) ≤ C r^{-3-α}`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ScalingMoments

variable {ε lam : ℝ} {g : ℝ≥0∞}

/-- `⟨|f|, G|f|⟩ = E[⟨|f|,φ⟩²]`. -/
private theorem absQuadratic_eq {μ : Measure Field} (hμ : HasExpMoments μ) (S : Finset Site) (f : Field) :
    absQuadratic μ S f = ∫ φ, linearSum S (fun x => |f x|) φ ^ 2 ∂μ := by
  have hi (x y : Site) : Integrable (fun φ : Field => |f x| * (φ x * φ y) * |f y|) μ :=
    ((((GrowingSource.isLocal_apply x).mul (GrowingSource.isLocal_apply y)).integrable hμ).const_mul _).mul_const _
  have e (φ : Field) : linearSum S (fun x => |f x|) φ ^ 2 = ∑ x ∈ S, ∑ y ∈ S, |f x| * (φ x * φ y) * |f y| := by
    rw [sq, linearSum, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact sum_congr rfl fun y _ => by rw [integral_mul_const, integral_const_mul, pairMoment]

/-- The infrared bound for the quadratic form of the free state at a mass `λ ≥ λ_c` (e.ferro.ir). -/
theorem absQuadratic_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (S : Finset Site) (f : Field) :
    HasExpMoments (latticeLaw ε g lam 0 0) ∧
      absQuadratic (latticeLaw ε g lam 0 0) S f ≤ ∑ x ∈ S, ∑ y ∈ S, |f x| * greenKernel ε (x - y) * |f y| := by
  obtain ⟨C, hC⟩ := infraredBoundLattice
  obtain ⟨h1, h2, -⟩ := hC ε hε g lam hgb (Or.inl hlam)
  have hE : HasExpMoments (latticeLaw ε g lam 0 0) := Sources.hasExpMoments_freeState h1
  exact ⟨hE, (absQuadratic_eq hE S f).trans_le (h2 S fun x => |f x|)⟩

/-- The exponential moments of finite sums of the field (e.ferro.gauss). -/
private theorem lintegral_exp_linearSum_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (S : Finset Site) (f : Field) :
    ∫⁻ φ, ENNReal.ofReal (Real.exp (linearSum S f φ)) ∂latticeLaw ε g lam 0 0 ≤
      ENNReal.ofReal (Real.exp ((∑ x ∈ S, ∑ y ∈ S, |f x| * greenKernel ε (x - y) * |f y|) / 2)) := by
  obtain ⟨hE, h1⟩ := absQuadratic_le hε hgb hlam S f
  have hJ : IsInteractionKernel (interactionKernel ε lam 0) := by simpa [cutKernelTop] using LatticeChain.isInteractionKernel_free hε lam
  have h2 := ((freeStateInequalities g (-lam) _ hgb hJ).2.gaussian S f).2
  rw [← ofReal_integral_eq_lintegral_ofReal ((GrowingSource.isLocal_exp_linearSum S f).integrable hE) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (h2.trans (Real.exp_le_exp.2 ?_))
  have h3 : absQuadratic (freeState g (-lam) (interactionKernel ε lam 0) 0) S f = absQuadratic (latticeLaw ε g lam 0 0) S f := rfl
  linarith

/-- The exponential moments of a centred Gaussian variable. -/
private theorem lintegral_exp_gaussian {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {Z : Ω → ℝ} (G : HasGaussianLaw Z Q) (hZ : Measurable Z) (h0 : ∫ ω, Z ω ∂Q = 0)
    {v : ℝ} (hv : Var[Z; Q] = v) (t : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z ω)) ∂Q = ENNReal.ofReal (Real.exp (v / 2 * t ^ 2)) := by
  have hQ := G.isProbabilityMeasure
  have hv0 : 0 ≤ v := hv ▸ variance_nonneg _ _
  have hl : Q.map Z = gaussianReal 0 v.toNNReal := by rw [G.map_eq_gaussianReal, h0, hv]
  have h1 : mgf Z Q t = Real.exp (v / 2 * t ^ 2) := by
    rw [mgf_gaussianReal ⟨hZ.aemeasurable, hl⟩, Real.coe_toNNReal _ hv0]
    congr 1
    ring
  have h2 : Integrable (fun ω => Real.exp (t * Z ω)) Q := by
    by_contra h
    have := mgf_undef h
    rw [h1] at this
    exact (Real.exp_pos _).ne' this
  rw [← h1, mgf, ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun ω => (Real.exp_pos _).le)]

/-- **The size of the observation** (e.scal.obs, line 3790) at a mass `λ ≥ λ_c`. -/
theorem exists_lintegral_exp_obs_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → criticalMass ε g ≤ lam →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → Field) (H : ℝ → Ω → Field), IsLatticeChain ε g lam ⊤ 0 φ H P →
      ∀ (s : ℝ) (x : Site) (r : ℝ), 1 ≤ r → ∫⁻ ω, ENNReal.ofReal (Real.exp (s * H r ω x)) ∂P ≤ ENNReal.ofReal (Real.exp (C * s ^ 2 * r ^ (-3 - alphaExp ε))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_cut_green_cut_le
  obtain ⟨C₂, hC₂, H₂⟩ := exists_cutKernel_le
  refine ⟨C₁ + C₂, by positivity, fun ε hε g lam hgb hlam Ω _ P φ H ch s x r hr => ?_⟩
  have hP := ch.isProbabilityMeasure
  have hr0 : 0 < r := one_pos.trans_le hr
  have hrS : r ∈ chainLengths ⊤ := mem_chainLengths_top.2 hr0
  have hρ : 0 ≤ r ^ (-3 - alphaExp ε) := by positivity
  obtain ⟨hD0, hD1, -, -⟩ := H₂ ε hε r hr
  let D : ℝ → Site → Site → ℝ := fun u x y => windowKernel ε u ⊤ (x - y)
  let ζ := obsNoise D (fun _ => 0) φ H
  let u : Field → ℝ := fun ψ => ∑' y, cutKernel ε r (x - y) * ψ y
  have hu : Measurable u := Measurable.tsum fun y => (measurable_pi_apply y).const_mul _
  have eH (ω : Ω) : H r ω x = u (φ ω) + ζ r ω x := by simp [ζ, D, u, obsNoise, windowKernel_top]
  have hmζ : Measurable fun ω => ζ r ω x := by
    have h1 : (fun ω => ζ r ω x) = fun ω => H r ω x - u (φ ω) := funext fun ω => by rw [eH]; ring
    rw [h1]
    exact ((measurable_pi_apply x).comp (ch.measurable_obs r hrS)).sub (hu.comp ch.measurable_field)
  -- the field
  have hfield : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * u (φ ω))) ∂P ≤ ENNReal.ofReal (Real.exp (C₁ / 2 * s ^ 2 * r ^ (-3 - alphaExp ε))) := by
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (Real.exp (linearSum (box n) (fun y => s * cutKernel ε r (x - y)) (φ ω)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (s * u (φ ω))))) := by
      filter_upwards [(latticeObservationChain ε g lam hε.1 hε.2 hgb hlam Ω P φ H ch r hr0).2] with ω hω
      have h1 := ((hω.2.2 x).hasSum.mul_left s).comp FreeState.tendsto_box
      refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (h1.congr fun n => ?_))
      simp only [Function.comp_apply, linearSum, mul_assoc]
    have hb (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (linearSum (box n) (fun y => s * cutKernel ε r (x - y)) (φ ω))) ∂P ≤
        ENNReal.ofReal (Real.exp (C₁ / 2 * s ^ 2 * r ^ (-3 - alphaExp ε))) := by
      have hm : Measurable fun ψ : Field => ENNReal.ofReal (Real.exp (linearSum (box n) (fun y => s * cutKernel ε r (x - y)) ψ)) :=
        ENNReal.measurable_ofReal.comp (GrowingSource.isLocal_exp_linearSum _ _).continuous.measurable
      have h1 := lintegral_exp_linearSum_le hε hgb hlam (box n) fun y => s * cutKernel ε r (x - y)
      rw [← lintegral_map hm ch.measurable_field, ch.field_law, cutLawTop_top]
      refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have h2 : ∑ y ∈ box n, ∑ z ∈ box n, |s * cutKernel ε r (x - y)| * greenKernel ε (y - z) * |s * cutKernel ε r (x - z)| =
          s ^ 2 * ∑ y ∈ box n, ∑ z ∈ box n, cutKernel ε r (x - y) * greenKernel ε (y - z) * cutKernel ε r (x - z) := by
        simp only [mul_sum, abs_mul, abs_of_nonneg (hD0 _), ← sq_abs s]
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      rw [h2]
      have h3 := mul_le_mul_of_nonneg_left (H₁ ε hε r hr x (box n)) (sq_nonneg s)
      linarith
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * u (φ ω))) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Real.exp (linearSum (box n) (fun y => s * cutKernel ε r (x - y)) (φ ω)))) atTop ∂P :=
          lintegral_congr_ae (hlim.mono fun ω h => h.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Real.exp (linearSum (box n) (fun y => s * cutKernel ε r (x - y)) (φ ω))) ∂P) atTop :=
          lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp ((GrowingSource.isLocal_exp_linearSum _ _).continuous.measurable.comp ch.measurable_field)
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
          obtain ⟨n, hn⟩ := hb'.exists
          exact hn.trans (hb n)
  -- the noise
  have hnoise : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * ζ r ω x)) ∂P ≤ ENNReal.ofReal (Real.exp (C₂ / 2 * s ^ 2 * r ^ (-3 - alphaExp ε))) := by
    have hG : HasGaussianLaw (fun ω => ζ r ω x) P := ch.noise.gaussian.hasGaussianLaw_eval ((⟨r, hrS⟩ : chainLengths ⊤), x)
    have hv : Var[fun ω => ζ r ω x; P] = cutKernel ε r 0 := by
      have h1 := ch.noise.covariance r hrS r hrS x x
      rwa [max_self, sub_self, windowKernel_top, covariance_self hmζ.aemeasurable] at h1
    rw [lintegral_exp_gaussian hG hmζ (ch.noise.mean_zero r hrS x) hv]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := mul_le_mul_of_nonneg_right (hD1 0) (sq_nonneg s)
    linarith
  -- independence
  have hind : IndepFun (fun ω => ENNReal.ofReal (Real.exp (s * u (φ ω)))) (fun ω => ENNReal.ofReal (Real.exp (s * ζ r ω x))) P := by
    have h1 : Measurable fun ψ : Field => ENNReal.ofReal (Real.exp (s * u ψ)) := (hu.const_mul s).exp.ennreal_ofReal
    have h2 : Measurable fun k : chainLengths ⊤ → Site → ℝ => ENNReal.ofReal (Real.exp (s * k ⟨r, hrS⟩ x)) := by
      have h3 : Measurable fun k : chainLengths ⊤ → Site → ℝ => k ⟨r, hrS⟩ x := (measurable_pi_apply x).comp (measurable_pi_apply _)
      exact (h3.const_mul s).exp.ennreal_ofReal
    exact ch.indep.comp h1 h2
  have e (ω : Ω) : ENNReal.ofReal (Real.exp (s * H r ω x)) = ENNReal.ofReal (Real.exp (s * u (φ ω))) * ENNReal.ofReal (Real.exp (s * ζ r ω x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, eH, mul_add]
  simp only [e]
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun ((hu.comp ch.measurable_field).const_mul s).exp.ennreal_ofReal
    (hmζ.const_mul s).exp.ennreal_ofReal hind
  simp only [Pi.mul_apply, Function.comp_apply] at hprod
  rw [hprod]
  refine (mul_le_mul' hfield hnoise).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : 0 ≤ (C₁ + C₂) * (s ^ 2 * r ^ (-3 - alphaExp ε)) := by positivity
  linarith

end ScalingMoments

open Phi44Eps.Proofs.ScalingMoments

/-- **The size of the observation** (e.scal.obs, line 3790). -/
theorem criticalObservationMoments : Phi44Eps.CriticalObservationMoments.Stmt := by
  obtain ⟨C, -, H⟩ := exists_lintegral_exp_obs_le
  refine ⟨C, 1 / 5, by norm_num, fun ε h0 h1 g hg Ω _ P φ h ch s x r hr => ?_⟩
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, h1.le⟩
  have key := H ε hε g _ (susceptibilityThresholdDivergence ε hε g hg).1 le_rfl Ω P φ h ch s x r hr
  have hm : Measurable fun ω => Real.exp (s * h r ω x) :=
    (((measurable_pi_apply x).comp (ch.measurable_obs r (mem_chainLengths_top.2 (one_pos.trans_le hr)))).const_mul s).exp
  have h0' : 0 ≤ᵐ[P] fun ω => Real.exp (s * h r ω x) := ae_of_all _ fun _ => (Real.exp_pos _).le
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0').2 (key.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0' hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le key

end Phi44Eps.Proofs
