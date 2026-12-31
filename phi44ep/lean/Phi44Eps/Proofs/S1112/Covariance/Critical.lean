module

public import Phi44Eps.Proofs.S1112.Covariance.Lattice
public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Analytic.Critical
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# The covariance of the averages of the critical field

Paper `paper/phi44eps.tex`, lines 3879–3884 and 3899. `E[Φ_R(f)Φ_R(q)] = ∫ (R⁻³ ∑ₓ f(x/R)q(x/R+z)) d𝓜_R(z)` (`integral_rescaled_mul`), and by the infrared bound `E[Φ_R(f)²]` is at most the same expression with `A⁻¹` in
place of `G_∞` (`integral_rescaled_sq_le`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

variable {ε : ℝ} {g : ℝ≥0∞} {f q : Space → ℝ}

theorem critical_param (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : IsFerroParam g (-criticalMass ε g) := (susceptibilityThresholdDivergence ε hε g hg).1

theorem critical_twoPoint_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (x : Site) : 0 ≤ twoPoint (criticalLaw ε g) x :=
  LatticeAnalytic.twoPoint_critical_nonneg hε hg x

theorem critical_pairMoment (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (x y : Site) : pairMoment (criticalLaw ε g) x y = twoPoint (criticalLaw ε g) (y - x) :=
  LatticeAnalytic.pairMoment_critical hε hg x y

theorem critical_moments (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : HasExpMoments (criticalLaw ε g) :=
  (ScalingMoments.absQuadratic_le hε (critical_param hε hg) le_rfl ∅ 0).1

theorem exists_cube (hf : IsCc f) : ∃ a : ℝ, SupportedInCube a f := by
  obtain ⟨A, -, hA⟩ := exists_radius hf
  exact ⟨A, fun x ⟨k, hk⟩ => hA x (hk.trans_le (PiLp.norm_apply_le x k))⟩

/-- One finite set of sites that contains the supports of `f^R` and `q^R`. -/
private theorem exists_common_box {R : ℝ} (hR : 1 ≤ R) (hf : IsCc f) (hq : IsCc q) :
    ∃ S : Finset Site, (∀ x ∉ S, unitSource ε R f x = 0) ∧ (∀ x ∉ S, unitSource ε R q x = 0) ∧
      (∀ φ, rescaledField ε R f φ = linearSum S (unitSource ε R f) φ) ∧ ∀ φ, rescaledField ε R q φ = linearSum S (unitSource ε R q) φ := by
  classical
  obtain ⟨a, ha⟩ := exists_cube hf
  obtain ⟨b, hb⟩ := exists_cube hq
  have h1 : ∀ x ∉ ScalingMoments.testBox a R ∪ ScalingMoments.testBox b R, unitSource ε R f x = 0 := fun x hx =>
    ScalingMoments.unitSource_eq_zero ha hR fun h => hx (mem_union_left _ h)
  have h2 : ∀ x ∉ ScalingMoments.testBox a R ∪ ScalingMoments.testBox b R, unitSource ε R q x = 0 := fun x hx =>
    ScalingMoments.unitSource_eq_zero hb hR fun h => hx (mem_union_right _ h)
  exact ⟨_, h1, h2, fun φ => tsum_eq_sum fun x hx => by rw [h1 x hx, zero_mul], fun φ => tsum_eq_sum fun x hx => by rw [h2 x hx, zero_mul]⟩

theorem measurable_rescaledField {R : ℝ} (hR : 1 ≤ R) (hf : IsCc f) : Measurable fun φ => rescaledField ε R f φ := by
  obtain ⟨S, -, -, h, -⟩ := exists_common_box (ε := ε) hR hf hf
  simp only [h]
  exact (GrowingSource.isLocal_linearSum _ _).continuous.measurable

/-- `E[Φ_R(f)Φ_R(q)] = ∫ (R⁻³ ∑ₓ f(x/R)q(x/R+z)) d𝓜_R(z)` (line 3881). -/
theorem integral_rescaled_mul (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {R : ℝ} (hR : 1 ≤ R) (hf : IsCc f) (hq : IsCc q) :
    ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε g = ∫ z, latticeCorr R f q z ∂latticeCov ε R (twoPoint (criticalLaw ε g)) := by
  obtain ⟨S, h1, h2, h3, h4⟩ := exists_common_box (ε := ε) hR hf hq
  rw [integral_latticeCorr ε (one_pos.trans_le hR) (critical_twoPoint_nonneg hε hg) hf hq h1 h2]
  have hE := critical_moments hε hg
  have hi (x y : Site) : Integrable (fun φ : Field => unitSource ε R f x * (φ x * φ y) * unitSource ε R q y) (criticalLaw ε g) :=
    ((((GrowingSource.isLocal_apply x).mul (GrowingSource.isLocal_apply y)).integrable hE).const_mul _).mul_const _
  have e (φ : Field) : rescaledField ε R f φ * rescaledField ε R q φ = ∑ x ∈ S, ∑ y ∈ S, unitSource ε R f x * (φ x * φ y) * unitSource ε R q y := by
    rw [h3, h4, linearSum, linearSum, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact sum_congr rfl fun y _ => by rw [integral_mul_const, integral_const_mul, ← critical_pairMoment hε hg, pairMoment]

/-- The infrared bound (line 3899). -/
theorem integral_rescaled_sq_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hA : ∀ x, 0 ≤ greenKernel ε x) {R : ℝ} (hR : 1 ≤ R) (hf : IsCc f) :
    ∫ z, latticeCorr R f f z ∂latticeCov ε R (twoPoint (criticalLaw ε g)) ≤ ∫ z, latticeCorr R f f z ∂latticeCov ε R (greenKernel ε) := by
  obtain ⟨S, h1, -, h3, -⟩ := exists_common_box (ε := ε) hR hf hf
  obtain ⟨C, hC⟩ := infraredBoundLattice
  have h := (hC ε hε g _ (critical_param hε hg) (Or.inl le_rfl)).2.1 S (unitSource ε R f)
  rw [← integral_rescaled_mul hε hg hR hf hf, integral_latticeCorr ε (one_pos.trans_le hR) hA hf hf h1 h1]
  simp only [h3, ← sq]
  refine h.trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The number `E[Φ(f)Φ(q)]`, read from the law of the pair. -/
@[expose] noncomputable def limitForm (ε : ℝ) (f q : Space → ℝ) : ℝ := ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q]

private theorem expBounded_mul : ExpBounded fun y : Fin 2 → ℝ => y 0 * y 1 := by
  refine ⟨1, fun z => ?_⟩
  rw [one_mul, one_mul, Fin.sum_univ_two, abs_mul, Real.exp_add]
  have h (t : ℝ) : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  exact mul_le_mul (h _) (h _) (abs_nonneg _) (Real.exp_pos _).le

/-- The second moments converge (line 3843). -/
theorem tendsto_latticeCorr (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hf : IsCc f) (hq : IsCc q)
    (h : ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R ![f, q]) atTop (scalingLaw ε ![f, q])) :
    Tendsto (fun R => ∫ z, latticeCorr R f q z ∂latticeCov ε R (twoPoint (criticalLaw ε g))) atTop (𝓝 (limitForm ε f q)) := by
  have hc : Continuous fun y : Fin 2 → ℝ => y 0 * y 1 := by fun_prop
  refine (h _ hc expBounded_mul).2.2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hm : Measurable fun (φ : Field) i => rescaledField ε R (![f, q] i) φ := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact measurable_rescaledField hR hf
    · exact measurable_rescaledField hR hq
  rw [rescaledLaw, integral_map hm.aemeasurable hc.aestronglyMeasurable, ← integral_rescaled_mul hε hg hR hf hq]
  rfl

end Phi44Eps.Proofs.LimitCov
