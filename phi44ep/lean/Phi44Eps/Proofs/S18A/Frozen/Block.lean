module

public import Phi44Eps.Proofs.S18A.Diffusion.Prediction
public import Phi44Eps.Proofs.S18A.Frozen.Coupling
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S18A.Frozen.Discrete
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Sources.Laplace
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The recursion of a block

Paper `paper/phi44eps.tex`, lines 7741–7768. The drift `-h + D_{r,R} m_r(h)` of a block has the Lipschitz matrix `D_{r,R} G_r` with nonnegative entries and row sums at most `d_r χ_r ≤ 2`, and
`f(h) = ⟨K_R δ₀, m_r(h)⟩` has a weight with the sum `χ_r`. So the comparison of the diffusion and the recursion applies to `blockTimeCorr` and `frozenCorr`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs.FrozenDrift

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r R : ℝ}

/-- `χ_r`, the row sum of the covariance without a source. -/
@[expose] noncomputable def chi (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) : ℝ := ∑ z, twoPoint (torusCutLaw N ε g lam r 0) z

private theorem pair_eq (hr : 0 < r) (x y : TorusSite N) : pairMoment (torusCutLaw N ε g lam r 0) x y = twoPoint (torusCutLaw N ε g lam r 0) (y - x) := by
  rw [← ObsLaws.cutLawTop_ofReal hr]
  exact FiniteSet.torus_pairMoment_eq x y

private theorem pair_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (x y : TorusSite N) : 0 ≤ pairMoment (torusCutLaw N ε g lam r 0) x y := by
  rw [pair_eq hr]
  exact SourceTangent.twoPoint_nonneg hε.1 hε.2 hg hr _

private theorem pair_row (hr : 0 < r) (x : TorusSite N) : ∑ y, pairMoment (torusCutLaw N ε g lam r 0) x y = chi N ε g lam r := by
  simp only [pair_eq hr]
  exact Equiv.sum_comp (Equiv.subRight x) (twoPoint (torusCutLaw N ε g lam r 0))

private theorem window_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) (hrR : r < R) (x y : TorusSite N) : 0 ≤ blockWindow N ε r R x y :=
  ObsEnergy.torusWindowMatrix_nonneg hε.1 (by linarith only [hε.2]) hr ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).2 hrR) x y

private theorem window_row (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) (hrR : r < R) (x : TorusSite N) : ∑ y, blockWindow N ε r R x y ≤ cutMass ε r := by
  have hR := hr.trans hrR
  have h1 : ε < 1 := by linarith only [hε.2]
  have e : ∑ y, blockWindow N ε r R x y = ∑ z, torusWindowKernel N ε r (.ofReal R) z := Equiv.sum_comp (Equiv.subLeft x) (torusWindowKernel N ε r (.ofReal R))
  rw [e]
  simp only [torusWindowKernel_ofReal N ε r hR]
  rw [Finset.sum_sub_distrib, Periodisation.sum_torusCutKernel N hε.1 h1 hr, Periodisation.sum_torusCutKernel N hε.1 h1 hR]
  exact sub_le_self _ (FreeField.cutMass_pos h1 hR).le

private theorem mean_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (h h' : TorusField N) (x : TorusSite N) :
    |fieldMean (torusCutLaw N ε g lam r h) x - fieldMean (torusCutLaw N ε g lam r h') x| ≤ ∑ z, pairMoment (torusCutLaw N ε g lam r 0) x z * |h z - h' z| := by
  have h1 := Sources.abs_fieldMean_sub_le hg (ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) hε lam hr) h' (h - h') x
  rw [add_sub_cancel] at h1
  exact h1

/-- A combination of the means with nonnegative coefficients. -/
private theorem sum_mean_sub_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) {v : TorusField N} (hv : ∀ x, 0 ≤ v x) (h h' : TorusField N) :
    |v ⬝ᵥ fieldMean (torusCutLaw N ε g lam r h) - v ⬝ᵥ fieldMean (torusCutLaw N ε g lam r h')| ≤
      ∑ z, (∑ x, v x * pairMoment (torusCutLaw N ε g lam r 0) x z) * |h z - h' z| := by
  rw [← dotProduct_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_of_nonneg (hv x)]
  refine (mul_le_mul_of_nonneg_left (mean_sub_le hε hg hr h h' x) (hv x)).trans_eq ?_
  simp only [Finset.mul_sum, mul_assoc]

private theorem sum_weight (hr : 0 < r) (v : TorusField N) : ∑ z, ∑ x, v x * pairMoment (torusCutLaw N ε g lam r 0) x z = (∑ x, v x) * chi N ε g lam r := by
  rw [Finset.sum_comm, Finset.sum_mul]
  simp only [← Finset.mul_sum, pair_row hr]

theorem isFrozenData_block (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) (hχ : cutMass ε r * chi N ε g lam r ≤ 2) {S₀ : ℝ}
    (hS : ∀ x, blockWindow N ε r R x x ≤ S₀) :
    IsFrozenData (blockRoot N ε r R) (BlockDiffusion.blockEnergy N ε g lam r R) (fun h => blockWindow N ε r R *ᵥ fieldMean (torusCutLaw N ε g lam r h))
      (blockWindow N ε r R * Matrix.of (pairMoment (torusCutLaw N ε g lam r 0))) S₀ := by
  obtain ⟨hD, hU, -, -⟩ := BlockDiffusion.blockEnergy_facts (N := N) hε hg hr hrR
  have hG : 0 ≤ chi N ε g lam r := Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hε.1 hε.2 hg hr x
  refine ⟨BlockDiffusion.blockRoot_det hD, hU, ?_, fun x y => ?_, fun x => ?_, fun h h' x => ?_, fun x => ?_, (window_nonneg hε hr hrR 0 0).trans (hS 0)⟩
  · rw [BlockDiffusion.diffusionDrift_eq hε hg hr hrR]
    rfl
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (window_nonneg hε hr hrR x z) (pair_nonneg hε hg hr z y)
  · simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [sum_weight hr (blockWindow N ε r R x)]
    exact (mul_le_mul_of_nonneg_right (window_row hε hr hrR x) hG).trans hχ
  · exact sum_mean_sub_le hε hg hr (window_nonneg hε hr hrR x) h h'
  · rw [BlockDiffusion.blockRoot_sq hD]
    exact hS x

private theorem hasWeight_farPrediction (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) :
    HasWeight (fun z => ∑ x, farWave N R x * pairMoment (torusCutLaw N ε g lam r 0) x z) (farPrediction N ε g lam r R) :=
  have hv (x : TorusSite N) : 0 ≤ farWave N R x := Kernels.torusHeatKernel_nonneg N (sq_nonneg R) x
  ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (pair_nonneg hε hg hr x z), fun h h' => sum_mean_sub_le hε hg hr hv h h'⟩

/-! ### The class of `f` -/

/-- The bounds for the class of a function in `L²` of a law that is a Gibbs measure. -/
private theorem class_bounds {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {M : (X → ℝ) → X → ℝ} {A : Matrix X X ℝ} {S₀ : ℝ} (H : IsFrozenData B U M A S₀)
    {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) {μ : Measure (X → ℝ)} (hμ : μ = gibbsMeasure U) :
    (∀ t : ℝ, 0 ≤ t → |⟪toL2 μ F, diffusionSemigroup B μ t (toL2 μ F)⟫_ℝ| ≤ ∫ h, F h ^ 2 ∂μ) ∧
    ∀ (σ : ℝ) (n : ℕ) (t : ℝ), 0 ≤ σ → n * σ ≤ t → t ≤ (n + 1) * σ →
      |⟪toL2 μ F, diffusionSemigroup B μ t (toL2 μ F)⟫_ℝ - ∫ h, F h * ((FrozenDrift.step M (Bᵀ * B) σ)^[n] F) h ∂μ| ≤
        √(∫ h, F h ^ 2 ∂μ) * ((∑ x, w x) * (√(8 * S₀) * √σ * Real.exp (n * σ))) := by
  subst hμ
  have hm := H.memLp hF
  have hP := H.energy.isProbabilityMeasure
  have e : toL2 (gibbsMeasure U) F = hm.toLp := by rw [toL2, dite_eq_left hm]
  have e1 : ‖hm.toLp‖ ^ 2 = ∫ h, F h ^ 2 ∂gibbsMeasure U := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with h hh
    rw [hh, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e, ← e1]
  refine ⟨fun t ht => ?_, fun σ n t hσ h1 h2 => ?_⟩
  · have hc : ‖diffusionSemigroup B (gibbsMeasure U) t hm.toLp‖ ≤ ‖hm.toLp‖ :=
      ((diffusionSemigroupProperties X B U H.det H.energy.contDiff (gibbsMeasure U) rfl hP).2 hm.toLp).2.2.2.2.1 t ht
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  · have h3 := H.abs_corr_sub_le hm.toLp hF hσ h1 h2
    have e2 : ∫ h, (hm.toLp : Lp ℝ 2 (gibbsMeasure U)) h * ((FrozenDrift.step M (Bᵀ * B) σ)^[n] F) h ∂gibbsMeasure U = ∫ h, F h * ((FrozenDrift.step M (Bᵀ * B) σ)^[n] F) h ∂gibbsMeasure U := by
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with h hh
      rw [hh]
    rw [Real.sqrt_sq (norm_nonneg _), ← e2]
    exact h3

/-- **One time interval for the block**: the correlation of the diffusion is at most `𝔼[f²]`, and in `[jσ, (j+1)σ]` it is close to that of the recursion after `j` steps. -/
theorem block_bounds (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) (hχ : cutMass ε r * chi N ε g lam r ≤ 2) {S₀ : ℝ}
    (hS : ∀ x, blockWindow N ε r R x x ≤ S₀) :
    (∀ t : ℝ, 0 ≤ t → |blockTimeCorr N ε g lam r R t| ≤ frozenCorr N ε g lam r R 0 0) ∧
    ∀ (σ : ℝ) (n : ℕ) (t : ℝ), 0 ≤ σ → n * σ ≤ t → t ≤ (n + 1) * σ →
      |blockTimeCorr N ε g lam r R t - frozenCorr N ε g lam r R σ n| ≤
        √(frozenCorr N ε g lam r R 0 0) * (chi N ε g lam r * (√(8 * S₀) * √σ * Real.exp (n * σ))) := by
  obtain ⟨hD, -, hμ, -⟩ := BlockDiffusion.blockEnergy_facts (N := N) hε hg hr hrR
  obtain ⟨h1, h2⟩ := class_bounds (isFrozenData_block hε hg hr hrR hχ hS) (hasWeight_farPrediction (R := R) hε hg hr) hμ
  rw [frozenCorr_zero]
  refine ⟨h1, fun σ n t hσ h3 h4 => ?_⟩
  have h5 := h2 σ n t hσ h3 h4
  have e1 : ∑ x, farWave N R x = 1 := Kernels.sum_torusHeatKernel N (R ^ 2)
  rw [sum_weight hr, e1, one_mul, BlockDiffusion.blockRoot_sq hD] at h5
  exact h5

end Phi44Eps.Proofs.FrozenDrift
