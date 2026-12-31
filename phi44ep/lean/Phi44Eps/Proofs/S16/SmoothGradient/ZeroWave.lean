module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Bounds
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels

/-!
# The variance of the zero wave

Paper `paper/phi44eps.tex`, e.obs.chi (line 6275). The target is `zeroWaveVariance`. The zero wave is a unit vector and an eigenvector of every convolution operator, with the row sum as eigenvalue. So the identity follows
from the covariance matrix `θ⁻¹Σ_R + Σ_RG_RΣ_R` of the linear observables and from `∑ₓ Σ_R(x) = 1 - (s₀/R)^α`. The bounds follow from `|d_Rχ_R - 1| ≤ Cḡ ≤ ½`, `θ⁻¹ ≤ CR^α` and `(s₀/R)^α ≤ ¼`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace SmoothGrad

open MobilityBounds

private theorem zeroWave_dotProduct_self (N : ℕ) [NeZero N] : zeroWave N ⬝ᵥ zeroWave N = 1 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  have h1 (x : TorusSite N) : zeroWave N x * zeroWave N x = (Fintype.card (TorusSite N) : ℝ)⁻¹ := by
    rw [zeroWave, ← Real.rpow_add hN, hc]
    norm_num [Real.rpow_neg_one]
  simp only [dotProduct, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The zero wave is an eigenvector of a convolution operator. -/
private theorem mulVec_zeroWave {N : ℕ} [NeZero N] {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : IsConv A) : A *ᵥ zeroWave N = (∑ x, A x 0) • zeroWave N := by
  funext x
  have h1 : ∑ y, A x y = ∑ z, A z 0 := by
    rw [← Equiv.sum_comp (Equiv.subLeft x)]
    exact Finset.sum_congr rfl fun y _ => by rw [hA, Equiv.subLeft_apply, sub_sub_cancel]
  rw [Pi.smul_apply, smul_eq_mul, ← h1, Finset.sum_mul]
  rfl

/-- The identity in e.obs.chi. -/
private theorem variance_zeroWave {M : ObsModel} (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : .ofReal (4 * M.s₀) ≤ R) :
    Var[M.obs (zeroWave M.N); M.etaLaw R 0] = M.θ⁻¹ * (1 - (M.s₀ / R.toReal) ^ M.α) + (1 - (M.s₀ / R.toReal) ^ M.α) ^ 2 * M.chi R := by
  have hb := ObsSlopes.isBase_zero hM hR
  have h1 := mulVec_zeroWave (isConv_mobility M R)
  have h2 := mulVec_zeroWave (isConv_cov M R)
  rw [Mobility.sum_mobility hM hb.lt] at h1
  rw [variance_obs hM hb, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
  change _ ⬝ᵥ (_ + _ • (M.mobility R *ᵥ (M.cov R *ᵥ zeroWave M.N))) = _
  rw [h2, Matrix.mulVec_smul, h1]
  simp only [dotProduct_add, dotProduct_smul, zeroWave_dotProduct_self, smul_eq_mul]
  rw [ObsModel.chi]
  ring

end SmoothGrad

open SmoothGrad MobilityBounds

/-- **The variance of the zero wave** (`Phi44Eps.ZeroWaveVariance.Stmt`, e.obs.chi, line 6275). -/
theorem zeroWaveVariance : Phi44Eps.ZeroWaveVariance.Stmt := by
  refine ⟨fun M hM R hR => variance_zeroWave hM hR, fun K => ?_⟩
  obtain ⟨m, hm, A, hA, hd⟩ := exists_d_inv_bounds
  filter_upwards [obsMass K] with c₁ ⟨C, hC, g₀, hg₀, H⟩
  refine ⟨4 / m + 3 * A, by positivity, min g₀ (1 / (2 * C)), lt_min hg₀ (by positivity), ?_⟩
  filter_upwards [H, eventually_gt_atTop 0] with Rs ⟨ε₀, hε₀, H⟩ hRs
  refine ⟨min ε₀ (1 / 5), lt_min hε₀ (by norm_num), fun M gb Rm hg hS R hR hRm => ?_⟩
  have hM := hS.isAdmissible (min_le_right _ _) hRs
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hS' : ObsSetting K Rs ε₀ gb Rm M := ⟨hS.ε_pos, hS.ε_le.trans (min_le_left _ _), hS.good, hS.Rstar_le, hS.gbar_pos, hS.coupling_le, hS.lt_Rmax⟩
  have h1 := (H M gb Rm (hg.trans (min_le_left _ _)) hS' R (by linarith) hRm).1
  have h2 : C * gb ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).1 (hg.trans (min_le_right _ _))
    linarith
  obtain ⟨h3, h4⟩ := abs_le.1 (h1.trans h2)
  obtain ⟨h5, h6⟩ := hd M hM R hR0
  have hθ : M.θ⁻¹ ≤ A * R ^ M.α := inv_θ_le hA (fun R hR => (hd M hM R hR).2) hM (by linarith)
  have hθ0 : 0 < M.θ⁻¹ := inv_pos.2 (ObsLaws.θ_pos hM)
  have hRα : 0 < R ^ M.α := Real.rpow_pos_of_pos hR0 _
  have hdi : 0 < (M.d R)⁻¹ := (mul_pos hm hRα).trans_le h5
  have hdp : 0 < M.d R := inv_pos.1 hdi
  -- `½ d_R⁻¹ ≤ χ_R ≤ 3/2 d_R⁻¹`
  have eχ : M.chi (.ofReal R) = (M.d R)⁻¹ * (M.d R * M.chi (.ofReal R)) := by rw [← mul_assoc, inv_mul_cancel₀ hdp.ne', one_mul]
  have hχ1 : m * R ^ M.α / 2 ≤ M.chi (.ofReal R) := by
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ M.d R * M.chi (.ofReal R) by linarith) hdi.le
    linarith
  have hχ2 : M.chi (.ofReal R) ≤ 3 / 2 * (A * R ^ M.α) := by
    have := mul_le_mul_of_nonneg_left (show M.d R * M.chi (.ofReal R) ≤ 3 / 2 by linarith) hdi.le
    linarith
  have hχ0 : 0 < M.chi (.ofReal R) := (by positivity : 0 < m * R ^ M.α / 2).trans_le hχ1
  -- `(s₀/R)^α ≤ ¼`
  have hq0 : 0 ≤ (M.s₀ / R) ^ M.α := Real.rpow_nonneg (by positivity) _
  have hq : (M.s₀ / R) ^ M.α ≤ 1 / 4 := by
    have h7 : M.s₀ / R ≤ 1 / 4 := by
      rw [div_le_iff₀ hR0]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_ge (div_pos h0 hR0) (h7.trans (by norm_num)) (one_le_α hM)).trans (by rwa [Real.rpow_one])
  rw [variance_zeroWave hM (ENNReal.ofReal_le_ofReal hR), ENNReal.toReal_ofReal hR0.le]
  set q := 1 - (M.s₀ / R) ^ M.α with hqdef
  have hq1 : 3 / 4 ≤ q := by linarith
  have hq2 : q ≤ 1 := by linarith
  have hqq : 1 / 2 ≤ q ^ 2 := by nlinarith only [hq1]
  have hqq2 : q ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hq2
  constructor
  · have h7 : R ^ M.α / (4 / m + 3 * A) ≤ R ^ M.α / (4 / m) := div_le_div_of_nonneg_left hRα.le (by positivity) (by linarith)
    have h8 : R ^ M.α / (4 / m) = m * R ^ M.α / 2 * (1 / 2) := by
      field_simp
      norm_num
    have h9 := mul_le_mul hqq hχ1 (by positivity) (sq_nonneg q)
    have h10 : 0 ≤ M.θ⁻¹ * q := mul_nonneg hθ0.le (by linarith)
    linarith
  · have h7 : M.θ⁻¹ * q ≤ M.θ⁻¹ := mul_le_of_le_one_right hθ0.le hq2
    have h8 : q ^ 2 * M.chi (.ofReal R) ≤ M.chi (.ofReal R) := mul_le_of_le_one_left hχ0.le hqq2
    have h9 : 0 < 4 / m * R ^ M.α := by positivity
    have h10 : 0 < A * R ^ M.α := by positivity
    linarith

end Phi44Eps.Proofs
