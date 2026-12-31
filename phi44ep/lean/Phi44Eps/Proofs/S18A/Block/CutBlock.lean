module

public import Phi44Eps.Proofs.S18A.Block.Cutoff
public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Windows.Bounds
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S18A.Block.Mixture
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The cutoff in a block, with constants

Paper `paper/phi44eps.tex`, lines 7628–7637. The mobility `D_{r,R}` is at most `d_r K_r` (`form_le`), so its entries are at most `Cr^{-α-3}` (`form_sum_le`), and the probability of `ς_{r,0}(h_r) > l` is at most `Ce^{-cl²}`.
`block_cut` is e.exist.cut with these numbers, and the change of the second moment and of the pairing with `f` by the cutoff.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.BlockCostProof

variable {c₁ A Rmax r R l m : ℝ} {M : ObsModel}

private theorem smooth_mul_smooth (M : ObsModel) (s : ℝ) : M.smooth s * M.smooth s = smoothMatrix M.N s := by
  rw [← MobilityBounds.heat_half, MobilityBounds.heat_mul, add_halves, MobilityBounds.heat_sq]

/-- `⟨w,K_s w⟩ = |K_s^{1/2}w|²`. -/
theorem form_smoothMatrix (M : ObsModel) (s : ℝ) (w : M.Fld) : w ⬝ᵥ (smoothMatrix M.N s *ᵥ w) = sqNorm (M.smooth s *ᵥ w) := by
  have e : sqNorm (M.smooth s *ᵥ w) = (M.smooth s *ᵥ w) ⬝ᵥ (M.smooth s *ᵥ w) := by simp only [sqNorm, dotProduct, pow_two]
  rw [e, ← smooth_mul_smooth, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, SmoothGrad.smooth_transpose]

/-- `D_{r,R} ≤ d_r K_r` as forms. -/
theorem form_le (hM : M.IsAdmissible) (hr : 0 < r) (hrR : r < R) (w : M.Fld) : w ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ w) ≤ M.d r * sqNorm (M.smooth r *ᵥ w) := by
  have h1 := (obsWindowBounds M hM (r / 2) r (.ofReal R) (by positivity) (by linarith) (ENNReal.ofReal_le_ofReal hrR.le)).2.1
  have h2 := (Matrix.le_iff.1 h1).dotProduct_mulVec_nonneg w
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, form_smoothMatrix] at h2
  exact sub_nonneg.1 h2

namespace ObsInputs

variable (I : ObsInputs c₁ A M Rmax)

include I

theorem form_le (hr : 0 < r) (hrR : r < R) (w : M.Fld) : w ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ w) ≤ A * r ^ (-M.α) * sqNorm (M.smooth r *ᵥ w) :=
  (BlockCostProof.form_le I.adm hr hrR w).trans (mul_le_mul_of_nonneg_right (I.d_le r hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The entries of `D_{r,R}`. -/
theorem form_sum_le (hc : 0 < c₁) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : R ≤ Rmax) (w : M.Fld) : w ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ w) ≤ A ^ 2 * r ^ (-(3 + M.α)) * (∑ x, |w x|) ^ 2 := by
  have hs := I.adm.s₀_pos
  have hr0 : 0 < r := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  have h1 := I.form_le hr0 hrR w
  have h2 : sqNorm (M.smooth r *ᵥ w) ≤ A * r ^ (-3 : ℝ) * (∑ x, |w x|) ^ 2 := by
    rw [← form_smoothMatrix, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have h3 : smoothMatrix M.N r x y = smoothMatrix M.N r (x - y) 0 := by rw [smoothMatrix, Matrix.circulant_apply, Matrix.circulant_apply, sub_zero]
    obtain ⟨h4, h5⟩ := I.heat r (by linarith) (hrR.le.trans hR) (x - y)
    have h6 : smoothMatrix M.N r (x - y) 0 ≤ A * r ^ (-3 : ℝ) := by
      refine h5.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [decayWeight, Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (mul_nonneg (by linarith) (FiniteSet.torusNorm_nonneg _)) hr0.le
    rw [h3]
    calc w x * (smoothMatrix M.N r (x - y) 0 * w y) ≤ |w x * (smoothMatrix M.N r (x - y) 0 * w y)| := le_abs_self _
      _ = smoothMatrix M.N r (x - y) 0 * (|w x| * |w y|) := by rw [abs_mul, abs_mul, abs_of_nonneg h4]; ring
      _ ≤ A * r ^ (-3 : ℝ) * (|w x| * |w y|) := mul_le_mul_of_nonneg_right h6 (by positivity)
  have e : r ^ (-(3 + M.α)) = r ^ (-M.α) * r ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  rw [e]
  calc _ ≤ A * r ^ (-M.α) * (A * r ^ (-3 : ℝ) * (∑ x, |w x|) ^ 2) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- The probability that the observation is large. -/
theorem tail_le (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : R ≤ Rmax) (hl : 2 ≤ l) : (blockObsLaw M.N M.ε M.g M.lam r R).real {k | l < M.size r 0 k} ≤ A * Real.exp (-(l ^ 2 / (4 * A))) := by
  have hA : 0 < A := one_pos.trans_le I.one_le
  have h1 := I.tail r R hr hrR.le hR (l - 1) (by linarith)
  rw [add_sub_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hA.le)
  rw [div_le_div_iff₀ (by positivity) hA]
  nlinarith [mul_nonneg hA.le (show (0 : ℝ) ≤ 4 * (l - 1) ^ 2 - l ^ 2 by nlinarith)]

/-- **The cutoff** (e.exist.cut, line 7633), with the change of the second moment and of the pairing with a function `f`. -/
theorem block_cut (hc : 0 < c₁) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : R ≤ Rmax) (hl : 2 ≤ l) (hm : 0 ≤ m) {u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)}
    {V : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)} (h : InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u V)
    (h4 : Integrable (fun k => u k ^ 4) (blockObsLaw M.N M.ε M.g M.lam r R)) (hu4 : ∫ k, u k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ m ^ 2)
    {f : M.Fld → ℝ} (hf : MemLp f 2 (blockObsLaw M.N M.ε M.g M.lam r R)) (f4 : Integrable (fun k => f k ^ 4) (blockObsLaw M.N M.ε M.g M.lam r R))
    (hf4 : ∫ k, f k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ m ^ 2) :
    ∃ (u' : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)) (V' : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)), InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u' V' ∧
      (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, 2 * l ≤ M.size r 0 k → (V' k).ofLp = 0) ∧
      ∫ k, u' k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ ∫ k, u k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ∧
      |∫ k, f k * u' k ∂blockObsLaw M.N M.ε M.g M.lam r R - ∫ k, f k * u k ∂blockObsLaw M.N M.ε M.g M.lam r R| ≤ A * Real.exp (-(l ^ 2 / (8 * A))) * m ∧
      ∫ k, (V' k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (V' k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r R ≤
        2 * ∫ k, {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => (V k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (V k).ofLp)) k ∂blockObsLaw M.N M.ε M.g M.lam r R +
          2 * A ^ 3 * Real.exp (-(l ^ 2 / (8 * A))) * m := by
  have hs := I.adm.s₀_pos
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < l := by linarith
  have hA1 := I.one_le
  have hA : 0 < A := one_pos.trans_le hA1
  have hPo : IsProbabilityMeasure (blockObsLaw M.N M.ε M.g M.lam r R) := ObsVariance.isProbabilityMeasure_obsLaw I.adm r (.ofReal R) 0
  have hτ := I.tail_le hr hrR hR hl
  obtain ⟨τ, hτe⟩ : ∃ τ, τ = A * Real.exp (-(l ^ 2 / (4 * A))) := ⟨_, rfl⟩
  rw [← hτe] at hτ
  have hsτ : √τ ≤ A * Real.exp (-(l ^ 2 / (8 * A))) := by
    rw [Real.sqrt_le_left (by positivity), hτe, mul_pow, ← Real.exp_nat_mul]
    have e1 : ((2 : ℕ) : ℝ) * -(l ^ 2 / (8 * A)) = -(l ^ 2 / (4 * A)) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hsu : √(∫ k, u k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R) ≤ m := (Real.sqrt_le_sqrt hu4).trans_eq (Real.sqrt_sq hm)
  have hsf : √(∫ k, f k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R) ≤ m := (Real.sqrt_le_sqrt hf4).trans_eq (Real.sqrt_sq hm)
  have hrB : 0 ≤ A ^ 2 * r ^ (-(3 + M.α)) := by positivity
  obtain ⟨u', V', h1, h2, h3, h5⟩ := cut_energy_le I.adm hr0 hrR hl0 hrB hτ (I.form_sum_le hc hr hrR hR) h h4
  have m2 : MeasurableSet {k | l < M.size r 0 k} := measurableSet_lt measurable_const (sizeMeasurableSites M r 0)
  refine ⟨u', V', h1, h3, ?_, ?_, h5.trans ?_⟩
  · refine integral_mono_ae (Lp.memLp u').integrable_sq (Lp.memLp u).integrable_sq ?_
    filter_upwards [h2] with k hk
    rw [hk, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cut_nonneg k) (cut_le_one k))
  · -- the pairing changes only where the observation is large
    have g1 : MemLp ({k | l < M.size r 0 k}.indicator f) 2 (blockObsLaw M.N M.ε M.g M.lam r R) := hf.indicator m2
    have g2 : MemLp ({k | l < M.size r 0 k}.indicator u) 2 (blockObsLaw M.N M.ε M.g M.lam r R) := (Lp.memLp u).indicator m2
    have g1' : MemLp (fun k => |{k | l < M.size r 0 k}.indicator f k|) 2 (blockObsLaw M.N M.ε M.g M.lam r R) := g1.abs
    have g2' : MemLp (fun k => |{k | l < M.size r 0 k}.indicator u k|) 2 (blockObsLaw M.N M.ε M.g M.lam r R) := g2.abs
    have sq_ind (g : M.Fld → ℝ) (k : M.Fld) : ({k | l < M.size r 0 k}.indicator g k) ^ 2 = {k | l < M.size r 0 k}.indicator (fun k => g k ^ 2) k := by
      by_cases hk : k ∈ {k | l < M.size r 0 k}
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, zero_pow two_ne_zero]
    have b1 : ∫ k, ({k | l < M.size r 0 k}.indicator f k) ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ √τ * m := by
      simp only [sq_ind]
      exact (integral_indicator_sq_le m2 hf f4).trans (mul_le_mul (Real.sqrt_le_sqrt hτ) hsf (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have b2 : ∫ k, ({k | l < M.size r 0 k}.indicator u k) ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ √τ * m := by
      simp only [sq_ind]
      exact (integral_indicator_sq_le m2 (Lp.memLp u) h4).trans (mul_le_mul (Real.sqrt_le_sqrt hτ) hsu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have i1 : Integrable (fun k => f k * u' k) (blockObsLaw M.N M.ε M.g M.lam r R) := hf.integrable_mul (Lp.memLp u')
    have i2 : Integrable (fun k => f k * u k) (blockObsLaw M.N M.ε M.g M.lam r R) := hf.integrable_mul (Lp.memLp u)
    have b3 : ∫ k, |{k | l < M.size r 0 k}.indicator f k| * |{k | l < M.size r 0 k}.indicator u k| ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ √τ * m := by
      have b4 := abs_integral_mul_le_of g1' g2' (a := √τ * m) (b := √τ * m) (by simpa only [sq_abs] using b1) (by simpa only [sq_abs] using b2)
      rw [Real.mul_self_sqrt (mul_nonneg (Real.sqrt_nonneg _) hm)] at b4
      exact (le_abs_self _).trans b4
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (i1.sub i2).abs (g1'.integrable_mul g2') ?_).trans (b3.trans (mul_le_mul_of_nonneg_right hsτ hm)))
    filter_upwards [h2] with k hk
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hk]
    by_cases hk' : l < M.size r 0 k
    · rw [Set.indicator_of_mem (by exact hk'), Set.indicator_of_mem (by exact hk'), ← abs_mul]
      have e1 : f k * (cut M r l k * u k) - f k * u k = -((1 - cut M r l k) * (f k * u k)) := by ring
      rw [e1, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 (cut_le_one k))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [cut_nonneg (M := M) (r := r) (l := l) k])
    · rw [cut_eq_one hl0 (not_lt.1 hk'), one_mul, sub_self, abs_zero]
      positivity
  · refine add_le_add le_rfl ?_
    have e1 : A ^ 2 * r ^ (-(3 + M.α)) * (r ^ ((3 + M.α) / 2) / l) ^ 2 = A ^ 2 / l ^ 2 := by
      have e2 : (r ^ ((3 + M.α) / 2)) ^ 2 = r ^ (3 + M.α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 1
        push_cast
        ring
      have e3 : r ^ (3 + M.α) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
      rw [div_pow, e2, Real.rpow_neg hr0.le]
      field_simp
    have e4 : A ^ 2 / l ^ 2 ≤ A ^ 2 := div_le_self (by positivity) (by nlinarith)
    rw [e1]
    calc _ ≤ 2 * A ^ 2 * ((A * Real.exp (-(l ^ 2 / (8 * A)))) * m) := mul_le_mul (by linarith) (mul_le_mul hsτ hsu (Real.sqrt_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring

end ObsInputs

end Phi44Eps.Proofs.BlockCostProof
