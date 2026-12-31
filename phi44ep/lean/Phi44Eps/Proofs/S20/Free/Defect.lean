module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S20.Free.Solution
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The difference of the two drifts

Paper `paper/phi44eps.tex`, the proof of Lemma 20.9 (lines 8973–8983). For a value `k` of `h_t` let `z_t = d_t (G_t⁰ k - m_t(k))`. Then `|(e^{r_t²Δ} z_t)(x)| ≤ C ε r_t^{-(3+α)/2} ρ_t(x)⁹`
(`abs_heat_defect_le`). Here `z_t = d_t (G_t k - m_t(k)) + Θ_t⁰ k`. The first part has the derivative `Θ_t(θk) k` along `θ ↦ θk`, so it is bounded by e.lower.Thetasum. The second is bounded by
e.lower.Thetazero, after the convolution with the heat kernel.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs.LowerFree

open LowerKernel MovingWeights

variable {B : LowerBlock}

/-! ### Convolutions and slowly varying weights -/

/-- A convolution of a function that is bounded by a power of a slowly varying weight. -/
theorem abs_mulVec_le_weight {r A : ℝ} {ρ : TorusSite B.N → ℝ} (hρ : SlowlyVarying r ρ) (m : ℕ) (hA : 0 ≤ A) (S : ℝ → ℝ) {v : B.Fld} (hv : ∀ y, |v y| ≤ A * ρ y ^ m)
    (x : TorusSite B.N) : |(B.mat S *ᵥ v) x| ≤ wsum r m (B.op S) * A * ρ x ^ m := by
  rw [Matrix.mulVec, dotProduct]
  calc _ ≤ ∑ y, |B.op S (x - y)| * wt r (x - y) ^ m * (A * ρ x ^ m) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, mat_apply]
        have h1 := hρ.pow_le m y x
        rw [wt_sub_comm] at h1
        calc _ ≤ |B.op S (x - y)| * (A * (ρ x ^ m * wt r (x - y) ^ m)) := mul_le_mul_of_nonneg_left ((hv y).trans (mul_le_mul_of_nonneg_left h1 hA)) (abs_nonneg _)
          _ = _ := by ring
    _ = wsum r m (B.op S) * A * ρ x ^ m := by
        rw [← sum_mul, wsum, ← (Equiv.subLeft x).sum_comp fun y => |B.op S y| * wt r y ^ m, mul_assoc]
        rfl

/-- The size of a value of the observation: `|k(y)| ≤ r_t^{-(3+α)/2} ρ_t(x) (1 + |x-y|/r_t)`. -/
theorem abs_value_le (hr : 0 < B.r₀) (t : ℝ) (k : B.Fld) (x y : TorusSite B.N) : |k y| ≤ B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x * wt (B.len t) (x - y) := by
  have hl := B.len_pos hr t
  have h := abs_le_amplitudeFrom (ε := B.ε) (h := k) (ρ := fun z => torusNorm (z - x)) hl (fun _ => norm_nonneg _) (Set.finite_range _).bddAbove y
  change |k y| ≤ torusSourceAmplitude B.N B.ε (B.len t) x k * B.len t ^ (-((3 + B.α) / 2)) * wt (B.len t) (y - x) at h
  rw [wt_sub_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (wt_pos hl _).le)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg hl.le _)

/-! ### The mean of the field at a source -/

private theorem fieldMean_zero (hg : IsFerroParam B.g (-B.lam)) (r : ℝ) (x : TorusSite B.N) : fieldMean (torusCutLaw B.N B.ε B.g B.lam r 0) x = 0 := by
  have h1 := Sources.ferroLaw_map_neg hg.1 (-B.lam) (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε r)) 0
  rw [neg_zero] at h1
  have h4 : (torusCutLaw B.N B.ε B.g B.lam r 0).map (fun φ => -φ) = torusCutLaw B.N B.ε B.g B.lam r 0 := h1
  have h3 : ∫ φ, φ x ∂(torusCutLaw B.N B.ε B.g B.lam r 0).map (fun φ => -φ) = ∫ φ, (-φ) x ∂torusCutLaw B.N B.ε B.g B.lam r 0 :=
    integral_map (by fun_prop) (by fun_prop : Measurable fun φ : B.Fld => φ x).aestronglyMeasurable
  rw [h4] at h3
  simp only [Pi.neg_apply, integral_neg] at h3
  change ∫ φ, φ x ∂torusCutLaw B.N B.ε B.g B.lam r 0 = 0
  linarith

private theorem hasDerivAt_mean (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) {r : ℝ} (hr : 0 < r) (k : B.Fld) (x : TorusSite B.N) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => fieldMean (torusCutLaw B.N B.ε B.g B.lam r (t • k)) x) (∑ y, fieldCov (torusCutLaw B.N B.ε B.g B.lam r (θ • k)) x y * k y) θ := by
  have hs : (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε r)).IsSymm := (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨hε, hε1⟩ B.lam hr).1
  have h := (fieldDerivatives (TorusSite B.N) B.g (-B.lam) _ (θ • k) k hg hs).2.1 x
  have h1 : HasDerivAt (fun t : ℝ => t - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have h2 := HasDerivAt.comp_of_eq θ h h1 (sub_self θ).symm
  rw [mul_one] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change fieldMean (torusCutLaw B.N B.ε B.g B.lam r (t • k)) x = fieldMean (torusCutLaw B.N B.ε B.g B.lam r (θ • k + (t - θ) • k)) x
  rw [← add_smul, add_sub_cancel]

private theorem rho_smul_le (hr : 0 < B.r₀) (t : ℝ) (k : B.Fld) (x : TorusSite B.N) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : B.ρ t (θ • k) x ≤ B.ρ t k x := by
  have hl := B.len_pos hr t
  refine add_le_add_right ?_ 1
  unfold torusSourceAmplitude amplitudeFrom
  refine ciSup_mono (Set.finite_range _).bddAbove fun z => ?_
  have h2 : 0 < 1 + torusNorm (z - x) / B.len t := wt_pos hl _
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hl.le _)) h2.le
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

/-- `d_t (G_t k - m_t(k))`, with the covariance `G_t` at the source `0`. -/
private noncomputable def meanDefect (B : LowerBlock) (t : ℝ) (k : B.Fld) : B.Fld :=
  fun x => B.d t * (∑ y, fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y * k y - fieldMean (torusCutLaw B.N B.ε B.g B.lam (B.len t) k) x)

private theorem abs_meanDefect_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {t C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ (k : B.Fld) (x y : TorusSite B.N), 0 ≤ B.theta t k x y)
    (h1 : ∀ (k : B.Fld) (x : TorusSite B.N), ∑ y, (1 + torusNorm (x - y) / B.len t) ^ 60 * B.theta t k x y ≤ C * B.ε * B.ρ t k x ^ 8) (k : B.Fld) (x : TorusSite B.N) :
    |meanDefect B t k x| ≤ C * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x ^ 9 := by
  have hl := B.len_pos hr t
  have hs : 0 ≤ B.len t ^ (-((3 + B.α) / 2)) := Real.rpow_nonneg hl.le _
  have hw := zero_le_one.trans (one_le_rho hr t k x)
  set g0 : ℝ := ∑ y, fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y * k y with hg0
  have hφ (θ : ℝ) : HasDerivAt (fun τ : ℝ => B.d t * (τ * g0 - fieldMean (torusCutLaw B.N B.ε B.g B.lam (B.len t) (τ • k)) x)) (∑ y, B.theta t (θ • k) x y * k y) θ := by
    refine (((hasDerivAt_mul_const g0).sub (hasDerivAt_mean hε.le hε1 hg hl k x θ)).const_mul (B.d t)).congr_deriv ?_
    rw [hg0, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun y _ => by simp only [LowerBlock.theta]; ring
  have hb (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : ‖∑ y, B.theta t (θ • k) x y * k y‖ ≤ C * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x ^ 9 := by
    rw [Real.norm_eq_abs]
    calc _ ≤ ∑ y, B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x * ((1 + torusNorm (x - y) / B.len t) ^ 60 * B.theta t (θ • k) x y) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (h0 _ x y)]
          have h2 : wt (B.len t) (x - y) ≤ wt (B.len t) (x - y) ^ 60 := le_self_pow₀ (one_le_wt hl _) (by norm_num)
          have h3 := (abs_value_le hr t k x y).trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hw))
          exact (mul_le_mul_of_nonneg_left h3 (h0 _ x y)).trans_eq (by rw [wt]; ring)
      _ ≤ B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x * (C * B.ε * B.ρ t k x ^ 8) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((h1 (θ • k) x).trans ?_) (mul_nonneg hs hw)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_rho hr t _ x)) (rho_smul_le hr t k x hθ.1 hθ.2.le) 8) (mul_nonneg hC hε.le)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun θ _ => (hφ θ).hasDerivWithinAt) hb
  simp only [one_mul, one_smul, zero_mul, zero_smul, fieldMean_zero hg, sub_zero, mul_zero] at h
  exact h

/-! ### The defect -/

/-- `z_t = d_t (G_t⁰ k - m_t(k))` as a function of `h_t = k`. -/
@[expose] noncomputable def freeDefect (B : LowerBlock) (t : ℝ) (k : B.Fld) : B.Fld := B.d t • (B.mat (B.symG t) *ᵥ k - fieldMean (torusCutLaw B.N B.ε B.g B.lam (B.len t) k))

private theorem freeDefect_eq (t : ℝ) (k : B.Fld) : freeDefect B t k = meanDefect B t k + B.thetaFree t *ᵥ k := by
  funext x
  simp only [freeDefect, meanDefect, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, LowerBlock.thetaFree, smul_eq_mul, mul_assoc, sub_mul, mul_sub, sum_sub_distrib,
    mul_sum]
  ring

/-- **The difference of the two drifts** (line 8979): `|(e^{r_t²Δ} z_t)(x)| ≤ C ε r_t^{-(3+α)/2} ρ_t(x)⁹`. -/
theorem abs_heat_defect_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {t C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hlen : 1 ≤ B.len t)
    (h0 : ∀ (k : B.Fld) (x y : TorusSite B.N), 0 ≤ B.theta t k x y)
    (h1 : ∀ (k : B.Fld) (x : TorusSite B.N), ∑ y, (1 + torusNorm (x - y) / B.len t) ^ 60 * B.theta t k x y ≤ C * B.ε * B.ρ t k x ^ 8)
    (h2 : ∀ x y : TorusSite B.N, |(B.mat (B.symHeat t) * B.thetaFree t) x y| ≤ D * B.ε * B.len t ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len t) ^ 100)
    (h3 : wsum (B.len t) 9 (B.op (B.symHeat t)) ≤ E) (k : B.Fld) (x : TorusSite B.N) :
    |(B.mat (B.symHeat t) *ᵥ freeDefect B t k) x| ≤ (E * C + 64 * D) * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x ^ 9 := by
  have hl := B.len_pos hr t
  have hs : 0 ≤ B.len t ^ (-((3 + B.α) / 2)) := Real.rpow_nonneg hl.le _
  have hρ1 := one_le_rho hr t k x
  have hρ := zero_le_one.trans hρ1
  have a1 := abs_mulVec_le_weight (slowlyVarying_rho hr hl le_rfl k) 9 (mul_nonneg (mul_nonneg hC hε.le) hs) (B.symHeat t) (abs_meanDefect_le hε hε1 hg hr hC h0 h1 k) x
  have a2 : |((B.mat (B.symHeat t) * B.thetaFree t) *ᵥ k) x| ≤ 64 * D * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x := by
    rw [Matrix.mulVec, dotProduct]
    calc _ ≤ ∑ y, D * B.ε * B.len t ^ (-3 : ℝ) * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x) * (wt (B.len t) (x - y) ^ 6)⁻¹ := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
          have hw := one_le_wt hl (x - y)
          have hw0 := wt_pos hl (x - y)
          have h5 : (wt (B.len t) (x - y) ^ 100)⁻¹ * wt (B.len t) (x - y) ≤ (wt (B.len t) (x - y) ^ 6)⁻¹ := by
            rw [inv_mul_le_iff₀ (pow_pos hw0 _), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hw0 _), ← pow_succ']
            exact pow_le_pow_right₀ hw (by norm_num)
          have h6 := Real.rpow_nonneg hl.le (-3)
          rw [abs_mul]
          calc _ ≤ D * B.ε * B.len t ^ (-3 : ℝ) / wt (B.len t) (x - y) ^ 100 * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x * wt (B.len t) (x - y)) :=
                mul_le_mul (h2 x y) (abs_value_le hr t k x y) (abs_nonneg _) (by positivity)
            _ = D * B.ε * B.len t ^ (-3 : ℝ) * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x) * ((wt (B.len t) (x - y) ^ 100)⁻¹ * wt (B.len t) (x - y)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = D * B.ε * B.len t ^ (-3 : ℝ) * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x) * ∑ y, (wt (B.len t) y ^ 6)⁻¹ := by
          rw [← mul_sum, ← (Equiv.subLeft x).sum_comp fun y => (wt (B.len t) y ^ 6)⁻¹]
          rfl
      _ ≤ D * B.ε * B.len t ^ (-3 : ℝ) * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x) * (64 * B.len t ^ 3) := by
          have h6 := Real.rpow_nonneg hl.le (-3)
          exact mul_le_mul_of_nonneg_left (sum_inv_wt_le hlen) (by positivity)
      _ = _ := by
          rw [Real.rpow_neg hl.le, Real.rpow_ofNat]
          field_simp
  rw [freeDefect_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  have hp : B.ρ t k x ≤ B.ρ t k x ^ 9 := le_self_pow₀ hρ1 (by norm_num)
  calc _ ≤ wsum (B.len t) 9 (B.op (B.symHeat t)) * (C * B.ε * B.len t ^ (-((3 + B.α) / 2))) * B.ρ t k x ^ 9 + 64 * D * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x :=
        (abs_add_le _ _).trans (add_le_add a1 a2)
    _ ≤ E * (C * B.ε * B.len t ^ (-((3 + B.α) / 2))) * B.ρ t k x ^ 9 + 64 * D * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x ^ 9 := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.LowerFree
