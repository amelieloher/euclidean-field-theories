module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Free.Defect
import Phi44Eps.Proofs.S20.Free.PathIntegral
import Phi44Eps.Proofs.S20.Free.Solution
import Phi44Eps.Proofs.S20.Kernels.Free
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Linear
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Kernel

/-!
# The difference of a path and its free chain

Paper `paper/phi44eps.tex`, the proof of Lemma 20.9 (lines 8973–8986). By `(A + D_t) G_s⁰ = e^{α(t-s)} 𝒰⁰_{s,t}` the difference is
`h⁰_t - h_t = ∫₀ᵗ α e^{α(t-s)} 𝒰⁰_{s,t} e^{r_s²Δ} z_s ds` with the defect `z_s` of `Free/Defect.lean`. The kernel of `𝒰⁰_{s,t}` has the length `r_s`, and `e^{α(t-s)} r_s^{-(3+α)/2} = e^{-(3-α)(t-s)/2} r_t^{-(3+α)/2}`. So
`|h_t - h⁰_t|(x) ≤ C ε r_t^{-(3+α)/2} Z_t(x)` with `Z_t(x) = ∫₀ᵗ e^{-(3-α)(t-s)/2} ρ_s(x)⁹ ds` (`abs_sub_le`), and the same with the factor `d_t⁻¹ ∑ |f_t| (1+|x|/r_t)⁹` for `u_t` (`abs_u_sub_le`). Both bounds hold for every path.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs.LowerFree

open LowerKernel MovingWeights LowerTangent

variable {B : LowerBlock}

/-- `Z_t(x) = ∫₀ᵗ e^{-(3-α)(t-s)/2} ρ_s(x)⁹ ds` for a path `p`. -/
@[expose] noncomputable def weightInt (B : LowerBlock) (p : ℝ → B.Fld) (t : ℝ) (x : TorusSite B.N) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-((3 - B.α) / 2 * (t - s))) * B.ρ s (p s) x ^ 9

/-! ### Continuity of the weight along a path -/

/-- The weight is continuous along a continuous path. -/
theorem continuousOn_rho (hr : 0 < B.r₀) {p : ℝ → B.Fld} {I : Set ℝ} (hp : ContinuousOn p I) (x : TorusSite B.N) : ContinuousOn (fun s => B.ρ s (p s) x) I := by
  have hl : Continuous B.len := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have h (s : ℝ) : B.ρ s (p s) x = 1 + univ.sup' univ_nonempty fun z => B.len s ^ ((3 + alphaExp B.ε) / 2) * |p s z| / (1 + torusNorm (z - x) / B.len s) := by
    rw [sup'_univ_eq_ciSup]
    rfl
  simp only [h]
  refine continuousOn_const.add (ContinuousOn.finset_sup'_apply _ fun z _ => ?_)
  refine ContinuousOn.div (ContinuousOn.mul ?_ ((continuousOn_pi.1 hp z).abs)) ?_ fun s _ => (wt_pos (B.len_pos hr s) (z - x)).ne'
  · exact hl.continuousOn.rpow_const fun s _ => Or.inl (B.len_pos hr s).ne'
  · exact continuousOn_const.add (continuousOn_const.div hl.continuousOn fun s _ => (B.len_pos hr s).ne')

private theorem intervalIntegrable_weight (hr : 0 < B.r₀) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) (x : TorusSite B.N) :
    IntervalIntegrable (fun s => Real.exp (-((3 - B.α) / 2 * (t - s))) * B.ρ s (p s) x ^ 9) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ht]
  exact (by fun_prop : Continuous fun s => Real.exp (-((3 - B.α) / 2 * (t - s)))).continuousOn.mul ((continuousOn_rho hr (hp.mono Set.Icc_subset_Ici_self) x).pow 9)

/-- `Z_t` varies slowly: `Z_t(y) ≤ Z_t(x) (1 + |x-y|/r_t)⁹`. -/
theorem weightInt_le (hr : 0 < B.r₀) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite B.N) :
    weightInt B p t y ≤ weightInt B p t x * wt (B.len t) (x - y) ^ 9 := by
  rw [weightInt, weightInt, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on ht (intervalIntegrable_weight hr hp ht y) ((intervalIntegrable_weight hr hp ht x).mul_const _) fun s hs => ?_
  rw [mul_assoc, wt_sub_comm]
  exact mul_le_mul_of_nonneg_left ((slowlyVarying_rho hr (B.len_pos hr t) (len_anti hr hs.2) (p s)).pow_le 9 y x) (Real.exp_pos _).le

/-! ### The difference of the paths -/

/-- The moments of the free propagator, for the weight at the length `r_s`. -/
theorem symU_moments : ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ s t : ℝ, s ≤ t → 1 ≤ B.len t → wsum (B.len s) 9 (B.op (B.symU s t)) ≤ C := by
  obtain ⟨C, hC, h⟩ := freePropagator 9
  refine ⟨2 ^ 8 * (1 + C), by positivity, fun B hε hε1 hr s t hst ht => ?_⟩
  obtain ⟨-, -, h0, h1, h2⟩ := h B hε hε1 hr s t hst ht
  have hl := B.len_pos hr s
  calc wsum (B.len s) 9 (B.op (B.symU s t)) ≤ ∑ x, 2 ^ 8 * (B.op (B.symU s t) x + (B.len s ^ 9)⁻¹ * (torusNorm x ^ 9 * B.op (B.symU s t) x)) := by
        refine sum_le_sum fun x _ => ?_
        have h3 := add_pow_le zero_le_one (div_nonneg (torusNorm_nonneg x) hl.le) 9
        rw [abs_of_nonneg (h0 x).2.2, wt]
        refine (mul_le_mul_of_nonneg_left h3 (h0 x).2.2).trans_eq ?_
        rw [one_pow, div_pow]
        norm_num
        ring
    _ = 2 ^ 8 * (1 + (B.len s ^ 9)⁻¹ * ∑ x, torusNorm x ^ 9 * B.op (B.symU s t) x) := by rw [← mul_sum, sum_add_distrib, h1, ← mul_sum]
    _ ≤ 2 ^ 8 * (1 + (B.len s ^ 9)⁻¹ * (C * B.len s ^ 9)) := by gcongr
    _ = _ := by field_simp

section Difference

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀)

private theorem defect_eq (p : ℝ → B.Fld) (s : ℝ) : defect B p s = B.α • (B.mat (B.symHeat s) *ᵥ freeDefect B s (p s)) := by
  funext x
  rw [defect, Pi.sub_apply, ← integrand_eq, freeDefect, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem symW_symG (s t : ℝ) (v : B.Fld) : B.mat (symW B t) *ᵥ (B.mat (B.symG s) *ᵥ v) = Real.exp (B.α * (t - s)) • (B.mat (B.symU s t) *ᵥ v) := by
  have h3 : symW B t * B.symG s = fun X => Real.exp (B.α * (t - s)) * B.symU s t X := by
    funext X
    simp only [Pi.mul_apply, LowerBlock.symU, symW]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [mat_mulVec_mulVec, h3, mat_const_mul, Matrix.smul_mulVec]

/-- `e^{α(t-s)} r_s^{-(3+α)/2} = e^{-(3-α)(t-s)/2} r_t^{-(3+α)/2}`. -/
theorem exp_mul_len_rpow (hr : 0 < B.r₀) (s t : ℝ) :
    Real.exp (B.α * (t - s)) * B.len s ^ (-((3 + B.α) / 2)) = Real.exp (-((3 - B.α) / 2 * (t - s))) * B.len t ^ (-((3 + B.α) / 2)) := by
  rw [len_eq_mul B s t, Real.mul_rpow (B.len_pos hr t).le (Real.exp_pos _).le, ← Real.exp_mul, mul_left_comm, ← Real.exp_add, mul_comm]
  congr 2
  ring

include hε hε1 hg hr

/-- **The difference of a path and its free chain** (line 8984). -/
theorem abs_sub_le {p q : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici 0)) (hq : B.IsFreeChain p q) {t D E : ℝ} (ht : 0 ≤ t) (hD0 : 0 ≤ D)
    (hD : ∀ s ∈ Set.Icc 0 t, ∀ (k : B.Fld) (x : TorusSite B.N), |(B.mat (B.symHeat s) *ᵥ freeDefect B s k) x| ≤ D * B.ε * B.len s ^ (-((3 + B.α) / 2)) * B.ρ s k x ^ 9)
    (hE : ∀ s ∈ Set.Icc 0 t, wsum (B.len s) 9 (B.op (B.symU s t)) ≤ E) (x : TorusSite B.N) :
    |p t x - q t x| ≤ 2 * E * D * B.ε * B.len t ^ (-((3 + B.α) / 2)) * weightInt B p t x := by
  have hα := alpha_bounds hε hε1
  have hc : Continuous fun s => B.mat (B.symG s) *ᵥ defect B (fun τ => p (max τ 0)) s :=
    continuous_mulVec (continuous_matG hε hε1 hr) (continuous_defect hε hε1 hg hr (continuous_extend hp))
  have hpe (s : ℝ) (hs : 0 ≤ s) : defect B (fun τ => p (max τ 0)) s = defect B p s := by simp only [defect, max_eq_left hs]
  set F : ℝ → B.Fld := fun s => B.mat (B.symG s) *ᵥ defect B (fun τ => p (max τ 0)) s with hF
  have h1 : q t x - p t x = ∫ s in (0 : ℝ)..t, (B.mat (symW B t) *ᵥ F s) x := by
    rw [freeChain_formula hε hε1 hg hr hp hq ht, Pi.add_apply, add_sub_cancel_left]
    have hi (y : TorusSite B.N) : IntervalIntegrable (fun s => B.mat (symW B t) x y * F s y) volume 0 t :=
      (continuous_const.mul ((continuous_apply y).comp hc)).intervalIntegrable 0 t
    change ∑ y, B.mat (symW B t) x y * (∫ s in (0 : ℝ)..t, (B.mat (B.symG s) *ᵥ defect B p s) y) = ∫ s in (0 : ℝ)..t, ∑ y, B.mat (symW B t) x y * F s y
    rw [intervalIntegral.integral_finsetSum fun y _ => hi y]
    refine sum_congr rfl fun y _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    simp only [hF, hpe s hs.1]
  rw [abs_sub_comm, h1, weightInt, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_) ((intervalIntegrable_weight hr hp ht x).const_mul _)
  have hs' : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2⟩
  have hl := B.len_pos hr s
  have h2 := abs_mulVec_le_weight (slowlyVarying_rho hr hl le_rfl (p s)) 9 (A := D * B.ε * B.len s ^ (-((3 + B.α) / 2))) (by positivity) (B.symU s t) (hD s hs' (p s)) x
  have hρ : 0 ≤ B.ρ s (p s) x ^ 9 := pow_nonneg (zero_le_one.trans (one_le_rho hr s (p s) x)) 9
  have hE0 : 0 ≤ E := (wsum_nonneg hl 9 _).trans (hE s hs')
  rw [hF]
  simp only
  rw [hpe s hs'.1, defect_eq, symW_symG, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith : 0 ≤ B.α)]
  calc _ ≤ Real.exp (B.α * (t - s)) * (2 * (E * (D * B.ε * B.len s ^ (-((3 + B.α) / 2))) * B.ρ s (p s) x ^ 9)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (h2.trans ?_) (abs_nonneg _) zero_le_two) (Real.exp_pos _).le
        gcongr
        exact hE s hs'
    _ = 2 * E * D * B.ε * (Real.exp (B.α * (t - s)) * B.len s ^ (-((3 + B.α) / 2))) * B.ρ s (p s) x ^ 9 := by ring
    _ = _ := by rw [exp_mul_len_rpow hr]; ring

omit hε hε1 hg in
/-- **The difference for `u_t`** (line 8986), from a bound on the difference of the paths. -/
theorem abs_u_sub_le {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici 0)) {t A E : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A) (hd : 0 < B.d t) {v w : B.Fld}
    (h : ∀ y, |v y - w y| ≤ A * weightInt B p t y) (hE : wsum (B.len t) 9 (B.fKer t) ≤ E) (x : TorusSite B.N) :
    |B.u t v x - B.u t w x| ≤ (B.d t)⁻¹ * E * A * weightInt B p t x := by
  have hl := B.len_pos hr t
  have hZ : 0 ≤ weightInt B p t x := intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans (one_le_rho hr s (p s) x)) 9)
  have h1 : B.u t v x - B.u t w x = (B.d t)⁻¹ * (B.mat (B.symF t) *ᵥ (v - w)) x := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, mul_sub]
    rfl
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hd), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hd).le
  rw [Matrix.mulVec, dotProduct]
  calc _ ≤ ∑ y, |B.op (B.symF t) (x - y)| * wt (B.len t) (x - y) ^ 9 * (A * weightInt B p t x) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, mat_apply, Pi.sub_apply, mul_assoc]
        refine mul_le_mul_of_nonneg_left (((h y).trans (mul_le_mul_of_nonneg_left (weightInt_le hr hp ht x y) hA)).trans_eq ?_) (abs_nonneg _)
        ring
    _ = wsum (B.len t) 9 (B.fKer t) * (A * weightInt B p t x) := by
        rw [← sum_mul, wsum, ← (Equiv.subLeft x).sum_comp fun y => |B.fKer t y| * wt (B.len t) y ^ 9]
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (mul_nonneg hA hZ)

end Difference

end Phi44Eps.Proofs.LowerFree
