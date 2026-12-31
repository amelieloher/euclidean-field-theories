module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Kernels.CutSize
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Transfer
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The gradient of the weight

Paper `paper/phi44eps.tex`, line 9257. The amplitude is a maximum of the functions `c_z |k_z|`. Where it is differentiable its derivative is that of `± c_z k_z` for every site `z` at which the maximum is attained (`exists_max_deriv`); so it is not
necessary that this site is unique. Hence `∑_y (1 + |x-y|/r_t) (∂_y ρ_t(x))² ≤ C d_t` (`rho_grad`).
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerKernel

/-- The derivative of a maximum of the functions `c_z |k_z|`, where it exists. -/
theorem exists_max_deriv {X : Type*} [Fintype X] [Nonempty X] {c : X → ℝ} (hc : ∀ z, 0 ≤ c z) {k : X → ℝ} (h : DifferentiableAt ℝ (fun k : X → ℝ => ⨆ z, c z * |k z|) k) :
    ∃ (z : X) (s : ℝ), |s| ≤ 1 ∧ ∀ e, fderiv ℝ (fun k : X → ℝ => ⨆ z, c z * |k z|) k e = s * (c z * e z) := by
  obtain ⟨z, -, hz⟩ := exists_max_image univ (fun z => c z * |k z|) univ_nonempty
  have hmax : ⨆ z, c z * |k z| = c z * |k z| := le_antisymm (ciSup_le fun z' => hz z' (mem_univ _)) (le_ciSup (f := fun z => c z * |k z|) (Set.finite_range _).bddAbove z)
  let s : ℝ := SignType.sign (k z)
  have hs : |s| ≤ 1 := by
    rcases lt_trichotomy (k z) 0 with h0 | h0 | h0 <;> simp [s, h0]
  have hsk : s * k z = |k z| := by simp only [s, sign_mul_self]
  let T : (X → ℝ) →L[ℝ] ℝ := (s * c z) • ContinuousLinearMap.proj z
  have hT (e : X → ℝ) : T e = s * (c z * e z) := by simp [T, mul_assoc]
  refine ⟨z, s, hs, fun e => ?_⟩
  have hmin : IsLocalMin (fun k : X → ℝ => (⨆ z, c z * |k z|) - T k) k := by
    refine Filter.Eventually.of_forall fun k' => ?_
    simp only [hT, hmax]
    have h1 : c z * |k' z| ≤ ⨆ z, c z * |k' z| := le_ciSup (f := fun z => c z * |k' z|) (Set.finite_range _).bddAbove z
    have h2 : s * k' z ≤ |k' z| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
    have h3 := mul_le_mul_of_nonneg_left h2 (hc z)
    have h4 : s * (c z * k z) = c z * |k z| := by rw [← hsk]; ring
    rw [h4]
    linarith
  have h1 := hmin.hasFDerivAt_eq_zero (h.hasFDerivAt.sub T.hasFDerivAt)
  rw [← hT e, sub_eq_zero.1 h1]

section

variable {B : LowerBlock}

/-- The factor of `|k_z|` in the weight. -/
private noncomputable def fac (B : LowerBlock) (t : ℝ) (x z : TorusSite B.N) : ℝ := B.len t ^ ((3 + B.α) / 2) / wt (B.len t) (z - x)

private theorem fac_nonneg (hr : 0 < B.r₀) (t : ℝ) (x z : TorusSite B.N) : 0 ≤ fac B t x z :=
  div_nonneg (Real.rpow_nonneg (B.len_pos hr t).le _) (wt_pos (B.len_pos hr t) _).le

private theorem rho_eq (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : B.ρ t k x = 1 + ⨆ z, fac B t x z * |k z| := by
  rw [LowerBlock.ρ, torusSourceAmplitude, amplitudeFrom]
  congr 1
  refine iSup_congr fun z => ?_
  rw [fac, wt, LowerBlock.α]
  ring

/-- The weight is Lipschitz. -/
theorem rho_lipschitz (hr : 0 < B.r₀) (t : ℝ) (x : TorusSite B.N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ k k' : B.Fld, |B.ρ t k x - B.ρ t k' x| ≤ K * ‖k - k'‖ := by
  have h0 := fac_nonneg hr t x
  refine ⟨∑ z, fac B t x z, sum_nonneg fun z _ => h0 z, ?_⟩
  have key (k k' : B.Fld) : B.ρ t k x ≤ B.ρ t k' x + (∑ z, fac B t x z) * ‖k - k'‖ := by
    rw [rho_eq, rho_eq, add_assoc]
    refine add_le_add_right (ciSup_le fun z => ?_) 1
    have h1 : fac B t x z * |k' z| ≤ ⨆ z, fac B t x z * |k' z| := le_ciSup (f := fun z => fac B t x z * |k' z|) (Set.finite_range _).bddAbove z
    have h2 : |k z| ≤ |k' z| + ‖k - k'‖ := by
      have h3 := norm_le_pi_norm (k - k') z
      rw [Pi.sub_apply, Real.norm_eq_abs] at h3
      have h4 := abs_sub_abs_le_abs_sub (k z) (k' z)
      linarith
    have h5 : fac B t x z ≤ ∑ z, fac B t x z := single_le_sum (fun z _ => h0 z) (mem_univ z)
    calc _ ≤ fac B t x z * (|k' z| + ‖k - k'‖) := mul_le_mul_of_nonneg_left h2 (h0 z)
      _ = fac B t x z * |k' z| + fac B t x z * ‖k - k'‖ := by ring
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
  intro k k'
  rw [abs_sub_le_iff]
  constructor
  · linarith [key k k']
  · have := key k' k
    rw [norm_sub_rev] at this
    linarith

/-- **The gradient of the weight** (line 9257). -/
theorem rho_grad (C : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (c : ℝ) (B : LowerBlock) (R : ℝ), MovingWeights.Facts S G c C B R → ∀ t ∈ Set.Icc (-1) B.last,
    ∀ (x : TorusSite B.N) (k : B.Fld), DifferentiableAt ℝ (fun k => B.ρ t k x) k →
      ∑ y, wt (B.len t) (x - y) * B.grad t (fun k' => B.ρ t k' x) k y ^ 2 ≤ A * B.d t := by
  obtain ⟨A, hA, hcut⟩ := cutKernelSize
  refine ⟨A * (1 + A) * (1 + |C|), by positivity, fun S G c B R hB t ht x k hd => ?_⟩
  have hr := B.len_pos hB.r_pos t
  have hd0 := hB.d_pos t
  obtain ⟨h1, h2, h3, h4⟩ := hcut B.N B.ε ⟨hB.ε_pos.le, hB.ε_le⟩ (B.len t) (hB.one_le t ht)
  have h4 := h4 (hB.le_side ht)
  have e1 : (fun k : B.Fld => B.ρ t k x) = fun k => 1 + ⨆ z, fac B t x z * |k z| := funext fun k => rho_eq t k x
  have hd' : DifferentiableAt ℝ (fun k : B.Fld => ⨆ z, fac B t x z * |k z|) k := by
    rw [e1] at hd
    simpa using hd.sub_const 1
  obtain ⟨z, s, hs, he⟩ := exists_max_deriv (fac_nonneg hB.r_pos t x) hd'
  have e2 (y : TorusSite B.N) : B.grad t (fun k' => B.ρ t k' x) k y = s * (fac B t x z * torusCutKernel B.N B.ε (B.len t) (z - y)) := by
    rw [LowerBlock.grad, obsGradient, hd.lineDeriv_eq_fderiv, e1, fderiv_const_add, he]
    rfl
  set D := torusCutKernel B.N B.ε (B.len t) with hD
  have hα := alpha_bounds hB.ε_pos hB.ε_le
  -- one term
  have h5 (y : TorusSite B.N) : wt (B.len t) (x - y) * B.grad t (fun k' => B.ρ t k' x) k y ^ 2 ≤ B.len t ^ (3 + B.α) * (A * B.d t * B.len t ^ (-3 : ℝ)) * (wt (B.len t) (z - y) * D (z - y)) := by
    have hD0 := h1 (z - y)
    have w1 := one_le_wt hr (z - x)
    have w2 := one_le_wt hr (z - y)
    have w3 : wt (B.len t) (x - y) ≤ wt (B.len t) (z - x) * wt (B.len t) (z - y) := by
      have h := wt_add_le hr (x - z) (z - y)
      rw [sub_add_sub_cancel] at h
      exact h.trans_eq (by rw [MovingWeights.wt_sub_comm])
    have h6 : D (z - y) ≤ A * B.d t * B.len t ^ (-3 : ℝ) := by
      refine (h4 (z - y)).trans ?_
      rw [← mul_assoc]
      refine mul_le_of_le_one_right (mul_nonneg (mul_nonneg hA.le hd0.le) (Real.rpow_nonneg hr.le _)) (Real.rpow_le_one_of_one_le_of_nonpos w2 ?_)
      have : 0 ≤ alphaExp B.ε := le_trans (by norm_num) hα.1
      linarith
    have h7 : fac B t x z ^ 2 = B.len t ^ (3 + B.α) / wt (B.len t) (z - x) ^ 2 := by
      rw [fac, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 2
      push_cast
      ring
    have hp : 0 ≤ B.len t ^ (3 + B.α) := Real.rpow_nonneg hr.le _
    have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs
    rw [e2, mul_pow, mul_pow, h7]
    calc _ ≤ wt (B.len t) (z - x) * wt (B.len t) (z - y) * (1 * (B.len t ^ (3 + B.α) / wt (B.len t) (z - x) ^ 2 * D (z - y) ^ 2)) := by
          gcongr
      _ = B.len t ^ (3 + B.α) * D (z - y) * (wt (B.len t) (z - y) * D (z - y)) * (wt (B.len t) (z - x))⁻¹ := by field_simp
      _ ≤ B.len t ^ (3 + B.α) * D (z - y) * (wt (B.len t) (z - y) * D (z - y)) :=
          mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ w1)
      _ ≤ _ := by gcongr
  refine (sum_le_sum fun y _ => h5 y).trans ?_
  rw [← mul_sum]
  have h8 : ∑ y, wt (B.len t) (z - y) * D (z - y) ≤ (1 + A) * B.d t := by
    refine (Equiv.sum_comp (Equiv.subLeft z) fun y => wt (B.len t) y * D y).trans_le ?_
    have h9 (y : TorusSite B.N) : wt (B.len t) y * D y = D y + (B.len t)⁻¹ * (torusNorm y * D y) := by rw [wt]; ring
    simp only [h9]
    rw [sum_add_distrib, ← mul_sum, h2]
    have h10 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hr.le)
    have h11 : (B.len t)⁻¹ * (A * B.len t * cutMass B.ε (B.len t)) = A * B.d t := by
      rw [LowerBlock.d]
      field_simp
    rw [h11] at h10
    change B.d t + _ ≤ _
    linarith
  have h12 : B.len t ^ (3 + B.α) * (A * B.d t * B.len t ^ (-3 : ℝ)) = A * (B.d t * B.len t ^ alphaExp B.ε) := by
    have : B.len t ^ (3 + B.α) * B.len t ^ (-3 : ℝ) = B.len t ^ alphaExp B.ε := by
      rw [← Real.rpow_add hr, LowerBlock.α]
      congr 1
      ring
    rw [← this]
    ring
  rw [h12]
  have h13 := (hB.mass_le t).trans ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))
  calc _ ≤ A * (1 + |C|) * ((1 + A) * B.d t) := mul_le_mul (mul_le_mul_of_nonneg_left h13 hA.le) h8 (sum_nonneg fun y _ => mul_nonneg (wt_pos hr _).le (h1 _)) (by positivity)
    _ = _ := by ring

end

end Phi44Eps.Proofs.CoarseDeriv
