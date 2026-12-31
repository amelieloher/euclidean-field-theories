module

public import Phi44Eps.Defs.S16.Setting
import Phi44Eps.Proofs.Foundations.HeatShape.Contour
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The kernel of `e^{tΔ}`, `0 ≤ t ≤ u²`, and the sizes of observations

Paper `paper/phi44eps.tex`, line 6932: the kernel `𝒦` of `e^{(r²-ρ²)Δ/2}`, and line 6943: "The size grows only logarithmically, so `∑ₓ 𝒦(x-y) e(x) ≤ C e(y)`" (`sum_heat_mul_size_le`). The exponential
moment `∑ₓ e^{|x|/u} p_t(x)` is bounded for all `0 ≤ t ≤ u²`; for `t = u²` this is `sum_exp_mul_smoothing_le` of `S9/Tangent/Moment`, and the proof is the same.
-/

public section

open scoped Matrix

namespace Phi44Eps.Proofs.TestVector

variable {N : ℕ} [NeZero N]

private theorem exp_siteNorm_le {τ : ℝ} (hτ : 0 ≤ τ) (z : Site) :
    Real.exp (τ * siteNorm z) ≤ ∑ σ ∈ Fintype.piFinset fun _ : Fin 3 => ({τ, -τ} : Finset ℝ), Cutoff.expWeight σ z := by
  have h1 (k : Fin 3) : Real.exp (τ * |(z k : ℝ)|) ≤ ∑ s ∈ ({τ, -τ} : Finset ℝ), Real.exp (s * z k) := by
    have h2 {s : ℝ} (hs : s ∈ ({τ, -τ} : Finset ℝ)) : Real.exp (s * z k) ≤ ∑ s ∈ ({τ, -τ} : Finset ℝ), Real.exp (s * z k) :=
      Finset.single_le_sum (f := fun s : ℝ => Real.exp (s * z k)) (fun s _ => (Real.exp_pos _).le) hs
    rcases abs_cases (z k : ℝ) with h | h
    · rw [h.1]
      exact h2 (by simp)
    · rw [h.1, mul_neg, ← neg_mul]
      exact h2 (by simp)
  calc Real.exp (τ * siteNorm z) ≤ Real.exp (∑ k, τ * |(z k : ℝ)|) := by
        rw [← Finset.mul_sum]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (KernelBounds.siteNorm_le_sum z) hτ)
    _ = ∏ k, Real.exp (τ * |(z k : ℝ)|) := Real.exp_sum _ _
    _ ≤ ∏ k, ∑ s ∈ ({τ, -τ} : Finset ℝ), Real.exp (s * z k) := Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ => h1 k
    _ = _ := by
        rw [Finset.prod_univ_sum]
        exact Finset.sum_congr rfl fun σ _ => (Real.exp_sum _ _).symm

/-- The bound of the exponential moment. -/
@[expose] noncomputable def heatConst : ℝ := 8 * Real.exp (3 * Real.exp (1 / 2))

theorem heatConst_pos : 0 < heatConst := by unfold heatConst; positivity

/-- `∑ₓ e^{|x|/u} p_t(x)` is at most an absolute constant for `u ≥ 1` and `0 ≤ t ≤ u²`, on every torus. -/
theorem sum_exp_mul_heat_le (N : ℕ) [NeZero N] {t u : ℝ} (hu : 1 ≤ u) (ht : 0 ≤ t) (htu : t ≤ u ^ 2) :
    ∑ x : TorusSite N, Real.exp (torusNorm x / u) * torusHeatKernel N t x ≤ heatConst := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have h1 := Periodisation.hasSum_of_fibres N (f := fun z => heatKernel t z * Real.exp (torusNorm (torusProj N z) / u))
    (F := fun x => torusHeatKernel N t x * Real.exp (torusNorm x / u)) fun x => by
      refine ((Kernels.hasSum_torusHeatKernel N ht x).mul_right (Real.exp (torusNorm x / u))).congr_fun fun z => ?_
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
  have hrate (σ : Fin 3 → ℝ) (hσ : σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ)) : t * Cutoff.expRate σ ≤ 3 * Real.exp (1 / 2) := by
    have h2 : 2 * u ^ 2 * (Real.cosh u⁻¹ - 1) ≤ 1 ^ 2 * Real.exp (1 ^ 2 / 2) := HeatShape.cosh_shift_le (one_le_pow₀ hu) (by field_simp)
    have h3 (k : Fin 3) : Real.cosh (σ k) = Real.cosh u⁻¹ := by
      have h4 := Fintype.mem_piFinset.1 hσ k
      rw [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h4 | h4 <;> simp [h4]
    have h5 : 0 ≤ Real.cosh u⁻¹ - 1 := sub_nonneg.2 (Real.one_le_cosh _)
    have h6 := mul_le_mul_of_nonneg_right htu h5
    rw [Cutoff.expRate, Fin.sum_univ_three, h3, h3, h3]
    norm_num at h2 ⊢
    linarith
  have h5 := hasSum_sum fun σ (_ : σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ)) => Cutoff.hasSum_heatKernel_mul_expWeight ht σ
  calc _ = ∑ x, torusHeatKernel N t x * Real.exp (torusNorm x / u) := Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ), Real.exp (t * Cutoff.expRate σ) := by
        refine hasSum_le (fun z => ?_) h1 h5
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (exp_siteNorm_le (inv_nonneg.2 hu0.le) z)) (Kernels.heatKernel_nonneg ht z)
        rw [Real.exp_le_exp, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (FiniteSet.torusNorm_torusProj_le z) (inv_nonneg.2 hu0.le)
    _ ≤ ∑ σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ), Real.exp (3 * Real.exp (1 / 2)) :=
        Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.2 (hrate σ hσ)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, heatConst]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h6 : (Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ)).card ≤ 8 := by
          rw [Fintype.card_piFinset, Fin.prod_univ_three]
          have h7 : ({u⁻¹, -u⁻¹} : Finset ℝ).card ≤ 2 := Finset.card_le_two
          calc _ ≤ 2 * 2 * 2 := Nat.mul_le_mul (Nat.mul_le_mul h7 h7) h7
            _ = 8 := rfl
        exact_mod_cast h6

private theorem weight_le_exp {a : ℝ} (ha : 0 ≤ a) : √(Real.log (Real.exp 1 + a)) ≤ Real.exp a := by
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have h2 : Real.exp 1 + a ≤ Real.exp (1 + a) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp a, Real.add_one_le_exp (1 : ℝ), Real.exp_pos 1]
  have h3 : Real.log (Real.exp 1 + a) ≤ 1 + a := (Real.log_le_log (by positivity) h2).trans_eq (Real.log_exp _)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.add_one_le_exp a]⟩

/-- **The size grows only logarithmically** (line 6943): `∑ₓ p_t(x-y) ς_{s,x}(k) ≤ C ς_{s,y}(k)` for `0 ≤ t ≤ s²`, `s ≥ 1`. -/
theorem sum_heat_mul_size_le {ε s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) (hts : t ≤ s ^ 2) (k : TorusField N) (y : TorusSite N) :
    ∑ x, torusHeatKernel N t (x - y) * obsSize ε s x k ≤ heatConst * obsSize ε s y k := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have h1 := sum_exp_mul_heat_le N hs ht hts
  rw [← Equiv.sum_comp (Equiv.subRight y)] at h1
  have h2 : 0 ≤ obsSize ε s y k := zero_le_one.trans (one_le_obsSize hs0.le y k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 h2)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h3 := (obsSizeShift N ε s k x y hs0).1
  have h4 := weight_le_exp (div_nonneg (FiniteSet.torusNorm_nonneg (x - y)) hs0.le)
  rw [Equiv.subRight_apply, mul_comm (Real.exp _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4 h2)) (Kernels.torusHeatKernel_nonneg N ht _)

/-- The kernel `𝒦` of `e^{(r²-ρ²)Δ/2}` (line 6932), as a matrix. -/
@[expose] noncomputable def gapKernel (M : ObsModel) (ρ r : ℝ) : M.Mat := Matrix.circulant (torusHeatKernel M.N ((r ^ 2 - ρ ^ 2) / 2))

variable {M : ObsModel} {ρ r : ℝ}

private theorem gap_nonneg (hρ : 0 ≤ ρ) (hr : ρ ≤ r) : 0 ≤ (r ^ 2 - ρ ^ 2) / 2 := by nlinarith

theorem gapKernel_nonneg (hρ : 0 ≤ ρ) (hr : ρ ≤ r) (x y : TorusSite M.N) : 0 ≤ gapKernel M ρ r x y :=
  Kernels.torusHeatKernel_nonneg M.N (gap_nonneg hρ hr) (x - y)

theorem sum_gapKernel (M : ObsModel) (ρ r : ℝ) (x : TorusSite M.N) : ∑ y, gapKernel M ρ r x y = 1 :=
  ((Equiv.subLeft x).sum_comp fun w => torusHeatKernel M.N ((r ^ 2 - ρ ^ 2) / 2) w).trans (Kernels.sum_torusHeatKernel M.N _)

theorem sum_gapKernel_left (M : ObsModel) (ρ r : ℝ) (y : TorusSite M.N) : ∑ x, gapKernel M ρ r x y = 1 :=
  ((Equiv.subRight y).sum_comp fun w => torusHeatKernel M.N ((r ^ 2 - ρ ^ 2) / 2) w).trans (Kernels.sum_torusHeatKernel M.N _)

theorem sum_gapKernel_mul_size_le {s : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ r) (hrs : r ≤ s) (hs : 1 ≤ s) (k : M.Fld) (y : TorusSite M.N) :
    ∑ x, gapKernel M ρ r x y * M.size s x k ≤ heatConst * M.size s y k :=
  sum_heat_mul_size_le hs (gap_nonneg hρ hr) (by nlinarith) k y

/-- `K_r^{1/2} = K_ρ^{1/2} 𝒦` (line 6932). -/
theorem smooth_eq (M : ObsModel) (ρ r : ℝ) : M.smooth r = M.smooth ρ * gapKernel M ρ r := by
  have h := MobilityBounds.heat_mul (N := M.N) (ρ ^ 2 / 2) ((r ^ 2 - ρ ^ 2) / 2)
  rw [show ρ ^ 2 / 2 + (r ^ 2 - ρ ^ 2) / 2 = r ^ 2 / 2 by ring] at h
  exact h.symm

end Phi44Eps.Proofs.TestVector
