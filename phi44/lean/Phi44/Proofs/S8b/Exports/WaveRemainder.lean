module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S7.Ref.WeightedForm
import Phi44.Proofs.S7.Convex.Geometry

/-!
# Contracting the derivative of the force remainder

At paper line 2612, the fourth derivative of the energy remainder is
summed against one wave coefficient to bound the third derivative of its force.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem exports_envGrowth_sum_snoc {r L : ℝ}
    (hL : ∀ x : TorusSite N, ∑ y, Real.exp (-r * torusDist x y) ≤ L)
    (xs : Fin 3 → TorusSite N) (φ : TorusField N) :
    ∑ y, envGrowth r 1 (Fin.snoc xs y) φ ≤ L * envGrowth r 1 xs φ := by
  classical
  have hs (x y : TorusSite N) :
      Real.exp (-r * ∑ i, torusDist x (Fin.snoc (α := fun _ => TorusSite N) xs y i)) =
        Real.exp (-r * ∑ i, torusDist x (xs i)) * Real.exp (-r * torusDist x y) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_add, Real.exp_add]
  unfold envGrowth
  simp only [Pi.one_apply, one_mul, hs]
  rw [Finset.sum_comm]
  have he (x : TorusSite N) :
      ∑ y, Real.exp (-r * ∑ i, torusDist x (xs i)) * Real.exp (-r * torusDist x y) *
        ∑ u, Real.exp (-r * torusDist x u + |φ u|) =
        (∑ y, Real.exp (-r * torusDist x y)) *
          (Real.exp (-r * ∑ i, torusDist x (xs i)) * ∑ u, Real.exp (-r * torusDist x u + |φ u|)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [he, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_right (hL x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private theorem exports_sitePartial_snoc (R : TorusField N → ℝ) (hR : ContDiff ℝ ∞ R)
    (y : TorusSite N) (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntry 3 (sitePartial y R) φ xs = derivEntry 4 R φ (Fin.snoc xs y) := by
  have hf : ContDiff ℝ 3 (fderiv ℝ R) := hR.fderiv_right (by simp)
  unfold derivEntry sitePartial
  rw [iteratedFDeriv_succ_apply_right (n := 3)]
  have hinit : Fin.init (fun i : Fin 4 => (Pi.single (Fin.snoc (α := fun _ => TorusSite N) xs y i) (1 : ℝ) : TorusField N)) =
      (fun i : Fin 3 => Pi.single (xs i) 1) := by
    funext i
    simp only [Fin.init, Fin.snoc_castSucc]
  have hlast : (Pi.single (Fin.snoc (α := fun _ => TorusSite N) xs y (Fin.last 3)) (1 : ℝ) : TorusField N) =
      Pi.single y 1 := by rw [Fin.snoc_last]
  rw [hinit, hlast]
  exact iteratedFDeriv_clm_apply_const_apply (i := 3) hf le_rfl (x := φ)
    (u := Pi.single y 1) (m := fun k => Pi.single (xs k) 1)

/-- The project’s envelope bound for the third derivative of the contracted remainder force. -/
public theorem exports_wave_remainder_third_bound {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (R : TorusField N → ℝ) (_hR : ContDiff ℝ ∞ R)
      (K : ℝ), 0 ≤ K → DerivBound r 4 R K → ∀ (j : TorusSite N) (φ : TorusField N)
        (xs : Fin 3 → TorusSite N),
        ‖derivEntryC 3 (fun ψ => ∑ y, waveCoeff j y * (sitePartial y R ψ : ℂ)) φ xs‖ ≤
          C * K * ((N : ℝ) ^ 2)⁻¹ * envGrowth r 1 xs φ := by
  obtain ⟨C, hC, hrow⟩ := torusDist1_exp_row_le (half_pos hr)
  refine ⟨C, hC, ?_⟩
  intro N _ R hR K hK hD j φ xs
  have hs (x : TorusSite N) : ∑ y, Real.exp (-r * torusDist x y) ≤ C := by
    refine (Finset.sum_le_sum (fun y _ => Real.exp_le_exp.mpr ?_)).trans (hrow N x)
    nlinarith only [torusDist1_le_two_dist x y, hr, mul_le_mul_of_nonneg_left (torusDist1_le_two_dist x y) hr.le]
  have hcl (y : TorusSite N) : ContDiff ℝ ∞ (sitePartial y R) :=
    (hR.fderiv_right (by simp)).clm_apply contDiff_const
  have ht (y : TorusSite N) : ContDiff ℝ 3 (fun ψ => waveCoeff j y * (sitePartial y R ψ : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((hcl y).of_le (by simp)))
  have hq (y : TorusSite N) :
      derivEntryC 3 (fun ψ => waveCoeff j y * (sitePartial y R ψ : ℂ)) φ xs =
        waveCoeff j y * (derivEntry 4 R φ (Fin.snoc xs y) : ℂ) := by
    let B : ℝ →L[ℝ] ℂ := waveCoeff j y • Complex.ofRealCLM
    change iteratedFDeriv ℝ 3 (B ∘ sitePartial y R) φ (fun i => Pi.single (xs i) 1) = _
    rw [B.iteratedFDeriv_comp_left ((hcl y).of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt le_rfl]
    change B (derivEntry 3 (sitePartial y R) φ xs) = _
    rw [exports_sitePartial_snoc R hR]
    rfl
  unfold derivEntryC
  rw [iteratedFDeriv_fun_sum_apply (fun y _ => (ht y).contDiffAt), sum_apply]
  change ‖∑ y, derivEntryC 3 (fun ψ => waveCoeff j y * (sitePartial y R ψ : ℂ)) φ xs‖ ≤ _
  simp_rw [hq]
  have hcoeff (y : TorusSite N) : ‖waveCoeff j y‖ = ((N : ℝ) ^ 2)⁻¹ := by
    simp only [waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc
    _ ≤ ∑ y, ‖waveCoeff j y * (derivEntry 4 R φ (Fin.snoc xs y) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * K * ∑ y, envGrowth r 1 (Fin.snoc xs y) φ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        rw [norm_mul, hcoeff, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hD φ _) (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (exports_envGrowth_sum_snoc hs xs φ)
        (show 0 ≤ ((N : ℝ) ^ 2)⁻¹ * K by positivity)
      convert hh using 1
      ring

end Phi44.Proofs
