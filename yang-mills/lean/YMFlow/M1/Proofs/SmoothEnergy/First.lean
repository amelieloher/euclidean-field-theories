module

public import YMFlow.M1.Proofs.SmoothEnergy.Apply
public import YMFlow.M1.Proofs.SmoothEnergy.Interp
public import YMFlow.M1.Proofs.SmoothEnergy.Asym
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.SUChart.SUChart06

/-!
# SmoothEnergy: the `L²` norm of the first derivatives of `Υ` (source 07:302-318)

`first_l2`: for `Cp ≥ 1` with `Body F m hm Cp`, `1 ≤ m`, and `Mean` at the level (`D`): every first
derivative of `Υ` in a unit direction has `L²(μ)` norm at most `exp(tau0 c₁ D (log α))`, where
`exp(2 c₁) = 4 Cp² (1/c + 1)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem body_mono {F : Flow K} {m : ℕ} {hm : F.Def m} {C C' : ℝ} (h : Pointwise.Body F m hm C)
    (hC : C ≤ C') : Pointwise.Body F m hm C' := by
  obtain ⟨⟨h1, h2, h3⟩, hΥ, hH, hup, hcurve, hd⟩ := h
  have hα3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hα : 0 < F.βs m := by linarith
  refine ⟨⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hC hα.le)⟩, hΥ, hH, fun U => ?_, fun U A => ?_,
    fun k hk1 hk6 es As hA U => ?_⟩
  · exact (hup U).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (Nat.cast_nonneg _))
  · refine ⟨(hcurve U A).1, fun s => le_trans ?_ ((hcurve U A).2 s)⟩
    have : 0 ≤ ∑ e, ‖A e‖ ^ 2 := Finset.sum_nonneg fun e _ => by positivity
    have := mul_le_mul_of_nonneg_right hC (mul_nonneg hα.le this)
    nlinarith
  · exact (hd k hk1 hk6 es As hA U).trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- `α / min(τ,8) ≤ (1/c + 1) α^{3/2}`. -/
theorem alpha_div_theta {c τ α t : ℝ} (hc : 0 < c) (hα : 1 ≤ α)
    (h : c ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp t) (ht : t ≤ 0) :
    0 < τ ∧ α / min τ 8 ≤ (1 / c + 1) * α ^ (3 / 2 : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hr : 0 < α ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hα0 _
  have hr1 : 1 ≤ α ^ (1 / 2 : ℝ) := Real.one_le_rpow hα (by norm_num)
  have he : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
  have hτ : 0 < τ := by
    by_contra hneg
    rw [not_lt] at hneg
    have : τ * α ^ (1 / 2 : ℝ) * Real.exp t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hr.le) (Real.exp_pos t).le
    linarith
  refine ⟨hτ, ?_⟩
  have h32 : α ^ (3 / 2 : ℝ) = α * α ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hα0, Real.rpow_one]
  rw [h32]
  have hcτ : c ≤ τ * α ^ (1 / 2 : ℝ) := by
    have : τ * α ^ (1 / 2 : ℝ) * Real.exp t ≤ τ * α ^ (1 / 2 : ℝ) :=
      mul_le_of_le_one_right (by positivity) he
    linarith
  rcases le_total τ 8 with h8 | h8
  · rw [min_eq_left h8, div_le_iff₀ hτ]
    have : 1 / c * (α * α ^ (1 / 2 : ℝ)) * τ = α * (τ * α ^ (1 / 2 : ℝ)) / c := by field_simp
    have h2 : α ≤ α * (τ * α ^ (1 / 2 : ℝ)) / c := by
      rw [le_div_iff₀ hc]; nlinarith
    have h3 : 0 ≤ α * α ^ (1 / 2 : ℝ) * τ := by positivity
    nlinarith
  · rw [min_eq_right h8, div_le_iff₀ (by norm_num)]
    have : 0 ≤ 1 / c * (α * α ^ (1 / 2 : ℝ)) := by positivity
    nlinarith

/-- The constant of the exponent. -/
def cOne (Cp c : ℝ) : ℝ := Real.log (4 * Cp ^ 2 * (1 / c + 1)) / 2

theorem exp_tau0_sq {Cp c α D : ℝ} (hCp : 1 ≤ Cp) (hc : 0 < c) (hα : 0 < α) :
    Real.exp (tau0 (cOne Cp c) D (Real.log α)) ^ 2 =
      4 * Cp ^ 2 * (1 / c + 1) * α ^ (3 / 2 : ℝ) * Real.exp (-(Real.log α ^ (D + 3))) := by
  have hpos : 0 < 4 * Cp ^ 2 * (1 / c + 1) := by positivity
  conv_rhs => rw [← Real.exp_log hpos]
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hα, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold tau0 cOne
  push_cast
  ring

theorem first_l2 (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp D : ℝ} (hCp : 1 ≤ Cp) (hB : Pointwise.Body F m hm Cp)
    (hΥi : Integrable (F.Upsilon m hm) (F.law m hm))
    (hNi : Integrable (fun U => (plaqCount (F.tau m hm / 2) U : ℝ)) (F.law m hm))
    (hT : |∫ U, F.Upsilon m hm U ∂(F.law m hm)| + F.βs m ^ 2 *
        ∫ U, (plaqCount (F.tau m hm / 2) U : ℝ) ∂(F.law m hm) ≤
      ((F.side m : ℕ) : ℝ) ^ 4 * Real.exp (-(Real.log (F.βs m) ^ (D + 3))))
    (hlaw : ∀ Θ : Sym (Torus (F.side m)), (F.law m hm).map (fun V => Θ.pull V) = F.law m hm)
    (hE : SymInv (F.energyAt m hm))
    (e : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N)) (hA : IsUnitFieldAt e A) :
    eLpNorm (mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => A)) 2 (F.law m hm) ≤
      ENNReal.ofReal (Real.exp (tau0 (cOne Cp K.c) D (Real.log (F.βs m)))) := by
  obtain ⟨-, hΥ, -, hup, hcurve, hd⟩ := hB
  have hα3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hα1 : 1 ≤ F.βs m := by linarith
  have hα0 : 0 < F.βs m := by linarith
  have ⟨hτ, hdiv⟩ := alpha_div_theta K.c_pos hα1 (F.adm m hm).tau_bounds.1
    (neg_nonpos.2 (sq_nonneg _))
  have hd1 : ∀ (e : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N)), IsUnitFieldAt e A →
      ∀ U, |mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => A)  U| ≤ Cp * F.βs m := by
    intro e A hA U
    have h := hd 1 le_rfl (by norm_num) (fun _ => e) (fun _ => A) (fun _ => hA) U
    have := abs_nonneg (mixedDeriv (F.energyAt m hm) (fun _ : Fin 1 => A) U)
    simpa using (by linarith : |mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => A) U| ≤ Cp * F.βs m ^ 1)
  have hgrad := lintegral_grad_le hmul hconj hinv hexp hCp hα1 hτ hΥ hd1 hcurve hup hΥi hNi hT
    (fun Θ U => Upsilon_inv F hm hE Θ U) hlaw e
  have hX : 0 ≤ Real.exp (-(Real.log (F.βs m) ^ (D + 3))) := (Real.exp_pos _).le
  have hCp0 : 0 < Cp := by linarith
  have hbd : 4 * Cp ^ 2 * F.βs m / min (F.tau m hm) 8 * Real.exp (-(Real.log (F.βs m) ^ (D + 3))) ≤
      Real.exp (tau0 (cOne Cp K.c) D (Real.log (F.βs m))) ^ 2 := by
    rw [exp_tau0_sq hCp K.c_pos hα0]
    have h4 : 0 ≤ 4 * Cp ^ 2 := by positivity
    calc 4 * Cp ^ 2 * F.βs m / min (F.tau m hm) 8 * Real.exp (-(Real.log (F.βs m) ^ (D + 3)))
        = 4 * Cp ^ 2 * (F.βs m / min (F.tau m hm) 8) * Real.exp (-(Real.log (F.βs m) ^ (D + 3))) := by
          ring
      _ ≤ 4 * Cp ^ 2 * ((1 / K.c + 1) * F.βs m ^ (3 / 2 : ℝ)) *
            Real.exp (-(Real.log (F.βs m) ^ (D + 3))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv h4) hX
      _ = _ := by ring
  have hf : ∀ U, ‖mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => A) U‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (‖lieGrad (F.Upsilon m hm) U e‖ ^ 2) := by
    intro U
    have h1 := abs_mixedDeriv_le_norm_lieGrad (U := U)
      (((Lib.SUChart.contDiffAt_chartF hΥ U).differentiableAt (by simp))) hA
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  refine eLpNorm_two_le_of_lintegral (Real.exp_pos _).le ?_
  exact (lintegral_mono hf).trans (hgrad.trans (ENNReal.ofReal_le_ofReal hbd))

end YMFlow.M1.SmoothEnergy
