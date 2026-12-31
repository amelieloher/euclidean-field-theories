module

public import Phi44Eps.Proofs.S17.Upper.Inputs
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Masses of the kernels and elementary bounds, for the proof of e.junc.cell

Consequences of `CellInputs` for the kernels of `K_r^{1/2}` and `G_s` with the weights at the scale `R` (paper, lines 6019, 7188).
-/

public section

open Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {K : GoodTorusConstants} {c C₁ C₂ E Rmax : ℝ} {J : JunctionConstants} {M : ObsModel}

theorem CellInputs.Λ_pos (I : CellInputs K c C₁ C₂ E J M Rmax) : 0 < J.Λ := lt_of_lt_of_le (by norm_num) I.Λ_ge

theorem CellInputs.one_le (I : CellInputs K c C₁ C₂ E J M Rmax) : 1 ≤ J.Λ := le_trans (by norm_num) I.Λ_ge

theorem CellInputs.k_large (I : CellInputs K c C₁ C₂ E J M Rmax) : 1000 ≤ J.k := by
  have h := I.k_ge
  have h0 := abs_nonneg E
  norm_num [junctionC₄, junctionC₃] at h
  linarith only [h, h0]

theorem CellInputs.alpha_bounds (I : CellInputs K c C₁ C₂ E J M Rmax) : 3 / 2 ≤ M.α ∧ M.α ≤ 8 / 5 := by
  change 3 / 2 ≤ (3 + M.ε) / 2 ∧ (3 + M.ε) / 2 ≤ 8 / 5
  constructor <;> linarith only [I.adm.ε_nonneg, I.adm.ε_le]

/-- `e^{c/4} ≤ Λ`. -/
theorem CellInputs.exp_le (I : CellInputs K c C₁ C₂ E J M Rmax) : Real.exp (c / 4) ≤ J.Λ := by
  have h1 : Real.exp (c / 4) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith only [I.c_le])
  have h2 := I.Λ_ge
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  norm_num at h2
  linarith only [h1, h2, h3]

theorem mass_nonneg {A : M.Mat} (a : ℝ) (hA : ∀ x, 0 ≤ A x 0) : 0 ≤ mass a A := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hA x)

theorem smooth_entry_nonneg (r : ℝ) (x y : TorusSite M.N) : 0 ≤ M.smooth r x y := heat_nonneg (by positivity) x y

theorem isConv_smooth (r : ℝ) : IsConv (M.smooth r) := isConv_heat (N := M.N) (r ^ 2 / 2)

/-- The entries of `D_{s,R}` are nonnegative (copied from the private lemma of `S17/Long/FarTerm`). -/
theorem window_entry_nonneg (hM : M.IsAdmissible) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R) (x y : TorusSite M.N) : 0 ≤ M.window s (.ofReal R) x y := by
  rcases hsR.eq_or_lt with rfl | hlt
  · rw [M.window_same hs.le]
    exact le_rfl
  · exact ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hs ((ENNReal.ofReal_lt_ofReal_iff (hs.trans hlt)).2 hlt) x y

/-- The mass of `K_r^{1/2}` is at most `Λ`. -/
theorem CellInputs.mass_smooth (I : CellInputs K c C₁ C₂ E J M Rmax) {r a : ℝ} (hr : 2 ≤ r) (ha : 0 ≤ a) (har : a * r ≤ 1) : mass a (M.smooth r) ≤ J.Λ := by
  have h1 : 1 ≤ r ^ 2 / 2 := by nlinarith only [hr, sq_nonneg (r - 2)]
  have h2 : a * √(r ^ 2 / 2) ≤ 1 := (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (show r ^ 2 / 2 ≤ r ^ 2 by nlinarith only [sq_nonneg r])).trans_eq (Real.sqrt_sq (by linarith only [hr]))) ha).trans har
  have h := heat_moment_le M.N h1 h2
  refine le_trans ?_ I.moment_le
  simpa only [mass, ← heat_half, heat_apply_zero, mul_comm] using h

/-- The mass of `G_s` is at most `Λ s^α`. -/
theorem CellInputs.mass_cov (I : CellInputs K c C₁ C₂ E J M Rmax) {s a : ℝ} (hs : M.s₀ ≤ s) (hsR : s ≤ Rmax) (ha : a ≤ 8 * c / s) :
    mass a (M.cov (.ofReal s)) ≤ J.Λ * s ^ M.α := by
  refine (sum_le_sum fun x _ => ?_).trans (I.cov_sum s hs hsR)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (I.cov_nonneg s hs hsR x)
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem CellInputs.cov_entry_nonneg (I : CellInputs K c C₁ C₂ E J M Rmax) {s : ℝ} (hs : M.s₀ ≤ s) (hsR : s ≤ Rmax) (x y : TorusSite M.N) :
    0 ≤ M.cov (.ofReal s) x y := by
  rw [isConv_cov M (.ofReal s) x y]
  exact I.cov_nonneg s hs hsR _

theorem mass_abs_of_nonneg {A : M.Mat} (a : ℝ) (hA : ∀ x, 0 ≤ A x 0) : mass a (fun x y => |A x y|) = mass a A :=
  sum_congr rfl fun x _ => congrArg _ (abs_of_nonneg (hA x))

/-- `‖𝒦‖` is the mass at the rate `c/(2R)`. -/
theorem kernelNorm_eq_mass (c R : ℝ) (A : M.Mat) : kernelNorm c R (fun x => A x 0) = mass (c / (2 * R)) A :=
  sum_congr rfl fun x _ => by rw [mul_comm]; congr 2; ring

/-- `ς_{R,y}(h) ≤ (1 + |y-x|/R) ς_{R,x}(h)`. -/
theorem size_shift_linear {R : ℝ} (hR : 0 < R) (h : M.Fld) (x y : TorusSite M.N) : M.size R y h ≤ (1 + torusNorm (y - x) / R) * M.size R x h := by
  refine ((obsSizeShift M.N M.ε R h y x hR).1).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_obsSize hR.le x h)))
  have hd : 0 ≤ torusNorm (y - x) / R := div_nonneg (norm_nonneg _) hR.le
  set d := torusNorm (y - x) / R
  have he := Real.exp_one_gt_two
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (Real.exp 1 + d) / Real.exp 1 by positivity)
  rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h1
  have h2 : (Real.exp 1 + d) / Real.exp 1 ≤ 1 + d := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    nlinarith only [he, hd]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith only [h1, h2, hd]

end Phi44Eps.Proofs.Upper
