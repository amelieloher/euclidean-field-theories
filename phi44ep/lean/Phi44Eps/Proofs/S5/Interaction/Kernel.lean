module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# The interaction `J_R` as a time integral and on the torus

Paper `paper/phi44eps.tex`, lines 749–761. Off the diagonal `J_R(x) = c_α ∫₀^{R²} p_t(x) t^{-1-α/2} dt`, and the matrix `J_R` of the torus is the sum of the kernel on `ℤ³` over the
periodic images. The constant `c_α` is positive and depends continuously on `ε ∈ [0, 1/5]`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Interaction

/-! ### The constant `c_α` -/

theorem subordConst_pos {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : 0 < subordConst ε := by
  have h0 := hε.1
  have h1 := hε.2
  exact div_pos (by rw [alphaExp]; linarith) (Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith))

theorem continuousOn_subordConst : ContinuousOn subordConst (Icc (0 : ℝ) (1 / 5)) := by
  intro ε hε
  have h0 := hε.1
  have h1 := hε.2
  have hpos : 0 < 1 - alphaExp ε / 2 := by rw [alphaExp]; linarith
  have ha : Continuous fun ε : ℝ => alphaExp ε / 2 := by unfold alphaExp; fun_prop
  have hG : ContinuousAt Real.Gamma (1 - alphaExp ε / 2) :=
    (Real.differentiableAt_Gamma fun m h => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith).continuousAt
  have hG' : ContinuousAt (fun ε : ℝ => Real.Gamma (1 - alphaExp ε / 2)) ε :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun ε : ℝ => 1 - alphaExp ε / 2) hG (continuous_const.sub ha).continuousAt
  exact (ha.continuousAt.div hG' (Real.Gamma_pos_of_pos hpos).ne').continuousWithinAt

theorem exists_subordConst_le : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Icc (0 : ℝ) (1 / 5), subordConst ε ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn continuousOn_subordConst
  exact ⟨|C| + 1, by positivity, fun ε hε => (le_abs_self _).trans ((hC ε hε).trans ((le_abs_self C).trans (by linarith)))⟩

/-! ### The interaction off the diagonal -/

theorem cutKernelTop_of_ne_top (ε : ℝ) {R : ℝ≥0∞} (hR : R ≠ ⊤) : cutKernelTop ε R = cutKernel ε R.toReal := by simp [cutKernelTop, hR]

theorem interactionKernel_of_ne {x : Site} (hx : x ≠ 0) (ε lam : ℝ) (D : Site → ℝ) : interactionKernel ε lam D x = -kineticKernel ε x - D x := by
  simp only [interactionKernel, hx, ite_false]
  ring

/-- "Off the diagonal, `J_R` is the part of (e.subordination) with the heat times `t < R²`" (line 754). -/
theorem interactionKernel_eq_integral {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ} {x : Site} (hx : x ≠ 0) :
    interactionKernel ε lam (cutKernel ε R) x = subordConst ε * ∫ t in Ioc 0 (R ^ 2), heatKernel t x * t ^ (-1 - alphaExp ε / 2) := by
  obtain ⟨hi, he⟩ := (kernelRowSums ε hε).2.1 x hx
  have hR : (0 : ℝ) ≤ R ^ 2 := sq_nonneg R
  rw [interactionKernel_of_ne hx, he, cutKernel, ← mul_sub, ← Ioc_union_Ioi_eq_Ioi hR,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hR)),
    add_sub_cancel_right]

theorem cutKernelTop_nonneg {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} (hR : 0 < R) (x : Site) : 0 ≤ cutKernelTop ε R x := by
  by_cases h : R = ⊤
  · simp [cutKernelTop, h]
  · rw [cutKernelTop_of_ne_top ε h]
    exact ((kernelRowSums ε hε).2.2.1 _ (ENNReal.toReal_pos hR.ne' h)).1 x

theorem summable_cutKernelTop {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} (hR : 0 < R) : Summable (cutKernelTop ε R) := by
  by_cases h : R = ⊤
  · rw [show cutKernelTop ε R = 0 by simp [cutKernelTop, h]]
    exact summable_zero
  · rw [cutKernelTop_of_ne_top ε h]
    exact ((kernelRowSums ε hε).2.2.1 _ (ENNReal.toReal_pos hR.ne' h)).2.summable

theorem summable_cutInteraction {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) : Summable (cutInteraction ε lam R) :=
  (((kernelRowSums ε hε).1.summable.add (hasSum_ite_eq (0 : Site) lam).summable).add (summable_cutKernelTop hε hR)).neg

/-! ### The torus -/

/-- The entries of the matrix `J_R` of the torus are the sums of `J_R` over the periodic images; the mass is added at the origin only. -/
theorem hasSum_torusCutInteraction (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) (x y : TorusSite N) :
    HasSum (fun z : Site => if torusProj N z = x - y then cutInteraction ε 0 R z else 0)
      (torusCutInteraction N ε lam R x y + if x = y then lam else 0) := by
  have hε1 : ε < 1 := by linarith [hε.2]
  have hA := Periodisation.hasSum_torusKineticKernel N hε.1 hε1 (x - y)
  have hD : HasSum (fun z : Site => if torusProj N z = x - y then cutKernelTop ε R z else 0) (torusCutKernelTop N ε R (x - y)) := by
    by_cases h : R = ⊤
    · simp [cutKernelTop, torusCutKernelTop, h]
    · simp only [cutKernelTop, torusCutKernelTop, h, ite_false]
      exact Periodisation.hasSum_torusCutKernel N hε.1 hε1 (ENNReal.toReal_pos hR.ne' h) (x - y)
  have h := (hA.add hD).neg
  have he : torusCutInteraction N ε lam R x y + (if x = y then lam else 0) =
      -(torusKineticKernel N ε (x - y) + torusCutKernelTop N ε R (x - y)) := by
    simp only [torusCutInteraction, torusMatrix]
    ring
  rw [he]
  refine h.congr_fun fun z => ?_
  split_ifs <;> simp [cutInteraction, interactionKernel]

end Interaction

end Phi44Eps.Proofs
