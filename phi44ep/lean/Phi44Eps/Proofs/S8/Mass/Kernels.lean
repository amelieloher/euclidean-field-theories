module

public import Phi44Eps.Statements.S8.Replica
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Mass.Square

/-!
# The bond kernel and its square

Paper `paper/phi44eps.tex`, lines 2376–2382 and 2427. The kernel `J_R` without its diagonal is nonnegative, even and summable, and its sum is at most `A(0)`. "By (e.ferro.kernels) the kernel `J_R J_R` is at most `C`
at zero and at most `-CA = C(J_R + D_R)` elsewhere" (`Square.lean`): one of two sites with the
sum `x` has at least half of the length of `x` (`exists_far`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.InsertionMass

variable {ε R : ℝ}

/-! ### The mass `d_R` -/

/-- `d_R` is between two positive constants at a fixed length `R₀ ≥ 1`. -/
theorem exists_cutMass_bounds {R₀ : ℝ} (hR₀ : 1 ≤ R₀) : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), c ≤ cutMass ε R₀ ∧ cutMass ε R₀ ≤ C := by
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  have h0 : 0 < R₀ := one_pos.trans_le hR₀
  refine ⟨R₀ ^ (-2 : ℝ) / M, div_pos (Real.rpow_pos_of_pos h0 _) hM, 1 / m, fun ε hε => ?_⟩
  obtain ⟨h1, h2⟩ := hΓ (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [hε.1, hε.2])
  have h3 : R₀ ^ (-2 : ℝ) ≤ R₀ ^ (-alphaExp ε) := Real.rpow_le_rpow_of_exponent_le hR₀ (by unfold alphaExp; linarith only [hε.2])
  have h4 : R₀ ^ (-alphaExp ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR₀ (by unfold alphaExp; linarith only [hε.1])
  exact ⟨div_le_div₀ (Real.rpow_nonneg h0.le _) h3 (hm.trans_le h1) h2, div_le_div₀ zero_le_one h4 hm h1⟩

theorem cutMass_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) : 0 ≤ cutMass ε R :=
  div_nonneg (Real.rpow_nonneg hR.le _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith only [hε.2])).le

theorem cutMass_anti (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R₀ : ℝ} (hR₀ : 0 < R₀) (h : R₀ ≤ R) : cutMass ε R ≤ cutMass ε R₀ :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR₀ h (by unfold alphaExp; linarith only [hε.1])) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith only [hε.2])).le

theorem cutKernel_zero_bounds (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) : 0 ≤ cutKernel ε R 0 ∧ cutKernel ε R 0 ≤ cutMass ε R := by
  obtain ⟨h1, h2⟩ := (kernelRowSums ε hε).2.2.1 R hR
  exact ⟨h1 0, le_hasSum h2 0 fun x _ => h1 x⟩

/-! ### The bond kernel -/

theorem bondKernel_zero (ε R : ℝ) : bondKernel ε R 0 = 0 := by simp [bondKernel]

theorem bondKernel_of_ne (ε R : ℝ) {x : Site} (hx : x ≠ 0) : bondKernel ε R x = -kineticKernel ε x - cutKernel ε R x := by
  simp only [bondKernel, hx, ite_false]
  ring

theorem hasSum_bondKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) : HasSum (bondKernel ε R) (kineticKernel ε 0 + cutKernel ε R 0 - cutMass ε R) := by
  obtain ⟨h1, -, h2, -⟩ := kernelRowSums ε hε
  have h := ((h1.add (h2 R hR).2).neg).add (hasSum_ite_eq (0 : Site) (kineticKernel ε 0 + cutKernel ε R 0))
  rw [show -(0 + cutMass ε R) + (kineticKernel ε 0 + cutKernel ε R 0) = kineticKernel ε 0 + cutKernel ε R 0 - cutMass ε R by ring] at h
  refine h.congr_fun fun x => ?_
  by_cases hx : x = 0
  · simp [hx, bondKernel]
  · simp [hx, bondKernel]

/-- `J_R` without its diagonal is an interaction kernel. -/
theorem isInteractionKernel_bondKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) : IsInteractionKernel (bondKernel ε R) := by
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε 0 hR
  refine ⟨fun x => ?_, fun x hx => ?_, (hasSum_bondKernel hε hR).summable⟩
  · by_cases hx : x = 0
    · rw [hx, neg_zero]
    · rw [bondKernel_eq_interactionKernel ε 0 R hx, bondKernel_eq_interactionKernel ε 0 R (neg_ne_zero.2 hx), hJ.1]
  · rw [bondKernel_eq_interactionKernel ε 0 R hx]
    exact hJ.2.1 x hx

theorem bondKernel_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (x : Site) : 0 ≤ bondKernel ε R x := by
  by_cases hx : x = 0
  · rw [hx, bondKernel_zero]
  · exact (isInteractionKernel_bondKernel hε hR).2.1 x hx

/-- The sum of `J_R` and its values are at most an absolute constant. -/
theorem exists_bondKernel_sum_le : ∃ M : ℝ, 0 < M ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R : ℝ, 0 < R → ∑' x, bondKernel ε R x ≤ M := by
  obtain ⟨c, hc, C, h⟩ := kineticKernelBounds
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨le_rfl, by norm_num⟩
  refine ⟨C, hc.trans_le ((h 0 h0).2.1.trans (h 0 h0).2.2.1), fun ε hε R hR => ?_⟩
  rw [(hasSum_bondKernel hε hR).tsum_eq]
  linarith only [(cutKernel_zero_bounds hε hR).2, (h ε hε).2.2.1]

/-! ### The square -/

private theorem siteNorm_pos {x : Site} (hx : x ≠ 0) : 0 < siteNorm x := by
  refine norm_pos_iff.2 fun h => hx (funext fun k => ?_)
  have h1 : (siteToSpace x) k = 0 := by rw [h]; rfl
  exact Int.cast_eq_zero.1 (h1 : ((x k : ℤ) : ℝ) = 0)

/-- If `|x| ≤ 2|m|`, then `J_R(m) ≤ -C A(x)`. -/
private theorem exists_far : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R : ℝ, 0 < R → ∀ x m : Site, x ≠ 0 → siteNorm x ≤ 2 * siteNorm m →
    bondKernel ε R m ≤ C * (bondKernel ε R x + cutKernel ε R x) := by
  obtain ⟨c, hc, C, h⟩ := kineticKernelBounds
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨le_rfl, by norm_num⟩
  have hC : 0 < C := hc.trans_le ((h 0 h0).2.1.trans (h 0 h0).2.2.1)
  refine ⟨C * 2 ^ (5 : ℝ) / c, by positivity, fun ε hε R hR x m hx hm => ?_⟩
  have hx0 := siteNorm_pos hx
  have hm0 : 0 < siteNorm m := by linarith only [hx0, hm]
  have hmne : m ≠ 0 := fun h => by simp [h, siteNorm_eq] at hm0
  have hp : -3 - alphaExp ε ≤ 0 := by unfold alphaExp; linarith only [hε.1]
  have h1 : siteNorm m ^ (-3 - alphaExp ε) ≤ 2 ^ (5 : ℝ) * siteNorm x ^ (-3 - alphaExp ε) := by
    calc siteNorm m ^ (-3 - alphaExp ε) ≤ (siteNorm x / 2) ^ (-3 - alphaExp ε) := Real.rpow_le_rpow_of_nonpos (half_pos hx0) (by linarith only [hm]) hp
      _ = 2 ^ (3 + alphaExp ε) * siteNorm x ^ (-3 - alphaExp ε) := by
          rw [Real.div_rpow hx0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
          congr 2
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by unfold alphaExp; linarith only [hε.2])) (Real.rpow_nonneg hx0.le _)
  have h2 := ((h ε hε).1 m hmne).2.1
  have h3 := ((h ε hε).1 x hx).1
  have h4 := ((kernelRowSums ε hε).2.2.1 R hR).1 m
  rw [bondKernel_of_ne ε R hmne, bondKernel_of_ne ε R hx, sub_add_cancel]
  calc -kineticKernel ε m - cutKernel ε R m ≤ C * siteNorm m ^ (-3 - alphaExp ε) := by linarith only [h2, h4]
    _ ≤ C * (2 ^ (5 : ℝ) * siteNorm x ^ (-3 - alphaExp ε)) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = C * 2 ^ (5 : ℝ) / c * (c * siteNorm x ^ (-3 - alphaExp ε)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- For `T ≥ 0` bounded, `∑_i J_R(i) ∑_m J_R(-m) T(i-m) ≤ C (T(0) + ∑ J_R T + ∑ D_R T)` (line 2427). -/
theorem exists_bondKernel_double_le : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R : ℝ, 0 < R → ∀ (T : Site → ℝ) (B : ℝ), (∀ x, 0 ≤ T x) → (∀ x, T x ≤ B) →
    Summable (fun i => bondKernel ε R i * ∑' m, bondKernel ε R (0 - m) * T (i - m)) ∧
    ∑' i, bondKernel ε R i * ∑' m, bondKernel ε R (0 - m) * T (i - m) ≤
      C * (T 0 + ∑' i, bondKernel ε R i * T i + ∑' i, cutKernel ε R i * T i) := by
  obtain ⟨M, hM, hsum⟩ := exists_bondKernel_sum_le
  obtain ⟨C, hC, hfar⟩ := exists_far
  refine ⟨2 * C * M + M * M, by positivity, fun ε hε R hR T B hT hB => ?_⟩
  obtain ⟨hD0, hD⟩ := (kernelRowSums ε hε).2.2.1 R hR
  exact double_le (bondKernel_nonneg hε hR) (hasSum_bondKernel hε hR).summable (hsum ε hε R hR) hD0 hD.summable hC.le hM.le (hfar ε hε R hR) hT hB

end Phi44Eps.Proofs.InsertionMass
