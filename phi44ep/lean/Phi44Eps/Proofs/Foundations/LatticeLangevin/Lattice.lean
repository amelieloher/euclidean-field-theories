module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
public import Phi44Eps.Proofs.Foundations.LatticeLangevin.Kernel
public import Phi44Eps.Proofs.Foundations.LatticeLangevin.Picard
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight

/-!
# The interaction of `ℤ³` as a weighted kernel

`siteMatrix ε m` is the interaction `A` with the mass `m` in place of the diagonal. By (e.vol.weight) (`paper/phi44eps.tex`, line 5668) it is bounded on the fields that are
summable with the weight `ϱ`. The entry `A(x,x) ≥ 0` stays in the equation of the site `x`, as a damping. A solution at every site in this form is a solution in the
sense of `IsLangevinPath`.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs.LatticeLangevin

/-- The interaction with the mass in place of the diagonal. -/
@[expose] noncomputable def siteMatrix (ε m : ℝ) (x y : Site) : ℝ := if y = x then m else latticeInteraction ε x y

theorem latticeInteraction_diag_nonneg (ε : ℝ) (x : Site) : 0 ≤ latticeInteraction ε x x := by
  rw [latticeInteraction, sub_self, kineticKernel_eq]
  refine mul_nonneg (by positivity) (integral_nonneg fun p => ?_)
  have h : momentumDot p 0 = 0 := by simp [momentumDot]
  have h1 : 0 ≤ lapSymbol p := mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => sub_nonneg.2 (Real.cos_le_one _))
  simp only [h, Real.cos_zero, mul_one, Pi.zero_apply]
  exact Real.rpow_nonneg h1 _

theorem exists_isWeightedKernel {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (m : ℝ) : ∃ K, IsWeightedKernel (dynamicsWeight ε) (siteMatrix ε m) K := by
  obtain ⟨c, C, hc, h⟩ := interactionWeight
  obtain ⟨-, -, hlow, hconv⟩ := h ε hε
  have hneg : ∀ x y : Site, x ≠ y → latticeInteraction ε x y ≤ 0 := fun x y hxy => by
    have h1 := (hlow (y - x) (sub_ne_zero.2 hxy.symm)).1
    have h2 : latticeInteraction ε 0 (x - y - (x - y) + (y - x)) = latticeInteraction ε x y := by simp [latticeInteraction]
    rw [sub_self, zero_add] at h2
    rw [h2] at h1
    have := mul_pos hc (DynWeight.dynamicsWeight_pos ε (y - x))
    linarith only [h1, this]
  have heq : ∀ y x : Site, dynamicsWeight ε x * |siteMatrix ε m x y| =
      (if x = y then 0 else dynamicsWeight ε x * -latticeInteraction ε x y) + if x = y then dynamicsWeight ε y * |m| else 0 := fun y x => by
    by_cases hxy : x = y
    · subst hxy; simp [siteMatrix]
    · simp only [siteMatrix, ite_eq_right hxy, ite_eq_right (Ne.symm hxy), add_zero, abs_of_nonpos (hneg x y hxy)]
  have hdiag : ∀ y : Site, HasSum (fun x => if x = y then dynamicsWeight ε y * |m| else 0) (dynamicsWeight ε y * |m|) := fun y => hasSum_ite_eq y _
  refine ⟨|C| + |m|, DynWeight.dynamicsWeight_pos ε, by positivity, fun y => ?_, fun y => ?_⟩
  · simp only [heq y]
    exact (hconv y).1.add (hdiag y).summable
  · simp only [heq y]
    rw [(hconv y).1.tsum_add (hdiag y).summable, (hdiag y).tsum_eq, add_mul, mul_comm |m|]
    exact add_le_add_left ((hconv y).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (DynWeight.dynamicsWeight_pos ε y).le)) _

/-- The lower bound of the interaction with the origin. -/
theorem exists_weight_le_interaction {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : ∃ C, 0 ≤ C ∧ ∀ y : Site, y ≠ 0 → dynamicsWeight ε y ≤ C * |latticeInteraction ε 0 y| := by
  obtain ⟨c, C, hc, h⟩ := interactionWeight
  refine ⟨c⁻¹, (inv_pos.2 hc).le, fun y hy => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact ((h ε hε).2.2.1 y hy).1.trans (neg_le_abs _)

/-- A solution at every site is a solution of the equation on `ℤ³`. -/
theorem isLangevinPath_of_isSolution {ε m g K : ℝ} (hM : IsWeightedKernel (dynamicsWeight ε) (siteMatrix ε m) K) {w : Site → ℝ≥0 → ℝ} {u : ℝ≥0 → Field}
    (hu : IsSolution (dynamicsWeight ε) (siteMatrix ε m) (fun x => latticeInteraction ε x x) g w u) : IsLangevinPath (latticeInteraction ε) m g w u := by
  have hA : ∀ (x : Site) {B : Site → ℝ}, IsMajorant (dynamicsWeight ε) B → Summable fun y => |latticeInteraction ε x y| * B y := fun x B hB => by
    refine ((summable_absOp hM hB x).add (hasSum_ite_eq x (|latticeInteraction ε x x| * B x)).summable).of_nonneg_of_le
      (fun y => mul_nonneg (abs_nonneg _) (hB.nonneg y)) fun y => ?_
    by_cases hy : y = x
    · subst hy
      simp only [ite_true]
      exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (hB.nonneg y))
    · simp [siteMatrix, hy]
  have hle : ∀ {x y : Site} {b r : ℝ}, |r| ≤ b → ‖latticeInteraction ε x y * r‖ ≤ |latticeInteraction ε x y| * b := fun h => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  refine ⟨hu.classPath.continuous, fun x T => ?_, fun t x => ?_⟩
  · obtain ⟨B, hB, hBle⟩ := hu.classPath.bound T
    have h1 : ∀ s ∈ Icc (0 : ℝ) T, ∑' y, ‖latticeInteraction ε x y * u s.toNNReal y‖ₑ ≤ ENNReal.ofReal (∑' y, |latticeInteraction ε x y| * B y) := by
      intro s hs
      rw [ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (abs_nonneg _) (hB.nonneg y)) (hA x hB)]
      refine ENNReal.tsum_le_tsum fun y => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hle (hBle _ (Real.toNNReal_le_iff_le_coe.2 hs.2) y))
    refine (setLIntegral_mono measurable_const h1).trans_lt ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [(hu.oneSite x).integral_eq t]
    congr 2
    refine intervalIntegral.integral_congr fun s _ => ?_
    obtain ⟨B, hB, hBle⟩ := hu.classPath.bound s.toNNReal
    have hs : Summable fun y => latticeInteraction ε x y * u s.toNNReal y := .of_norm_bounded (hA x hB) fun y => hle (hBle _ le_rfl y)
    have hs' := summable_env hM hB (hBle _ le_rfl) x
    have e1 := hs.tsum_eq_add_tsum_ite x
    have e2 := hs'.tsum_eq_add_tsum_ite x
    have e3 : ∀ y, (if y = x then 0 else siteMatrix ε m x y * u s.toNNReal y) = if y = x then 0 else latticeInteraction ε x y * u s.toNNReal y := fun y => by
      by_cases hy : y = x <;> simp [siteMatrix, hy]
    simp only [e3] at e2
    have e4 : siteMatrix ε m x x = m := ite_eq_left rfl
    rw [e4] at e2
    simp only [env, langevinDrift]
    rw [e1, e2]
    ring

/-- The classes of the statement are those of the construction. -/
theorem isData_of_weighted {ε : ℝ} {u₀ : Field} {w : Site → ℝ≥0 → ℝ} (hu₀ : IsWeightedField ε u₀) (hw : IsWeightedDriver ε w) : IsData (dynamicsWeight ε) u₀ w := by
  refine ⟨⟨fun _ => abs_nonneg _, hu₀⟩, hw.zero, hw.continuous, fun T => ⟨_, ⟨fun x => Real.iSup_nonneg fun _ => abs_nonneg _, hw.summable T⟩, fun t ht x => ?_⟩⟩
  have hb : BddAbove (range fun t : Icc (0 : ℝ≥0) T => |w x t|) := isCompact_range ((hw.continuous x).comp continuous_subtype_val).abs |>.bddAbove
  exact le_ciSup hb ⟨t, zero_le, ht⟩

end Phi44Eps.Proofs.LatticeLangevin
