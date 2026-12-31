module

public import KPZ.Defs.Flow
public import KPZ.Statements.Transform
import KPZ.Proofs.Sec05.Grid.Heat
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Uniform Gaussian lift mass and positive heat lower bound

Shift to a centered representative for a uniform bound on the Gaussian sum.
For the lower bound on the centered product cell, use the unshifted heat factor.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

/-- The centered representative lies in a fixed ball. -/
theorem norm_centered_le {l : ℝ≥0∞} (hl : 0 < l.toReal) (x : Plane) :
    ‖torusRep l x‖ ≤ l.toReal := by
  apply (sq_le_sq₀ (norm_nonneg _) hl.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hi (i : Fin 2) : |torusRep l x i| ≤ l.toReal / 2 := by
    have hm := toIcoMod_mem_Ico hl (-(l.toReal / 2)) (x i)
    simp only [torusRep, hl, ↓reduceDIte]
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2]
  calc
    _ ≤ ∑ _i : Fin 2, (l.toReal / 2) ^ 2 := Finset.sum_le_sum fun i _ => by
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hi i) 2)
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]; nlinarith [sq_nonneg l.toReal]

private theorem summable_radial {l : ℝ≥0∞} (hl : 0 < l.toReal) (x : Plane) :
    Summable (fun β : lattice l => Real.exp (-‖x - β‖ ^ 2 / 4)) := by
  have hs := (grid_summable_heat hl (by norm_num : (0 : ℝ) < 2) x).mul_left (4 * Real.pi)
  refine hs.congr fun β => ?_
  unfold heatKernel
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring_nf

/-- The total deterministic lift mass is uniformly bounded in the endpoints. -/
theorem exists_liftDecay_sum_bound {l : ℝ≥0∞} (hl : 0 < l.toReal) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ x : Plane, ∑' β : lattice l,
      ENNReal.ofReal (Real.exp (-‖x - β‖ ^ 2 / 4)) ≤ ENNReal.ofReal S := by
  let f (z : Plane) := Real.exp (-‖z‖ ^ 2 / 4)
  let d (β : lattice l) := Real.exp (l.toReal ^ 2 / 4) * Real.exp (-‖(β : Plane)‖ ^ 2 / 8)
  have hd : Summable d := by
    have hs := (grid_summable_heat hl (by norm_num : (0 : ℝ) < 4) 0).mul_left (8 * Real.pi)
    apply (hs.congr (g := fun β : lattice l => Real.exp (-‖(β : Plane)‖ ^ 2 / 8)) ?_).mul_left
    intro β
    simp only [heatKernel, zero_sub, norm_neg]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring_nf
  refine ⟨∑' β, d β, tsum_nonneg fun _ => by unfold d; positivity, ?_⟩
  intro x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_radial hl x)]
  change ENNReal.ofReal (periodize l f x) ≤ _
  rw [← WeightAux.periodize_add_lattice l f x (WeightAux.torusRep_sub_mem l x),
    add_sub_cancel]
  apply ENNReal.ofReal_le_ofReal
  unfold periodize
  refine (summable_radial hl (torusRep l x)).tsum_le_tsum (fun β => ?_) hd
  dsimp only [d, f]
  rw [← Real.exp_add, Real.exp_le_exp]
  have htr' : ‖(β : Plane)‖ ≤ ‖torusRep l x - (β : Plane)‖ + l.toReal := by
    calc
      _ = ‖(β : Plane) - torusRep l x + torusRep l x‖ := by rw [sub_add_cancel]
      _ ≤ ‖(β : Plane) - torusRep l x‖ + ‖torusRep l x‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev]; gcongr; exact norm_centered_le hl x
  have hsq := pow_le_pow_left₀ (norm_nonneg (β : Plane)) htr' 2
  nlinarith only [hsq, sq_nonneg (‖torusRep l x - (β : Plane)‖ - l.toReal)]

/-- A deterministic lower bound on the heat and normalization factors for bounded displacements. -/
theorem exists_heat_weight_lower (η : Mollifier) (d V R : ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ b > 0, ∀ {v s t : ℝ}, 0 ≤ v → v ≤ V → τ₀ ≤ t - s → t - s ≤ 1 →
      ∀ x : Plane, ‖x‖ ≤ R →
      b ≤ heatKernel (t - s) x *
        Real.exp (-(pairPotential η d v 0 * (volume (Icc s t)).toReal / 2)) := by
  let b₁ := (2 * Real.pi)⁻¹ * Real.exp (-R ^ 2 / (2 * τ₀))
  let b₂ := Real.exp (-(max V 0 * |rescale d η.autocorr 0| / 2))
  refine ⟨b₁ * b₂, by dsimp only [b₁, b₂]; positivity, ?_⟩
  intro v s t hv hV hτ hτ₁ x hx
  have ht := hτ₀.trans_le hτ
  have hb₁ : b₁ ≤ heatKernel (t - s) x := by
    unfold b₁ heatKernel
    apply mul_le_mul
    · refine inv_anti₀ (by positivity) ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ₁
        (show 0 ≤ 2 * Real.pi by positivity)
    · apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hx 2)
        (by positivity) (mul_le_mul_of_nonneg_left hτ (by norm_num))
    · positivity
    · positivity
  have hb₂ : b₂ ≤ Real.exp (-(pairPotential η d v 0 * (volume (Icc s t)).toReal / 2)) := by
    unfold b₂ pairPotential
    rw [Real.volume_Icc, ENNReal.toReal_ofReal ht.le]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ v * |rescale d η.autocorr 0| * (t - s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hv) ht.le
      _ ≤ v * |rescale d η.autocorr 0| := mul_le_of_le_one_right (by positivity) hτ₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (hV.trans (le_max_left _ _)) (abs_nonneg _)
  exact mul_le_mul hb₁ hb₂ (by unfold b₂; positivity) ((show 0 ≤ b₁ by unfold b₁; positivity).trans hb₁)

end KPZ.Foundations.KernelProof
