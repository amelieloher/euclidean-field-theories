module

public import SigmaModel.Statements.FormCalc.Score
public import SigmaModel.Defs.FormCalc.Labels
import Mathlib.Tactic.Ring

/-!
# Label identities for FormCalc.ScoreLower

Moving a label multiplier across a pairing and evaluating the one-form bond error
(L5430–L5434, L5764–L5766).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.ScoreLower

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

/-- A real label multiplier is symmetric in the Hilbert space pairing. -/
theorem inner_label_mul {Φ : (Fin p → ι) → ℝ} {V W V' W' : FormSp ℝ ν p}
    (hV : IsLabelMul Φ V V') (hW : IsLabelMul Φ W W') :
    ⟪V', W⟫_ℝ = ⟪V, W'⟫_ℝ := by
  change ⟪V'.val, W.val⟫_ℝ = ⟪V.val, W'.val⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hV, hW] with q hv hw
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hv I, hw I]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- Two applications of a multiplier give the squared multiplier. -/
theorem label_mul_comp {Φ : (Fin p → ι) → ℝ} {V V' V'' : FormSp ℝ ν p}
    (h₁ : IsLabelMul Φ V V') (h₂ : IsLabelMul Φ V' V'') :
    IsLabelMul (fun l => Φ l ^ 2) V V'' := by
  filter_upwards [h₁, h₂] with q hq₁ hq₂ I
  rw [hq₂ I, hq₁ I]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

theorem rot_label_mul (f a : ι → ℝ) (A : ι → Matrix (Fin n) (Fin n) ℝ)
    {V W : FormSp ℝ ν 1} (hV : IsClass V (rotArr a A))
    (hW : IsClass W (rotArr (fun x => f x * a x) A)) :
    IsLabelMul (fun l => f (l 0)) V W := by
  filter_upwards [hV, hW] with q hv hw I
  change W.val q = arr (rotArr (fun x => f x * a x) A q) at hw
  change V.val q = arr (rotArr a A q) at hv
  change W.val q I = f (I 0).1 * V.val q I
  rw [hv, hw]
  simp [arr, rotArr, oneArr, mul_assoc]

theorem cutoffError_one (β : ℝ) (c : ι → ι → ℝ) (f s : ι → ℝ)
    (hβ : 0 < β) (V : FormSp ℝ ν 1) :
    cutoffError β c (fun x => s x / √β) (fun l => f (l 0)) V =
      (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair V x y) / 2 := by
  unfold cutoffError
  simp only [Nat.zero_add, Nat.cast_one, cutoffDiff, Fin.cons_zero,
    RCLike.re_to_real, conj_trivial]
  rw [one_div, div_eq_mul_inv, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [← Finset.mul_sum, integral_const_mul]
  unfold sitePair
  simp only [conj_trivial]
  have hs : (√β) ^ 2 = β := Real.sq_sqrt hβ.le
  field_simp
  rw [hs]
  ring

end SigmaModel.FormCalc.ScoreLower
