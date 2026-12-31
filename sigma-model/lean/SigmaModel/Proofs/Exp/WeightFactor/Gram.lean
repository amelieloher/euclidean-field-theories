module

public import SigmaModel.Defs.Obs.Edges
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Perturbation of a Gram kernel in the local weights (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

/-- Column summability and a uniform entrywise modulus control Gram entries. -/
theorem gram_entry_difference {I J : Type*} {A D : I → J → ℝ} {B t : ℝ}
    (hA : ∀ j, Summable (fun i => |A i j|) ∧ (∑' i, |A i j|) ≤ B)
    (hD : ∀ j, Summable (fun i => |D i j|) ∧ (∑' i, |D i j|) ≤ B)
    (ht : 0 ≤ t) (hAD : ∀ i j, |A i j - D i j| ≤ t) (x y : J) :
    |kerMul (kerT A) A x y - kerMul (kerT D) D x y| ≤ 2 * B * t := by
  let F (i : I) := A i x * A i y
  let G (i : I) := D i x * D i y
  let W (i : I) := t * (|A i y| + |D i x|)
  have hentry (K : I → J → ℝ)
      (hK : ∀ j, Summable (fun i => |K i j|) ∧ (∑' i, |K i j|) ≤ B)
      (i : I) (j : J) : |K i j| ≤ B :=
    ((hK j).1.le_tsum i (fun _ _ => abs_nonneg _)).trans (hK j).2
  have hF : Summable (fun i => |F i|) := by
    refine ((hA y).1.mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
    rw [show F i = A i x * A i y from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_right (hentry A hA i x) (abs_nonneg _)
  have hG : Summable (fun i => |G i|) := by
    refine ((hD x).1.mul_right B).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
    rw [show G i = D i x * D i y from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (hentry D hD i y) (abs_nonneg _)
  have hW : Summable W := ((hA y).1.add (hD x).1).mul_left t
  have hle (i : I) : |F i - G i| ≤ W i := by
    have he : F i - G i = (A i x - D i x) * A i y + D i x * (A i y - D i y) := by
      dsimp [F, G]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, W, mul_add]
    rw [mul_comm t |D i x|]
    exact add_le_add (mul_le_mul_of_nonneg_right (hAD i x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hAD i y) (abs_nonneg _))
  have hd := hW.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have hf : Summable F := hF.of_norm_bounded fun i => (Real.norm_eq_abs _).le
  have hg : Summable G := hG.of_norm_bounded fun i => (Real.norm_eq_abs _).le
  change |(∑' i, F i) - ∑' i, G i| ≤ _
  rw [← hf.tsum_sub hg]
  calc
    _ ≤ ∑' i, |F i - G i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (by simpa only [Real.norm_eq_abs] using hd : Summable fun i => ‖F i - G i‖)
    _ ≤ ∑' i, W i := hd.tsum_le_tsum hle hW
    _ = t * ((∑' i, |A i y|) + ∑' i, |D i x|) := by
      rw [show W = _ from rfl, tsum_mul_left, (hA y).1.tsum_add (hD x).1]
    _ ≤ t * (B + B) := mul_le_mul_of_nonneg_left (add_le_add (hA y).2 (hD x).2) ht
    _ = _ := by ring

/-- The common observation Gram term cancels in a step precision comparison. -/
theorem step_gram_difference {G G' : Type} [AddCommGroup G]
    (X Y : StepOps G G') (s : Fin 2 → G) (c₀ : ℝ) {B t : ℝ}
    (havg : X.avg = Y.avg)
    (hX : ∀ j, Summable (fun i => |rowKer s c₀ X.root i j|) ∧
      (∑' i, |rowKer s c₀ X.root i j|) ≤ B)
    (hY : ∀ j, Summable (fun i => |rowKer s c₀ Y.root i j|) ∧
      (∑' i, |rowKer s c₀ Y.root i j|) ≤ B)
    (ht : 0 ≤ t) (hAD : ∀ i j, |rowKer s c₀ X.root i j - rowKer s c₀ Y.root i j| ≤ t)
    (x y : G) :
    |X.gram s c₀ x y - Y.gram s c₀ x y| ≤ 2 * B * t := by
  unfold StepOps.gram
  rw [havg, add_sub_add_right_eq_sub]
  exact gram_entry_difference hX hY ht hAD x y

/-- The local gradient takes at most four root-entry perturbations in a fine row. -/
theorem rowKer_entry_difference {G : Type} [AddCommGroup G] (T : Periods G)
    (A D : EdgeOf G → EdgeOf G → ℝ) (c₀ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ e, Summable fun f => |A e f|) (hD : ∀ e, Summable fun f => |D e f|)
    (hAD : ∀ e f, |A e f - D e f| ≤ t) (i : RowOf G) (x : G) :
    |rowKer T.step c₀ A i x - rowKer T.step c₀ D i x| ≤ 4 * t := by
  classical
  unfold rowKer
  split
  · simp only [sub_self, abs_zero]
    positivity
  · let e := i.2
    let g := fun f => gradKer T.step f x
    have hb (f : EdgeOf G) : |g f| ≤ 1 := by
      unfold g gradKer
      split_ifs <;> norm_num
    have hsum (K : EdgeOf G → EdgeOf G → ℝ) (hK : Summable fun f => |K e f|) :
        Summable fun f => |K e f * g f| := by
      refine hK.of_nonneg_of_le (fun _ => abs_nonneg _) fun f => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb f)
    have hF : Summable (fun f => A e f * g f) :=
      (hsum A (hA e)).of_norm_bounded fun _ => (Real.norm_eq_abs _).le
    have hG : Summable (fun f => D e f * g f) :=
      (hsum D (hD e)).of_norm_bounded fun _ => (Real.norm_eq_abs _).le
    have hgrad : Summable (fun f => |g f|) ∧ (∑' f, |g f|) ≤ 4 := by
      simpa only [zero_mul, Real.exp_zero, one_mul, mul_one, Real.norm_eq_abs, g] using
        (ObsEnergy.grad_bound T (a := 0) le_rfl).2 x
    have hle (f : EdgeOf G) : |A e f * g f - D e f * g f| ≤ t * |g f| := by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hAD e f) (abs_nonneg _)
    have hs := (hgrad.1.mul_left t).of_nonneg_of_le (fun _ => abs_nonneg _) hle
    change |(∑' f, A e f * g f) - ∑' f, D e f * g f| ≤ _
    rw [← hF.tsum_sub hG]
    calc
      _ ≤ ∑' f, |A e f * g f - D e f * g f| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (by simpa only [Real.norm_eq_abs] using hs :
            Summable fun f => ‖A e f * g f - D e f * g f‖)
      _ ≤ ∑' f, t * |g f| := hs.tsum_le_tsum hle (hgrad.1.mul_left t)
      _ ≤ 4 * t := by
        rw [tsum_mul_left, mul_comm 4 t]
        exact mul_le_mul_of_nonneg_left hgrad.2 ht

end SigmaModel.WeightFactor
