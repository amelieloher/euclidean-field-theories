module

public import SigmaModel.Proofs.FormCalc.ScoreUpper.Labels
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# Hilbert-space trial estimate for ScoreUpper (L5436–L5451)
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.ScoreUpperAux

open Bg ScreenEnergy

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private theorem cut_sq_inner (f : ι → ℝ) (D : FormSp ℝ ν 1) :
    ⟪cut (fun x => f x ^ 2) D, D⟫_ℝ = ‖cut f D‖ ^ 2 := by
  exact labelMul_sq_inner (fun l => f (l 0)) (cutoffOne_perm f) D D |>.trans
    (real_inner_self_eq_norm_sq _)

private theorem avg_norm_bound (f : ι → ℝ) (T : FormSp ℝ ν 2) :
    ‖avgCut f T‖ ^ 2 ≤ ⟪avgCut (fun x => f x ^ 2) T, T⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_array, inner_array]
  apply integral_mono_ae
  · exact integrable_finsetSum _ fun I _ =>
      (coordMemLp (avgCut f T) I).integrable_mul (coordMemLp (avgCut f T) I)
  · exact integrable_finsetSum _ fun I _ =>
      (coordMemLp (avgCut (fun x => f x ^ 2) T) I).integrable_mul (coordMemLp T I)
  filter_upwards [avgCut_ae f T, avgCut_ae (fun x => f x ^ 2) T] with q h h'
  refine Finset.sum_le_sum fun I _ => ?_
  rw [show (avgCut f T).val q I = _ from h I, show (avgCut (fun x => f x ^ 2) T).val q I =
    _ from h' I]
  simp only [avg, labels, RCLike.ofReal_real_eq_id, id_eq]
  nlinarith [sq_nonneg ((f (I 0).1 - f (I 1).1) * T.val q I)]

private theorem half_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    mul_pow, norm_add_sq_real]
  nlinarith [norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

private theorem trial_pairings (w f : ι → ℝ) (U V V₂ Y : FormSp ℝ ν 1) (T H H₁ H₂ : FormSp ℝ ν 2)
    (hY : WithLp.toLp 2 (Y, T) ∈ extGraph ℝ ν w 1)
    (hU : WithLp.toLp 2 (U, H) ∈ extGraph ℝ ν w 1)
    (hV : WithLp.toLp 2 (V, H₁) ∈ extGraph ℝ ν w 1)
    (hV₂ : WithLp.toLp 2 (V₂, H₂) ∈ extGraph ℝ ν w 1)
    (hVlab : IsLabelMul (fun l => f (l 0)) U V)
    (hV₂lab : IsLabelMul (fun l => f (l 0)) V V₂)
    (hH₂ : IsLabelMul (avg f) H₁ H₂)
    (hH₂' : IsLabelMul (avg (fun x => f x ^ 2)) H H₂)
    (hD : GraphAdjoint (extGraph ℝ ν w 1) T (U - Y))
    (Z Z' : FormSp ℝ ν 1)
    (hC : GraphAdjoint (extGraph ℝ ν w 1) (avgCut f T) Z)
    (hC' : GraphAdjoint (extGraph ℝ ν w 1) (avgCut (fun x => f x ^ 2) T) Z') :
    ⟪V, Z⟫_ℝ = ⟪V₂, U - Y⟫_ℝ ∧
      ⟪V₂, U - Y⟫_ℝ = ⟪U - Y, Z'⟫_ℝ + ⟪avgCut (fun x => f x ^ 2) T, T⟫_ℝ ∧
      ‖V‖ ^ 2 = ⟪V₂, Y⟫_ℝ + ⟪V₂, U - Y⟫_ℝ := by
  let D := U - Y
  let C := avgCut f T
  let C' := avgCut (fun x => f x ^ 2) T
  change GraphAdjoint (extGraph ℝ ν w 1) C Z at hC
  change GraphAdjoint (extGraph ℝ ν w 1) C' Z' at hC'
  change GraphAdjoint (extGraph ℝ ν w 1) T D at hD
  have hCV : ⟪Z, V⟫_ℝ = ⟪C, H₁⟫_ℝ := hC (WithLp.toLp 2 (V, H₁)) hV
  have hDV₂ : ⟪D, V₂⟫_ℝ = ⟪T, H₂⟫_ℝ := hD (WithLp.toLp 2 (V₂, H₂)) hV₂
  have hC'U : ⟪Z', U⟫_ℝ = ⟪C', H⟫_ℝ := hC' (WithLp.toLp 2 (U, H)) hU
  have hC'Y : ⟪Z', Y⟫_ℝ = ⟪C', T⟫_ℝ := hC' (WithLp.toLp 2 (Y, T)) hY
  have hL : ⟪V, Z⟫_ℝ = ⟪V₂, D⟫_ℝ := by
    calc
      _ = ⟪H₁, C⟫_ℝ := by
        rw [real_inner_comm Z V, hCV, real_inner_comm H₁ C]
      _ = ⟪H₂, T⟫_ℝ := (inner_label hH₂ (avgCut_ae f T)).symm
      _ = _ := by rw [real_inner_comm T H₂, ← hDV₂, real_inner_comm V₂ D]
  have hL' : ⟪V₂, D⟫_ℝ = ⟪D, Z'⟫_ℝ + ⟪C', T⟫_ℝ := by
    calc
      _ = ⟪H₂, T⟫_ℝ := by rw [real_inner_comm D V₂, hDV₂, real_inner_comm H₂ T]
      _ = ⟪H, C'⟫_ℝ := inner_label hH₂' (avgCut_ae (fun x => f x ^ 2) T)
      _ = ⟪U, Z'⟫_ℝ := by rw [real_inner_comm C' H, ← hC'U, real_inner_comm U Z']
      _ = _ := by
        have he : U = D + Y := by simp [D]
        rw [he, inner_add_left]
        congr 1
        rw [real_inner_comm Z' Y, hC'Y]
  have hN : ‖V‖ ^ 2 = ⟪V₂, Y⟫_ℝ + ⟪V₂, D⟫_ℝ := by
    calc
      _ = ⟪V, V⟫_ℝ := (real_inner_self_eq_norm_sq V).symm
      _ = ⟪V₂, U⟫_ℝ := (inner_label hV₂lab hVlab).symm
      _ = _ := by rw [← inner_add_right]; simp [D]
  exact ⟨hL, hL', hN⟩

theorem trial_bound (w f : ι → ℝ) (U V V₂ Y : FormSp ℝ ν 1) (T H H₁ H₂ : FormSp ℝ ν 2)
    (hY : WithLp.toLp 2 (Y, T) ∈ extGraph ℝ ν w 1)
    (hU : WithLp.toLp 2 (U, H) ∈ extGraph ℝ ν w 1)
    (hV : WithLp.toLp 2 (V, H₁) ∈ extGraph ℝ ν w 1)
    (hV₂ : WithLp.toLp 2 (V₂, H₂) ∈ extGraph ℝ ν w 1)
    (hVlab : IsLabelMul (fun l => f (l 0)) U V)
    (hV₂lab : IsLabelMul (fun l => f (l 0)) V V₂)
    (hH₂ : IsLabelMul (avg f) H₁ H₂)
    (hH₂' : IsLabelMul (avg (fun x => f x ^ 2)) H H₂)
    (hD : GraphAdjoint (extGraph ℝ ν w 1) T (U - Y))
    (D₁ D₂ : FormSp ℝ ν 1)
    (hC : GraphAdjoint (extGraph ℝ ν w 1) (avgCut f T)
      ((1 / 2 : ℝ) • (D₁ + cut f (U - Y))))
    (hC' : GraphAdjoint (extGraph ℝ ν w 1) (avgCut (fun x => f x ^ 2) T)
      ((1 / 2 : ℝ) • (D₂ + cut (fun x => f x ^ 2) (U - Y)))) :
    ‖minPair (extGraph ℝ ν w 1) V‖ ^ 2 ≤
      ⟪V₂, Y⟫_ℝ + (‖D₁‖ ^ 2 - ⟪D₂, U - Y⟫_ℝ) / 2 := by
  let D := U - Y
  let C := avgCut f T
  let C' := avgCut (fun x => f x ^ 2) T
  let Z := (1 / 2 : ℝ) • (D₁ + cut f D)
  let Z' := (1 / 2 : ℝ) • (D₂ + cut (fun x => f x ^ 2) D)
  obtain ⟨hL, hL', hN⟩ :=
    trial_pairings w f U V V₂ Y T H H₁ H₂ hY hU hV hV₂ hVlab hV₂lab hH₂ hH₂' hD
      Z Z' hC hC'
  change ⟪V, Z⟫_ℝ = ⟪V₂, D⟫_ℝ at hL
  change ⟪V₂, D⟫_ℝ = ⟪D, Z'⟫_ℝ + ⟪C', T⟫_ℝ at hL'
  change ‖V‖ ^ 2 = ⟪V₂, Y⟫_ℝ + ⟪V₂, D⟫_ℝ at hN
  have hZ := half_norm D₁ (cut f D)
  have hZ' : ⟪D, Z'⟫_ℝ = (⟪D₂, D⟫_ℝ + ‖cut f D‖ ^ 2) / 2 := by
    dsimp only [Z']
    rw [real_inner_smul_right D _ (1 / 2 : ℝ), inner_add_right, real_inner_comm D₂ D,
      real_inner_comm (cut (fun x => f x ^ 2) D) D, cut_sq_inner]
    ring
  have hCnorm := avg_norm_bound f T
  let G := extGraph ℝ ν w 1
  let m := minPair G V
  have hm := MinPairResidual.proof ℝ _ _ G V
  have hcost := (ResidualSquares.proof ℝ _ _ G 1 V m.fst m.snd (by norm_num) hm.1).2 C Z hC
  rw [← hm.2.2.1] at hcost
  have htrial : ‖m‖ ^ 2 ≤ ‖V - Z‖ ^ 2 + ‖C‖ ^ 2 := by
    simp only [one_mul] at hcost
    linarith only [hcost, sq_nonneg ‖V - Z - m.fst‖, sq_nonneg ‖C - m.snd‖]
  rw [norm_sub_sq_real, hL, hN] at htrial
  change ‖Z‖ ^ 2 ≤ _ at hZ
  change ‖C‖ ^ 2 ≤ ⟪C', T⟫_ℝ at hCnorm
  linarith only [htrial, hL', hZ, hZ', hCnorm]


end SigmaModel.FormCalc.ScoreUpperAux
