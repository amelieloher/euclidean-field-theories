module

public import SigmaModel.Proofs.Spin.Smoothing.ScoreTransfer
public import SigmaModel.Proofs.Spin.Smoothing.FoldScores
public import SigmaModel.Proofs.Spin.Smoothing.PatchTaylor
public import SigmaModel.Proofs.Spin.Smoothing.DensityRatio
public import SigmaModel.Proofs.Spin.Smoothing.Averaging

/-!
# Score comparison for a signed average of folded patches

The local signed formula of L3275–L3285 approximates the true score by the
Taylor estimate on the active sites and by the weighted rough score error.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.SpinSmoothing

open Bg

private theorem folded_zonal_score {ι S J I : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype J] [Fintype I]
    {n : ℕ} (hn : 0 < n) (e : J → S ↪ ι) (H : Finset ι) (x : ι)
    (hH : ∀ a, x ∈ Set.range (e a) → ∀ y, e a y ∈ H)
    (ε c : I → ℝ) (F : (S → Amb n) → ℝ) (G : I → (S → Amb n) → ℝ)
    (hε : ∀ j, 0 < ε j ∧ ε j ≤ 1 / 2) (hF : ContDiff ℝ 1 F)
    (hG : ∀ j, ContDiff ℝ (⊤ : ENat) (G j))
    (havg : ∀ j (q : Config S n), G j (ambientConfig q) = zonalAverage (ε j) (F ∘ ambientConfig) q)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (q : Config ι n) :
    let f := rotDeriv x A (fun v => ∑ a, F (patchRestriction (e a) v)) ∘
      (ambientConfig : Config ι n → ι → Amb n)
    rotDeriv x A (fun v => ∑ a, ∑ j, c j • G j (patchRestriction (e a) v)) (ambientConfig q) =
      ∑ j, c j • activeAverage H (ε j) f q := by
  intro f
  let G' (j : I) (v : ι → Amb n) := ∑ a, G j (patchRestriction (e a) v)
  let F' (v : ι → Amb n) := ∑ a, F (patchRestriction (e a) v)
  have hG' (j : I) : ContDiff ℝ (⊤ : ENat) (G' j) :=
    ContDiff.sum fun a _ => (hG j).comp (patchRestriction (e a)).contDiff
  have hf' : ContDiff ℝ 1 F' :=
    ContDiff.sum fun a _ => hF.comp (patchRestriction (e a)).contDiff
  have hf : Continuous f := by
    change Continuous (rotDeriv x A F' ∘ ambientConfig)
    apply Continuous.comp _ (continuous_pi fun _ =>
      continuous_subtype_val.comp (continuous_apply _))
    exact (hf'.continuous_fderiv (by norm_num)).clm_apply (siteGenerator x A).continuous
  have hlocal : DependsOn f (H : Set ι) := by
    intro v w h
    exact rotDeriv_fold_congr e H x hH F hF A (ambientConfig v) (ambientConfig w)
      (fun y hy => congrArg Subtype.val (h y hy))
  have hsum : (fun v : ι → Amb n => ∑ a, ∑ j, c j • G j (patchRestriction (e a) v)) =
      fun v => ∑ j, c j • G' j v := by
    funext v
    rw [Finset.sum_comm]
    simp only [G', Finset.smul_sum]
  rw [hsum, show rotDeriv x A (fun v => ∑ j, c j • G' j v) (ambientConfig q) =
      ∑ j, c j • rotDeriv x A (G' j) (ambientConfig q) from
      rotWord_signedSum Finset.univ c G' hG' [(x, A)] _]
  apply Finset.sum_congr rfl
  intro j _
  rw [show rotDeriv x A (G' j) (ambientConfig q) = activeAverage H (ε j) f q from ?_]
  exact (rotDeriv_fold_zonal hn e (hε j).1 (hε j).2 F (G j) hF ((hG j).of_le (by simp))
    (havg j) x A hA q).trans (zonal_eq_active_of_local H (hε j).1 (hε j).2 hf hlocal q)

theorem patch_score_smoothing (n m : ℕ) (hn : 0 < n) :
    ∃ Ct Cw : ℝ, 0 < Ct ∧ 0 < Cw ∧
      ∀ {ι S J : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype J]
        (e : J → S ↪ ι) (H : Finset ι) (x : ι)
        (b B D R : ℝ) (t c : Fin (m + 1) → ℝ) (p : ℝ≥0)
        (U : (ι → Amb n) → ℝ) (F : (S → Amb n) → ℝ)
        (G : Fin (m + 1) → (S → Amb n) → ℝ)
        (A : Amb n →L[ℝ] Amb n) (d : Config ι n → ℝ),
        (∀ a, x ∈ Set.range (e a) → ∀ y, e a y ∈ H) →
        2 ≤ b → (H.card : ℝ) ≤ b → 0 ≤ B → 0 ≤ D → 0 ≤ R →
        (8 * B * (b ^ 4)⁻¹ * H.card ≤ Real.log 2) → 1 ≤ p →
        (∀ j, 0 < t j ∧ t j ≤ 1) →
        (∀ k ≤ m, (∑ j, c j * t j ^ k) = if k = 0 then 1 else 0) →
        ContDiff ℝ (⊤ : ENat) U → ContDiff ℝ 1 F → (∀ j, ContDiff ℝ (⊤ : ENat) (G j)) →
        (∀ j (q : Config S n), G j (ambientConfig q) =
          zonalAverage ((b ^ 4)⁻¹ * t j) (F ∘ ambientConfig) q) →
        SpinSkew A → ‖A‖ ≤ 1 → (∀ q, d q = Real.exp (-U (ambientConfig q))) →
        (∀ (q : Config ι n) y W, SpinSkew W → ‖W‖ ≤ 1 →
          |rotDeriv y W U (ambientConfig q)| ≤ B) →
        (∀ q : Config ι n, ∀ w : LocWord ι n, 1 ≤ w.length → w.length ≤ m + 2 →
          w.IsUnit → ‖rotWord w U (ambientConfig q)‖ ≤ D * b ^ (m + 2)) →
        let μ := (productUnif ι n).withDensity (fun q => ENNReal.ofReal (d q))
        let F' := fun v => ∑ a, F (patchRestriction (e a) v)
        let G' := fun v => ∑ a, ∑ j, c j • G j (patchRestriction (e a) v)
        IsProbabilityMeasure μ →
        eLpNorm (fun q => rotDeriv x A U (ambientConfig q) - rotDeriv x A F' (ambientConfig q))
          (p : ℝ≥0∞) μ ≤ ENNReal.ofReal R →
        eLpNorm (fun q => rotDeriv x A U (ambientConfig q) - rotDeriv x A G' (ambientConfig q))
          (p : ℝ≥0∞) μ ≤
            ENNReal.ofReal (Ct * (∑ j, |c j|) * D / b ^ (2 * m + 1) + Cw * (∑ j, |c j|) * R) := by
  obtain ⟨Ct, hCt, hTaylor⟩ := score_dilation_taylor n m hn
  obtain ⟨Cw, hCw, hweight⟩ := signed_score_bound n hn
  refine ⟨Ct, Cw, hCt, hCw, ?_⟩
  intro ι S J _ _ _ _ _ e H x b B D R t c p U F G A d hH hb hsize hB hD hR hsmall hp ht hc
    hU hF hG havg hA hAn hd hfirst hjet μ F' G' hμ hrough
  let u := rotDeriv x A U ∘ (ambientConfig : Config ι n → ι → Amb n)
  let f := rotDeriv x A F' ∘ (ambientConfig : Config ι n → ι → Amb n)
  let ε (j : Fin (m + 1)) := (b ^ 4)⁻¹ * t j
  have hε (j) : 0 < ε j ∧ ε j ≤ 1 / 4 := by
    refine ⟨by have := (ht j).1; dsimp [ε]; positivity, ?_⟩
    have hb4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 4
    have hpow : (4 : ℝ) ≤ b ^ 4 := by linarith
    calc
      _ ≤ (b ^ 4)⁻¹ := mul_le_of_le_one_right (by positivity) (ht j).2
      _ ≤ _ := by rw [one_div]; exact inv_anti₀ (by norm_num) hpow
  have hcomp : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
    continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y)
  have hFc : ContDiff ℝ 1 F' := ContDiff.sum fun a _ =>
    hF.comp (patchRestriction (e a)).contDiff
  have hU₁ := hU.of_le (show (1 : WithTop ENat) ≤ ↑(⊤ : ENat) by simp)
  have huc : Continuous u :=
    ((hU₁.continuous_fderiv one_ne_zero).clm_apply (siteGenerator x A).continuous).comp hcomp
  have hfc : Continuous f :=
    ((hFc.continuous_fderiv (by norm_num)).clm_apply (siteGenerator x A).continuous).comp hcomp
  have hdc : Continuous d := by
    rw [funext hd]
    exact Real.continuous_exp.comp (hU.continuous.comp hcomp).neg
  have hdr (j) (q v : Config ι n) (heq : ∀ y ∉ H, q y = v y)
      (hChord : ∀ y ∈ H, dist (q y) (v y) ≤ 2 * ε j) : d q ≤ 2 * d v := by
    have hh := action_patch_variation U (hU.differentiable (by simp)) hB hfirst
      (show 0 < 2 * ε j by have := (hε j).1; positivity)
      (show 2 * ε j ≤ 1 / 2 by linarith [(hε j).2])
      H q v heq hChord
    have hdelta : |U (ambientConfig v) - U (ambientConfig q)| ≤ Real.log 2 := by
      refine hh.trans ((?_: 4 * B * (2 * ε j) * H.card ≤ 8 * B * (b ^ 4)⁻¹ * H.card).trans hsmall)
      have he : ε j ≤ (b ^ 4)⁻¹ := mul_le_of_le_one_right (by positivity) (ht j).2
      nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ B * H.card by positivity)]
    rw [hd, hd, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp hdelta).2]
  have hTaylor' := hTaylor H b D t c U x A hb hsize hD ht hc hU hA hAn hjet
  have hJ := hweight H ε c p d u f (Ct * (∑ j, |c j|) * D / b ^ (2 * m + 1)) R
    (fun j => ⟨(hε j).1, by linarith [(hε j).2]⟩) hp (by positivity) hR hdc huc hfc
    (fun q => by rw [hd]; positivity) hdr hTaylor' hμ hrough
  have hfold (q : Config ι n) :
      rotDeriv x A G' (ambientConfig q) = ∑ j, c j • activeAverage H (ε j) f q :=
    folded_zonal_score hn e H x hH ε c F G (fun j => ⟨(hε j).1, by linarith [(hε j).2]⟩)
      hF hG havg A hA q
  simpa only [hfold, u, Function.comp_apply] using hJ

end SigmaModel.SpinSmoothing
