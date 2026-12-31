module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! A finite-difference proof of the interpolation needed in Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LinearExpansion

open Foundations.HeatDuhamel

private theorem derivative_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Differentiable ℝ f)
    (hDf : Differentiable ℝ (fderiv ℝ f)) {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 < δ) (h₁ : ∀ x, ‖f x‖ ≤ A)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (x : E) :
    ‖fderiv ℝ f x‖ ≤ 2 / δ * A + δ * B := by
  apply ContinuousLinearMap.opNorm_le_bound' _ (by positivity)
  intro z hz
  let u := (δ / ‖z‖) • z
  have hn : ‖u‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / ‖z‖)]
    exact div_mul_cancel₀ _ hz
  have hL : ∀ y, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * ‖y-x‖ :=
    fun y => Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ => hDf z) (fun z _ => h₂ z) convex_univ (mem_univ x) (mem_univ y)
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le' (s := Metric.closedBall x δ)
    (φ := fderiv ℝ f x) (fun z _ => hf z)
    (fun z hz => (hL z).trans (mul_le_mul_of_nonneg_left (by
      rwa [← dist_eq_norm]) hB)) (convex_closedBall x δ)
    (Metric.mem_closedBall_self hδ.le)
    (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn])
  rw [add_sub_cancel_left, hn] at he
  have hb : ‖fderiv ℝ f x u‖ ≤ 2*A + δ*δ*B := by
    have h := norm_sub_le (f (x+u) - f x) (f (x+u) - f x - fderiv ℝ f x u)
    rw [sub_sub_cancel] at h
    linarith only [h, norm_sub_le (f (x+u)) (f x), h₁ (x+u), h₁ x, he,
      mul_comm (B * δ) δ, mul_assoc δ B δ, mul_comm B δ, mul_assoc δ δ B]
  dsimp only [u] at hb
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / ‖z‖)] at hb
  apply (mul_le_mul_iff_right₀ (show 0 < δ / ‖z‖ by positivity)).mp
  convert hb using 1
  field_simp

private theorem sequence_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℕ → ℝ, (∀ i, 0 ≤ A i) →
      (∀ i < k, ∀ δ : ℝ, 0 < δ → A (i+1) ≤ 2/δ * A i + δ * A (i+2)) →
      ∀ i ≤ k+1, A i ≤ C * (A 0 + A (k+1)) := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun A hA _ i hi => ?_⟩
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · simpa only [one_mul] using le_add_of_nonneg_right (hA 1)
    · simpa only [one_mul] using le_add_of_nonneg_left (hA 0)
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C*(2+8*C), by nlinarith only [hC, mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hC)], ?_⟩
    intro A hA hrec i hi
    have hLow := h A hA (fun n hn => hrec n (hn.trans (Nat.lt_succ_self _)))
    have hC₀ : 0 < C := zero_lt_one.trans_le hC
    have hs := hrec k (Nat.lt_succ_self _) (4*C) (by positivity)
    have hcoef : 2/(4*C)*C = (1/2 : ℝ) := by field_simp; ring
    have hm := mul_le_mul_of_nonneg_left (hLow k (Nat.le_succ _))
      (show 0 ≤ 2/(4*C) by positivity)
    rw [← mul_assoc, hcoef] at hm
    have hmid : A (k+1) ≤ A 0 + 8*C*A (k+2) := by linarith only [hs, hm]
    by_cases hlt : i ≤ k+1
    · calc
        A i ≤ C * (A 0 + A (k+1)) := hLow i hlt
        _ ≤ C * (2+8*C) * (A 0 + A (k+2)) := by
          have h₀ := mul_nonneg (show 0 ≤ 8*C by positivity) (hA 0)
          have h₂ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hA (k+2))
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hC₀.le
          nlinarith only [hmid, h₀, h₂]
    · have hEq : i = k+2 := by omega
      rw [hEq]
      have hK : 1 ≤ C*(2+8*C) := by nlinarith only [hC, sq_nonneg (C-1)]
      exact (le_add_of_nonneg_left (hA 0)).trans
        (le_mul_of_one_le_left (add_nonneg (hA 0) (hA _)) hK)

theorem spatial_moment_interpolation (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {l : ℝ≥0∞}, 0 < l → l < ⊤ → ∀ {f : Plane → ℝ},
      IsPeriodic l f → ContDiff ℝ (⊤ : ℕ∞) f → ∀ {ε : ℝ}, 0 < ε →
      (spatialCnNorm j f).toReal ≤
        C * ((spatialCnNorm 0 f).toReal / ε ^ j +
          ε ^ (j+1) * (spatialCnNorm (2*j+1) f).toReal) := by
  obtain ⟨C, hC, hsequence⟩ := sequence_bound (2*j)
  refine ⟨C, hC, ?_⟩
  intro l hl hlt f hf hfs ε hε
  let S (i : ℕ) := (spatialCnNorm i f).toReal
  have hsm (i : ℕ) : ContDiff ℝ (i : ℕ∞) f := hfs.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfin (i : ℕ) : spatialCnNorm i f < ⊤ := spatialCnNorm_lt_top hl hlt (hsm i) hf
  have hS (i : ℕ) : 0 ≤ S i := ENNReal.toReal_nonneg
  have hSbound {i k : ℕ} (hi : i ≤ k) (x : Plane) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ S k := norm_iterated_le_toReal hi (hfin k) x
  have hSnorm (k : ℕ) {A : ℝ} (hA : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A) :
      S k ≤ A := by
    have hn : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
    rw [← ENNReal.toReal_ofReal hn]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    exact iSup_le fun i => iSup_le fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hA i (Nat.le_of_lt_succ i.isLt) x)
  have hrec (i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
      S (i+1) ≤ 2/δ*S i + δ*S (i+2) := by
    apply hSnorm
    intro k hk x
    by_cases hki : k ≤ i
    · by_cases hδ₁ : δ ≤ 1
      · have hD : 1 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
        exact (hSbound hki x).trans ((le_mul_of_one_le_left (hS _) hD).trans
          (le_add_of_nonneg_right (mul_nonneg hδ.le (hS _))))
      · have hD : 1 ≤ δ := (lt_of_not_ge hδ₁).le
        exact (hSbound (hki.trans (by omega : i ≤ i+2)) x).trans
          ((le_mul_of_one_le_left (hS _) hD).trans (le_add_of_nonneg_left (by positivity)))
    · have he : k = i+1 := by omega
      rw [he, ← norm_fderiv_iteratedFDeriv]
      let F := iteratedFDeriv ℝ i f
      have hF : ContDiff ℝ 2 F :=
        hfs.iteratedFDeriv_right (by simp : (2 : WithTop ℕ∞) + i ≤ ↑(⊤ : ℕ∞))
      apply derivative_bound (hF.differentiable (by decide))
        ((hF.fderiv_right (m := 1) (by decide)).differentiable (by decide)) (hS _) (hS _) hδ
        (hSbound (le_refl i))
      intro z
      have hEq : fderiv ℝ F =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Plane) ℝ ∘
            iteratedFDeriv ℝ (i+1) f := fderiv_iteratedFDeriv
      let e := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (i+1) => Plane) ℝ).toLinearIsometry
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (i+1) f) z :=
        (hfs.iteratedFDeriv_right (by simp :
          (1 : WithTop ℕ∞) + (i+1 : ℕ) ≤ ↑(⊤ : ℕ∞))).differentiable (by decide) z
      have hce : fderiv ℝ F = ⇑e.toContinuousLinearMap ∘
          iteratedFDeriv ℝ (i+1) f := hEq
      rw [hce, fderiv_comp _ e.toContinuousLinearMap.differentiable.differentiableAt hd,
        e.toContinuousLinearMap.fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ (hS (i+2))
      intro u
      rw [ContinuousLinearMap.comp_apply]
      change ‖e (fderiv ℝ (iteratedFDeriv ℝ (i+1) f) z u)‖ ≤ _
      rw [e.norm_map]
      refine (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_fderiv_iteratedFDeriv]
      exact hSbound (le_refl (i+2)) z
  let A (i : ℕ) := ε ^ i * S i
  have hA (i : ℕ) : 0 ≤ A i := mul_nonneg (pow_nonneg hε.le _) (hS i)
  have hstep (i : ℕ) (_ : i < 2*j) (δ : ℝ) (hδ : 0 < δ) :
      A (i+1) ≤ 2/δ*A i + δ*A (i+2) := by
    have h := mul_le_mul_of_nonneg_left (hrec i (δ := δ*ε) (by positivity))
      (pow_nonneg hε.le (i+1))
    change A (i+1) ≤ _ at h
    refine h.trans_eq ?_
    dsimp only [A]
    rw [pow_succ ε (i+1), pow_succ ε i]
    field_simp
  have hb := hsequence A hA hstep j (by omega)
  change ε^j * S j ≤ _ at hb
  apply (mul_le_mul_iff_right₀ (pow_pos hε j)).mp
  refine hb.trans_eq ?_
  dsimp only [A]
  rw [pow_zero, one_mul, show 2*j+1 = (j+1)+j by omega, pow_add]
  field_simp
  ring

end KPZ.LinearExpansion
