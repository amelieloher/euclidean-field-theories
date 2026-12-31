module

public import SigmaModel.Proofs.Spin.Divergence.FoldedScore
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# Uniform score budget for the local action

L3366–L3367. A smooth local score is polynomially bounded in the strength
and log scale, which is sufficient on the distant strip of the window.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg SpinSmoothing

theorem local_patch_score_budget (n : ℕ) (Fc : FormClass) (A D₀ : ℝ)
    (hA : 0 < A) (hD₀ : 0 < D₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ)
        (σpoly : ℕ → ℕ → ℝ) (_hσ : 1 ≤ σ) (_hb : 1 ≤ b)
        (_hκ : IsForm Fc κ) (_hcoef : CoefBound (K.poly i) σpoly A)
        (R : (spinActionPatch σ 0 → Amb n) → ℝ)
        (_hR : ContDiff ℝ (⊤ : ENat) R) (d : ℕ)
        (_hjet : ∀ (v : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
           v.IsUnit → v.length ≤ 6 →
             spinNoise b ^ v.length * |rotWord v R (ambientConfig q)| ≤
               D₀*spinNoise b^6*σ^d),
        let F := ambientMainPatch K i σ b κ + R
        ContDiff ℝ (⊤ : ENat) F ∧
          ∀ (q : Config (spinActionPatch σ 0) n) (x : spinActionPatch σ 0)
            (W : Amb n →L[ℝ] Amb n), SpinSkew W → ‖W‖ ≤ 1 →
            |rotDeriv x W F (ambientConfig q)| ≤ C*b*σ^d := by
  obtain ⟨C,hC,H⟩ := ambientMainPatch_jets n 1
  let B := 1+18*(2*max 0 Fc.upper+C*A)+D₀
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro K i σ b κ σpoly hσ hb hκ hcoef R hR d hjet F
  obtain ⟨hM,hMjet⟩ := H K i σ b κ Fc σpoly A hσ hb hA hcoef hκ
  refine ⟨hM.add hR,fun q x W hW hWn => ?_⟩
  let M := ambientMainPatch (n := n) K i σ b κ
  have hMain : |rotDeriv x W M (ambientConfig q)| ≤ 18*(2*max 0 Fc.upper+C*A)*b := by
    refine (rotDeriv_le_fderiv M q x W hWn).trans ?_
    have h := hMjet q 1 le_rfl
    rw [norm_iteratedFDeriv_one,pow_one] at h
    refine h.trans ?_
    nlinarith only [le_max_right 0 Fc.upper,mul_nonneg (sub_nonneg.mpr (le_max_right 0 Fc.upper))
      (show 0 ≤ b by linarith)]
  have hRem : |rotDeriv x W R (ambientConfig q)| ≤ D₀*σ^d := by
    have h := hjet [(x,W)] q (by simp [LocWord.IsUnit,hW,hWn]) (by simp)
    simp only [List.length_cons,List.length_nil,zero_add,pow_one,rotWord] at h
    have hg := SpinPredictionBounds.noise_pos (zero_lt_one.trans_le hb)
    have hg' : spinNoise b ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
    apply le_of_mul_le_mul_left _ hg
    calc
      _ ≤ D₀*spinNoise b^6*σ^d := h
      _ ≤ spinNoise b*(D₀*σ^d) := by
        have hp : spinNoise b^6 ≤ spinNoise b := by
          simpa only [pow_one] using pow_le_pow_of_le_one hg.le hg' (by decide : 1 ≤ 6)
        nlinarith only [mul_le_mul_of_nonneg_right hp
          (show 0 ≤ D₀*σ^d by positivity)]
  change |rotDeriv x W (fun u => M u + R u) (ambientConfig q)| ≤ _
  rw [rotDeriv,fderiv_fun_add (hM.differentiable (by simp) _) (hR.differentiable (by simp) _),
    _root_.add_apply]
  change |rotDeriv x W M (ambientConfig q) + rotDeriv x W R (ambientConfig q)| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add hMain hRem).trans ?_)
  have hp : 1 ≤ σ^d := one_le_pow₀ hσ
  have hs : 0 ≤ 18*(2*max 0 Fc.upper+C*A) := by positivity
  calc
    _ ≤ 18*(2*max 0 Fc.upper+C*A)*b*σ^d + D₀*b*σ^d := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) hp)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD₀.le hb) (by positivity))
    _ ≤ _ := by dsimp only [B]; nlinarith [mul_nonneg (show 0 ≤ b by linarith) (pow_nonneg
      (zero_le_one.trans hσ) d)]

theorem local_action_trace {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (σ b : ℝ) (hσ : 3 ≤ σ)
    (κ : Lattice → ℝ) {Fc : FormClass} (hκ : IsForm Fc κ)
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (q : Config G n) :
    spinActionFold T (fun x q => spinActionMain K i σ b κ x q + spinActionTranslate R x q) q =
      ∑ a : G, (ambientMainPatch (n := n) K i σ b κ + R)
        (fun k : spinActionPatch σ 0 => (q (a+T.proj k.1) : Amb n)) := by
  unfold spinActionFold
  apply Finset.sum_congr rfl
  intro a _
  change spinActionMain K i σ b κ (T.lift a) (q ∘ T.proj) + _ = _
  rw [← LiftUncut.main_patch_at T K i hσ b hκ]
  simp only [spinActionTranslate,map_add,T.proj_lift,Pi.add_apply]

end SigmaModel.SpinDivergence
