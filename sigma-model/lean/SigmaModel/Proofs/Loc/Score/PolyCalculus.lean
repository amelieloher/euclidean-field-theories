module

public import SigmaModel.Proofs.Loc.Score.Chart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Derivatives of the relative-spin monomials for `LocChordScore`, L3065. -/

public section

namespace SigmaModel.LocScore

open Bg

variable {n : ℕ}

/-- Exact derivative of a relative spin, bounded in terms of the ambient velocities. -/
theorem relativeSpin_deriv {f g : ℝ → Amb n} {f' g' : Amb n} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hf₀ : ‖f t‖ = 1) (hg₀ : ‖g t‖ = 1) :
    ∃ v : Amb n, HasDerivAt (fun s => spinProj (f s) (g s)) v t ∧
      ‖v‖ ≤ 2 * (‖f'‖ + ‖g'‖) := by
  let J := inner ℝ (f t) g' + inner ℝ f' (g t)
  let a := inner ℝ (f t) (g t)
  refine ⟨g' - (a • f' + J • f t), hg.sub ((hf.inner ℝ hg).smul hf), ?_⟩
  have hJ : |J| ≤ ‖f'‖ + ‖g'‖ := by
    dsimp [J]
    refine (abs_add_le ..).trans ?_
    simpa only [hf₀, hg₀, one_mul, mul_one, add_comm] using
      add_le_add (abs_real_inner_le_norm (f t) g') (abs_real_inner_le_norm f' (g t))
  have ha : |a| ≤ 1 := by
    simpa only [a, hf₀, hg₀, one_mul] using abs_real_inner_le_norm (f t) (g t)
  calc
    _ ≤ ‖g'‖ + (‖a • f'‖ + ‖J • f t‖) :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, hf₀, mul_one]
      nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg f')]

theorem relativeSpin_norm (e : Sph n) (v : Amb n) :
    ‖spinProj e v‖ ≤ ‖v - (e : Amb n)‖ := by
  have h : spinProj e (v - (e : Amb n)) = spinProj e v := by
    simp only [spinProj, inner_sub_right, spinInner, sub_smul, one_smul]
    abel
  rw [← h]
  exact spinProj_norm e _

open Classical in
/-- Bound a derivative of a product from one bound for its factors and one for their speeds. -/
theorem product_deriv_bound {h : ℕ} (f : Fin h → ℝ → ℝ) (v : Fin h → ℝ)
    {t D V : ℝ} (hD : 0 ≤ D) (_hV : 0 ≤ V)
    (hf : ∀ i, HasDerivAt (f i) (v i) t) (h₀ : ∀ i, |f i t| ≤ D)
    (h₁ : ∀ i, |v i| ≤ V) :
    ∃ w, HasDerivAt (fun s => ∏ i, f i s) w t ∧ |w| ≤ (h : ℝ) * D ^ (h - 1) * V := by
  have hder := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hf i)
  refine ⟨_, hder, ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin h, D ^ (h - 1) * V := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hprod : (∏ k ∈ Finset.univ.erase i, |f k t|) ≤ D ^ (h - 1) := by
        refine (Finset.prod_le_prod₀ (g := fun _ => D)
          (fun k _ => abs_nonneg (f k t)) (fun k _ => h₀ k)).trans_eq ?_
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      rw [smul_eq_mul, abs_mul, Finset.abs_prod]
      exact mul_le_mul hprod (h₁ i) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem relativeInner_deriv {f g₁ g₂ : ℝ → Amb n} {f' g₁' g₂' : Amb n} {t S A : ℝ}
    (hf : HasDerivAt f f' t) (hg₁ : HasDerivAt g₁ g₁' t) (hg₂ : HasDerivAt g₂ g₂' t)
    (hf₀ : ‖f t‖ = 1) (hg₁₀ : ‖g₁ t‖ = 1) (hg₂₀ : ‖g₂ t‖ = 1)
    (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hf' : ‖f'‖ ≤ A) (hg₁' : ‖g₁'‖ ≤ A) (hg₂' : ‖g₂'‖ ≤ A)
    (h₁ : ‖g₁ t - f t‖ ≤ S) (h₂ : ‖g₂ t - f t‖ ≤ S) :
    |inner ℝ (spinProj (f t) (g₁ t)) (spinProj (f t) (g₂ t))| ≤ S ^ 2 ∧
    ∃ v, HasDerivAt (fun s =>
      inner ℝ (spinProj (f s) (g₁ s)) (spinProj (f s) (g₂ s))) v t ∧ |v| ≤ 8 * S * A := by
  let e₀ : Sph n := ⟨f t, by simpa only [Metric.mem_sphere, dist_zero_right] using hf₀⟩
  have hR₁ : ‖spinProj (f t) (g₁ t)‖ ≤ S := (relativeSpin_norm e₀ _).trans h₁
  have hR₂ : ‖spinProj (f t) (g₂ t)‖ ≤ S := (relativeSpin_norm e₀ _).trans h₂
  have hbd := (abs_real_inner_le_norm (spinProj (f t) (g₁ t)) (spinProj (f t) (g₂ t))).trans
    (mul_le_mul hR₁ hR₂ (norm_nonneg _) hS)
  rw [← sq] at hbd
  refine ⟨hbd, ?_⟩
  obtain ⟨v₁, hd₁, hv₁⟩ := relativeSpin_deriv hf hg₁ hf₀ hg₁₀
  obtain ⟨v₂, hd₂, hv₂⟩ := relativeSpin_deriv hf hg₂ hf₀ hg₂₀
  refine ⟨_, hd₁.inner ℝ hd₂, ?_⟩
  have hV₁ : ‖v₁‖ ≤ 4 * A := by linarith
  have hV₂ : ‖v₂‖ ≤ 4 * A := by linarith
  refine (abs_add_le ..).trans ?_
  calc
    _ ≤ S * (4 * A) + (4 * A) * S :=
      add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hR₁ hV₂ (norm_nonneg _) hS))
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hV₁ hR₂ (norm_nonneg _) (by positivity)))
    _ = _ := by ring

end SigmaModel.LocScore
