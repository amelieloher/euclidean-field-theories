module

public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# Curvature at the terminal observation

At the terminal scale (t_M=	heta). Small bare coupling lets the
(S1) curvature absorb the fitted Hessian error, as used in Step 4
of Proposition 12.7 (paper line 4258).
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Topology Matrix ContDiff

namespace Phi44.Proofs.Average

private theorem terminal_hessian_of_form {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) {c t a C : ℝ} (hc : 0 ≤ c) (hsmall : C * a ≤ c * t / 2)
    (hA : ∀ φ, FormLE
      (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
        (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (hessian H φ)) :
    HessianGE (c * t / 2) H := by
  intro φ f
  have hh := hA φ f
  have hLap : 0 ≤ f ⬝ᵥ (-laplacian N *ᵥ f) := coercive_laplacian_nonneg f
  have hsq : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hess (x y : TorusSite N) : hessian H φ x y = sitePartial x (sitePartial y H) φ := by
    rw [gibbs_secondPartial hH]
    simp only [hessian, Matrix.of_apply, derivEntry]
    have hd := hH.differentiable_iteratedFDeriv (m := 1) (by norm_num) φ
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ, iteratedFDeriv_one_apply]
    exact gibbs_secondPartial hH φ x y
  have hRight :
      f ⬝ᵥ (hessian H φ *ᵥ f) =
        ∑ x, ∑ y, f x * sitePartial x (sitePartial y H) φ * f y := by
    simp only [dotProduct, mulVec, hess, Finset.mul_sum, mul_assoc]
  simp only [sub_mulVec, smul_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_add, smul_eq_mul] at hh
  rw [hRight, show f ⬝ᵥ f = ∑ x, f x ^ 2 by simp only [dotProduct, pow_two]] at hh
  nlinarith only [hh, mul_nonneg hc hLap, mul_le_mul_of_nonneg_right hsmall hsq]

/-- At small bare coupling the top-level law has a positive Hessian
lower bound uniform in the depth (M). -/
public theorem tuned_terminal_hessian (hT : TunedMass.Stmt) (hB : BoundsAtEveryField.Stmt) :
    TunedSetup.Eventually fun D => ∃ a > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
        let H := flowEnergy D.b D.Q M (T.lam M) g M
        ContDiff ℝ 2 H ∧ HessianGE a H := by
  obtain ⟨c, hc, hB⟩ := hB
  obtain ⟨ϱ, hϱT, hϱB⟩ := (hT.and hB).exists
  obtain ⟨κ, hκT, hκB⟩ := (hϱT.and hϱB).exists
  obtain ⟨δ, hδT, hδB⟩ := (hκT.and hκB).exists
  obtain ⟨Λ, hΛT, hΛB⟩ := (hδT.and hδB).exists
  obtain ⟨ϱ', hϱ'T, C, hC, hϱ'B⟩ := (hΛT.and hΛB).exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hϱ'T, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd, hϱ'B b hb3 hodd, Ioo_mem_nhdsGT zero_lt_one] with θ hθT hθB hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hΛ'T, hΛ'B⟩ := (hθT.and hθB).exists
  obtain ⟨ς, hςT, _, _, hAll, _⟩ := (hΛ'T.and hΛ'B).exists
  obtain ⟨K, hK⟩ := (hςT Q hratio).exists
  obtain ⟨_, _, C₁, hC₁, hCb⟩ := hK
  filter_upwards [hCb] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  have hθ₀ := hθ.1
  refine ⟨c * θ / 2, by positivity, ?_⟩
  let g₀ := c * θ / (4 * C * C₁)
  have hg₀ : 0 < g₀ := by dsimp [g₀]; positivity
  filter_upwards [hK', Ioo_mem_nhdsGT hg₀] with g hg hg'
  intro T M hM H
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨l, r₀, hl, hr, hU, hWin⟩ := (hg M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, r, gm, hCoords⟩ := hU.exists_isFlowCoords
  have hwins := hWin ν r gm hCoords
  have hm : M ≤ s.n := le_rfl
  have hwin := (hwins.1 M hm).2.2.2 (T.lam M) ⟨hl, hr⟩
  have hsize := hwins.2.2.2.2 M hm
  have hgm : 0 < gm M (T.lam M) := hwin.2.2.2.2.1
  have hsmall : C * (C₁ * gm M (T.lam M)) ≤ c * θ / 2 := by
    have hglt := (lt_div_iff₀ (by positivity : 0 < 4 * C * C₁)).mp hg'.2
    have hgmle := mul_le_mul_of_nonneg_left hwin.2.2.2.2.2.1 (show 0 ≤ C * C₁ by positivity)
    nlinarith only [hglt, hgmle]
  have hEven : Even (levelSide Q b M M) := hratio.2.2.1.mul_right _
  have hφ := hAll (levelSide Q b M M) hEven M _ _ hwin.2.1
    (ν M (T.lam M)) hsize.1.1 (s.sched M) hsize.1.2.1 (C₁ * gm M (T.lam M))
    (mul_nonneg hC₁.le hgm.le) hsize.2.1
  have htop : s.sched M = θ := by
    simp [s, Stop.last, Stop.sched_eq, schedAt]
  have hH : ContDiff ℝ 2 H := hwin.2.1.2.1.1.of_le (by simp)
  have hform := fun φ => (hφ φ).1
  simp only [htop] at hform
  exact ⟨hH, terminal_hessian_of_form hH hc.le hsmall hform⟩

end Phi44.Proofs.Average
