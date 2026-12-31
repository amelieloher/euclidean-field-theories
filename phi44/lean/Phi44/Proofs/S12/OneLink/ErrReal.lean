module

public import Phi44.Proofs.S12.OneLink.KernelErr
public import Phi44.Proofs.S12.OneLink.Kernel
import Mathlib.Tactic.Linarith

/-!
# The real estimate of the error bound (Lemma 12.1)

After Minkowski and the bound (e.inverse), the `L⁸` norm of the error `𝒥 - J` is bounded by a nested kernel sum. This file bounds
the sum (`oneLink_err_real`): the sum over `v` by `oneLink_star2`, and the remaining sums by `oneLink_K1z`.
-/

open Finset

namespace Phi44.Proofs

/-- The sum over the site `v` of the growth factor. -/
public theorem oneLink_err_inner {b N' : ℕ} [NeZero b] [NeZero N'] {κ c₀ ρ' C₀ : ℝ} (hκ : 0 < κ) (hc₀ : κ ≤ c₀ / b)
    (hρ : κ ≤ ρ') (hC₀ : 0 ≤ C₀) (φ' : TorusField N') (w : TorusSite (b * N')) :
    ∑ v : TorusSite (b * N'), Real.exp (-ρ' * torusDist w v) *
        (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) * Real.exp (|φ' z| / 4)) ≤
      C₀ * coerciveExpMass (κ / 2) * ∑ z : TorusSite N',
        Real.exp (|φ' z| / 4) * Real.exp (-(κ / 2) * torusDist w (scaleSite b z)) := by
  have hz : ∀ z : TorusSite N', ∑ v : TorusSite (b * N'), Real.exp (-ρ' * torusDist w v) *
      Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) ≤
      coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist w (scaleSite b z)) := by
    intro z
    calc _ ≤ ∑ v : TorusSite (b * N'), Real.exp (-κ * torusDist v w) * Real.exp (-κ * torusDist v (scaleSite b z)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [coercive_dist_comm v w]
          have d1 := coercive_dist_nonneg w v
          have d2 := coercive_dist_nonneg v (scaleSite b z)
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 hρ) d1]))
            (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 hc₀) d2])) (Real.exp_nonneg _)
            (Real.exp_nonneg _)
      _ ≤ _ := oneLink_star2 hκ w (scaleSite b z)
  calc ∑ v : TorusSite (b * N'), Real.exp (-ρ' * torusDist w v) *
        (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) * Real.exp (|φ' z| / 4))
      = C₀ * ∑ z : TorusSite N', Real.exp (|φ' z| / 4) * ∑ v : TorusSite (b * N'), Real.exp (-ρ' * torusDist w v) *
          Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) := by
        have := oneLink_pull_a (fun v : TorusSite (b * N') => Real.exp (-ρ' * torusDist w v))
          (fun z : TorusSite N' => Real.exp (|φ' z| / 4))
          (fun v z => Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)))
        have e : ∀ v : TorusSite (b * N'), Real.exp (-ρ' * torusDist w v) *
            (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) * Real.exp (|φ' z| / 4)) =
            C₀ * (Real.exp (-ρ' * torusDist w v) * ∑ z : TorusSite N', Real.exp (|φ' z| / 4) *
              Real.exp (-(c₀ / b) * torusDist v (scaleSite b z))) := by
          intro v
          have : ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) * Real.exp (|φ' z| / 4) =
              ∑ z : TorusSite N', Real.exp (|φ' z| / 4) * Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) :=
            Finset.sum_congr rfl fun z _ => mul_comm _ _
          rw [this]; ring
        simp_rw [e, ← Finset.mul_sum]
        rw [this]
    _ ≤ C₀ * ∑ z : TorusSite N', Real.exp (|φ' z| / 4) *
          (coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist w (scaleSite b z))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hC₀
        exact mul_le_mul_of_nonneg_left (hz z) (Real.exp_nonneg _)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring

theorem oneLink_factor3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (c₁ c₂ : ℝ) (f : α → ℝ) (g : β → ℝ)
    (h : α → β → γ → ℝ) :
    ∑ a, f a * ∑ b, (c₁ * g b) * ∑ c, (c₂ * h a b c) = (c₁ * c₂) * ∑ a, f a * ∑ b, g b * ∑ c, h a b c := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b, ∑ c, (c₂ * h a b c) = c₂ * ∑ c, h a b c := fun b => (Finset.mul_sum _ _ _).symm
  simp_rw [h1]
  have h2 : ∑ b, (c₁ * g b) * (c₂ * ∑ c, h a b c) = (c₁ * c₂) * ∑ b, g b * ∑ c, h a b c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h2]; ring

/-- **The nested kernel sum of the error bound.** -/
public theorem oneLink_err_real (b : ℕ) [NeZero b] {s : ℝ} (hs : 0 < s) :
    ∃ M > (0 : ℝ), ∀ {N' : ℕ} [NeZero N'] {c₀ ρ' cJ C₀ CJ : ℝ}, s ≤ c₀ → s ≤ ρ' → s ≤ cJ → 0 ≤ C₀ → 0 ≤ CJ →
      ∀ (φ' : TorusField N') (y : TorusSite N') (Jabs : TorusSite (b * N') → ℝ), (∀ x, 0 ≤ Jabs x) →
      (∀ x, Jabs x ≤ CJ * Real.exp (-(cJ / b) * torusDist x (scaleSite b y))) → ∀ u : TorusSite (b * N'),
      ∑ x1 : TorusSite (b * N'), Real.exp (-(c₀ / b) * torusDist u x1) *
        ∑ x : TorusSite (b * N'), Jabs x *
          ∑ w : TorusSite (b * N'), Real.exp (-ρ' * (torusDist w x1 + torusDist w x)) *
            ∑ v : TorusSite (b * N'), Real.exp (-ρ' * torusDist w v) *
              (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) * Real.exp (|φ' z| / 4)) ≤
      M * CJ * C₀ * ∑ z : TorusSite N', Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        Real.exp (-((s / 64) / b) * torusDist (scaleSite b y) (scaleSite b z)) * Real.exp (|φ' z| / 4) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  set κ : ℝ := s / b with hκdef
  have hκ : 0 < κ := by positivity
  have hκs : κ ≤ s := by rw [hκdef]; exact div_le_self hs.le hb1
  obtain ⟨M1, hM1, hK⟩ := oneLink_K1z (κ := κ / 2) (by positivity)
  have hM2 := coerciveExpMass_pos (show 0 < κ / 2 by positivity)
  refine ⟨M1 * coerciveExpMass (κ / 2), by positivity, fun {N'} _ {c₀ ρ' cJ C₀ CJ} hc₀ hρ hcJ hC₀ hCJ φ' y Jabs hJ0 hJ u => ?_⟩
  have hc₀' : κ ≤ c₀ / b := div_le_div_of_nonneg_right hc₀ hb.le
  have hcJ' : κ ≤ cJ / b := div_le_div_of_nonneg_right hcJ hb.le
  have hρ' : κ ≤ ρ' := hκs.trans hρ
  have hκ2 : κ / 2 ≤ κ := by linarith
  -- weakening of a kernel
  have wk : ∀ {r r' d : ℝ}, r' ≤ r → 0 ≤ d → Real.exp (-r * d) ≤ Real.exp (-r' * d) := fun hr hd =>
    Real.exp_le_exp.mpr (by nlinarith)
  set K : ℝ := C₀ * coerciveExpMass (κ / 2) with hKdef
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ ∑ x1 : TorusSite (b * N'), Real.exp (-(κ / 2) * torusDist u x1) *
        ∑ x : TorusSite (b * N'), (CJ * Real.exp (-(κ / 2) * torusDist x (scaleSite b y))) *
          ∑ w : TorusSite (b * N'), (K * (Real.exp (-(κ / 2) * torusDist w x1) * Real.exp (-(κ / 2) * torusDist w x) *
            ∑ z : TorusSite N', Real.exp (|φ' z| / 4) * Real.exp (-(κ / 2) * torusDist w (scaleSite b z)))) := by
        refine Finset.sum_le_sum fun x1 _ => mul_le_mul (wk (hκ2.trans hc₀') (coercive_dist_nonneg _ _)) ?_
          (Finset.sum_nonneg fun x _ => mul_nonneg (hJ0 x) (Finset.sum_nonneg fun w _ => mul_nonneg
            (Real.exp_nonneg _) (Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_nonneg _) (mul_nonneg hC₀
              (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))))))
          (Real.exp_nonneg _)
        refine Finset.sum_le_sum fun x _ => mul_le_mul ((hJ x).trans ?_) ?_ ?_ (by positivity)
        · exact mul_le_mul_of_nonneg_left (wk (hκ2.trans hcJ') (coercive_dist_nonneg _ _)) hCJ
        · refine Finset.sum_le_sum fun w _ => ?_
          have h1 := oneLink_err_inner (b := b) (N' := N') (c₀ := c₀) (ρ' := ρ') (C₀ := C₀) hκ hc₀' hρ' hC₀ φ' w
          have e1 : Real.exp (-ρ' * (torusDist w x1 + torusDist w x)) ≤
              Real.exp (-(κ / 2) * torusDist w x1) * Real.exp (-(κ / 2) * torusDist w x) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have := coercive_dist_nonneg w x1
            have := coercive_dist_nonneg w x
            nlinarith [mul_nonneg (sub_nonneg.2 (hκ2.trans hρ')) (coercive_dist_nonneg w x1),
              mul_nonneg (sub_nonneg.2 (hκ2.trans hρ')) (coercive_dist_nonneg w x)]
          calc _ ≤ (Real.exp (-(κ / 2) * torusDist w x1) * Real.exp (-(κ / 2) * torusDist w x)) *
                (C₀ * coerciveExpMass (κ / 2) * ∑ z : TorusSite N', Real.exp (|φ' z| / 4) *
                  Real.exp (-(κ / 2) * torusDist w (scaleSite b z))) :=
                mul_le_mul e1 h1 (Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_nonneg _) (mul_nonneg hC₀
                  (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))))
                  (by positivity)
            _ = _ := by rw [hKdef]; ring
        · exact Finset.sum_nonneg fun w _ => mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun v _ =>
            mul_nonneg (Real.exp_nonneg _) (mul_nonneg hC₀ (Finset.sum_nonneg fun z _ =>
              mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))))
    _ = (CJ * K) * ∑ x1 : TorusSite (b * N'), Real.exp (-(κ / 2) * torusDist u x1) *
        ∑ x : TorusSite (b * N'), Real.exp (-(κ / 2) * torusDist x (scaleSite b y)) *
          ∑ w : TorusSite (b * N'), (Real.exp (-(κ / 2) * torusDist w x1) * Real.exp (-(κ / 2) * torusDist w x)) *
            ∑ z : TorusSite N', Real.exp (|φ' z| / 4) * Real.exp (-(κ / 2) * torusDist w (scaleSite b z)) :=
        oneLink_factor3 CJ K (fun x1 => Real.exp (-(κ / 2) * torusDist u x1))
          (fun x => Real.exp (-(κ / 2) * torusDist x (scaleSite b y)))
          (fun x1 x w => (Real.exp (-(κ / 2) * torusDist w x1) * Real.exp (-(κ / 2) * torusDist w x)) *
            ∑ z : TorusSite N', Real.exp (|φ' z| / 4) * Real.exp (-(κ / 2) * torusDist w (scaleSite b z)))
    _ ≤ (CJ * K) * (M1 * ∑ z : TorusSite N', Real.exp (|φ' z| / 4) *
          Real.exp (-(κ / 2 / 32) * (torusDist u (scaleSite b y) + torusDist (scaleSite b y) (scaleSite b z)))) :=
        mul_le_mul_of_nonneg_left (hK u (scaleSite b y) (fun z => scaleSite b z)
          (fun z => Real.exp (|φ' z| / 4)) (fun z => Real.exp_nonneg _)) (by positivity)
    _ = _ := by
        have e : ∀ z : TorusSite N', Real.exp (-(κ / 2 / 32) * (torusDist u (scaleSite b y) +
            torusDist (scaleSite b y) (scaleSite b z))) =
            Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
              Real.exp (-((s / 64) / b) * torusDist (scaleSite b y) (scaleSite b z)) := by
          intro z
          rw [← Real.exp_add]; congr 1; rw [hκdef]; ring
        rw [hKdef]
        simp_rw [e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring

end Phi44.Proofs
