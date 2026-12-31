module

public import Phi44.Proofs.S7.Ref.HolomorphicBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of the cleared extension denominator

Paper lines 1058–1062. Work on a complex ball in the momentum and
perturbation amplitude jointly. The unperturbed denominator at the real
center dominates the squared central block factor. Uniform bounds on
the noncentral inverses give a uniform Cauchy estimate for the full sum.
-/

open Complex Finset Metric

namespace Phi44.Proofs

/-- Cleared denominator of the extension symbol, with the central ratio cancelled. -/
@[expose] public noncomputable def capacityExtensionDenominator {K : Type*}
    (A : Finset K) (k₀ : K) (f L : K → ℂ) : ℂ :=
  f k₀ ^ 2 + L k₀ * (1 + ∑ k ∈ A, f k ^ 2 / L k)

private theorem capacity_denom_eval_real {K : Type*} (A : Finset K) (k₀ : K)
    (f L : K → ℂ) (a : ℝ)
    (hf : ∀ k, ∃ u : ℝ, f k = u) (hL : ∀ k, ∃ u : ℝ, 0 ≤ u ∧ L k = u)
    (ha : a ≤ ‖f k₀‖ ^ 2) :
    a ≤ (capacityExtensionDenominator A k₀ f L).re := by
  choose v hv using hf
  choose u hu hLu using hL
  have ha' : a ≤ v k₀ ^ 2 := by
    simpa only [hv, norm_real, Real.norm_eq_abs, sq_abs] using ha
  have hsum : 0 ≤ ∑ k ∈ A, v k ^ 2 / u k :=
    sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hu k)
  simp only [capacityExtensionDenominator, hv, hLu, ← ofReal_pow, ← ofReal_div,
    ← ofReal_sum, ← ofReal_one, ← ofReal_add, ← ofReal_mul, ofReal_re]
  exact ha'.trans (le_add_of_nonneg_right (mul_nonneg (hu k₀) (by linarith only [hsum])))

/-- A bounded holomorphic perturbation of size at most one times the
amplitude can be included in the complex ball argument. The resulting
momentum radius and amplitude threshold do not depend on the alias count. -/
public theorem capacity_full_denominator_bound
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a c C W r : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (hW : 0 ≤ W) (hr : 0 < r) :
    ∃ σ > (0 : ℝ), σ ≤ min r c / 2 ∧
    ∀ (A : Finset K) (k₀ : K) (x : E) (f L P : K → E → ℂ),
      (∀ k z, z ∈ closedBall x r → DifferentiableAt ℂ (f k) z) →
      (∀ k z, z ∈ closedBall x r → DifferentiableAt ℂ (L k) z) →
      (∀ k z, z ∈ closedBall x r → DifferentiableAt ℂ (P k) z) →
      (∀ k z, z ∈ closedBall x r → ‖P k z‖ ≤ 1) →
      (∀ z ∈ closedBall x r, ‖L k₀ z‖ ≤ C) →
      (∀ z ∈ closedBall x r, ∀ k ∈ A, c ≤ ‖L k z‖) →
      (∀ z ∈ closedBall x r, ‖f k₀ z‖ ^ 2 + ∑ k ∈ A, ‖f k z‖ ^ 2 ≤ W) →
      (∀ k, ∃ u : ℝ, f k x = u) →
      (∀ k, ∃ u : ℝ, 0 ≤ u ∧ L k x = u) →
      a ≤ ‖f k₀ x‖ ^ 2 →
      ∀ z ∈ closedBall x σ, ∀ u : ℂ, ‖u‖ ≤ σ →
        a / 2 ≤ (capacityExtensionDenominator A k₀
          (fun k => f k z) (fun k => L k z + u * P k z)).re := by
  let R := min r c / 2
  have hR : 0 < R := half_pos (lt_min hr hc)
  have hRr : R ≤ r := (half_le_self (le_of_lt (lt_min hr hc))).trans (min_le_left _ _)
  have hRc : R ≤ c / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let B := W + (C + R) * (1 + 2 * W / c)
  have hB : 0 < B := by dsimp [B]; positivity
  let σ := min (R / 2) (a * R / (4 * B))
  have hσ : 0 < σ := lt_min (half_pos hR) (by positivity)
  refine ⟨σ, hσ, (min_le_left _ _).trans (half_le_self hR.le), ?_⟩
  intro A k₀ x f L P hf hL hP hPb hC' hc' hW' hfr hLr ha' z hz u hu
  let v : E × ℂ := (x, 0)
  let G (k : K) (w : E × ℂ) := L k w.1 + w.2 * P k w.1
  let D (w : E × ℂ) := capacityExtensionDenominator A k₀ (fun k => f k w.1) (fun k => G k w)
  have hcoord {w : E × ℂ} (hw : w ∈ closedBall v R) :
      w.1 ∈ closedBall x r ∧ ‖w.2‖ ≤ R := by
    have hh := mem_closedBall_iff_norm.mp hw
    change max ‖w.1 - x‖ ‖w.2 - 0‖ ≤ R at hh
    rw [sub_zero, max_le_iff] at hh
    exact ⟨mem_closedBall_iff_norm.mpr (hh.1.trans hRr), hh.2⟩
  have hε {w : E × ℂ} (hw : w ∈ closedBall v R) (k : K) : ‖w.2 * P k w.1‖ ≤ R := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hPb k _ (hcoord hw).1) (norm_nonneg _)).trans
      (by rw [mul_one]; exact (hcoord hw).2)
  have hInv {w : E × ℂ} (hw : w ∈ closedBall v R) {k : K} (hk : k ∈ A) :
      c / 2 ≤ ‖G k w‖ := by
    have hl := hc' _ (hcoord hw).1 k hk
    have hh := norm_le_norm_sub_add (L k w.1) (G k w)
    have he : L k w.1 - G k w = -(w.2 * P k w.1) := by dsimp only [G]; ring
    rw [he, norm_neg] at hh
    linarith only [hl, hh, hε hw k, hRc]
  have hDiff : DifferentiableOn ℂ D (closedBall v R) := by
    intro w hw
    have hG (k : K) : DifferentiableAt ℂ (G k) w :=
      ((hL k w.1 (hcoord hw).1).comp w differentiableAt_fst).add
        (differentiableAt_snd.mul ((hP k w.1 (hcoord hw).1).comp w differentiableAt_fst))
    have hf' (k : K) : DifferentiableAt ℂ (fun a : E × ℂ => f k a.1) w :=
      (hf k w.1 (hcoord hw).1).comp w differentiableAt_fst
    have hsum : DifferentiableAt ℂ (fun a : E × ℂ => ∑ k ∈ A, f k a.1 ^ 2 / G k a) w := by
      apply DifferentiableAt.fun_sum
      intro k hk
      have hne := norm_pos_iff.mp ((half_pos hc).trans_le (hInv hw hk))
      simpa only [div_eq_mul_inv] using (hf' k |>.fun_pow 2).fun_mul ((hG k).fun_inv hne)
    exact ((hf' k₀ |>.pow 2).add ((hG k₀).mul ((differentiableAt_const (1 : ℂ)).add hsum))).differentiableWithinAt
  have hBd (w : E × ℂ) (hw : w ∈ closedBall v R) : ‖D w‖ ≤ B := by
    have hfw := hW' _ (hcoord hw).1
    have hf0 : ‖f k₀ w.1‖ ^ 2 ≤ W := hfw.trans' (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    have hfs : (∑ k ∈ A, ‖f k w.1‖ ^ 2) ≤ W := hfw.trans' (le_add_of_nonneg_left (sq_nonneg _))
    have hG0 : ‖G k₀ w‖ ≤ C + R := (norm_add_le ..).trans (add_le_add (hC' _ (hcoord hw).1) (hε hw k₀))
    have hsum : ‖∑ k ∈ A, f k w.1 ^ 2 / G k w‖ ≤ 2 * W / c := by
      calc
        _ ≤ ∑ k ∈ A, ‖f k w.1 ^ 2 / G k w‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ A, ‖f k w.1‖ ^ 2 / (c / 2) := sum_le_sum fun k hk => by
          rw [norm_div, norm_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (half_pos hc) (hInv hw hk)
        _ ≤ 2 * W / c := by rw [← sum_div]; exact (div_le_div_of_nonneg_right hfs (half_pos hc).le).trans_eq (by ring)
    unfold D capacityExtensionDenominator
    refine (norm_add_le ..).trans (add_le_add (by simpa only [norm_pow] using hf0) ?_)
    rw [norm_mul]
    refine mul_le_mul hG0 ((norm_add_le ..).trans ?_) (norm_nonneg _) (add_nonneg hC hR.le)
    rw [norm_one]
    exact add_le_add le_rfl hsum
  have hsv : (z, u) ∈ closedBall v σ := by
    rw [mem_closedBall_iff_norm]
    change max ‖z - x‖ ‖u - 0‖ ≤ σ
    rw [sub_zero]
    exact max_le (mem_closedBall_iff_norm.mp hz) hu
  have hchange := ref_holomorphicBall_change_le D hR hDiff hBd
    (closedBall_subset_closedBall (min_le_left _ _) hsv)
  have hsmall : ‖D (z, u) - D v‖ ≤ a / 2 := by
    refine hchange.trans ((mul_le_mul_of_nonneg_left
      ((mem_closedBall_iff_norm.mp hsv).trans (min_le_right _ _)) (by positivity)).trans_eq ?_)
    field_simp [hR.ne', hB.ne']
    ring
  have hreal : a ≤ (D v).re := by
    simpa only [D, v, G, zero_mul, add_zero] using capacity_denom_eval_real A k₀ _ _ a hfr hLr ha'
  have hre := re_le_norm (D v - D (z, u))
  rw [sub_re, norm_sub_rev] at hre
  change a / 2 ≤ (D (z, u)).re
  linarith only [hreal, hre, hsmall]

end Phi44.Proofs
