module

public import YMFlow.M456.Proofs.RootComparisons.DerivPlaq
public import YMFlow.M456.Proofs.RootComparisons.DerivSmooth
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: (e.rootderivative), pointwise

`|∂_{e'}F_{p,ξ}(U^♮) - f_{p,ξ}(e')| ≤ C_pr √N ((8r+1)‖U^♮(p) - 1‖ + 2 Σ_{e''∈p} ‖U^♮_{e''} - 1‖)`: along the
lines `t ↦ exp(tY at e')U^♮` the function differs from the linear model `⟪ξ, pr(e^{tσY} - 1)⟫`,
`σ = f_p(e')`, by at most a constant times `|t|` plus a constant times `t²`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {L : ℕ+}

/-- The holonomy of the perturbed field against the linear model `e^{σX} - 1`. -/
theorem hol_model {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq : PlaqWithin (InCube 0 r) q) {e' : Link ℤ} (he' : InBox r e') (V : Field (Torus L) (SU N))
    (X : Lie N) :
    ‖Lib.SUChart.mat (hol (expMul (atLink (linkAt z e') X) V) (plaqAt z q)) - Lib.SUChart.mat (hol V (plaqAt z q)) -
                     (Lib.SUChart.mat (expSU (curlTest q e' • X)) - 1)‖ ≤
      ‖Lib.SUChart.mat (expSU X) - 1‖ * (‖Lib.SUChart.mat (hol V (plaqAt z q)) - 1‖ +
                     2 * ∑ k, ‖Lib.SUChart.mat (V ((plaqAt z q).links k)) - 1‖) := by
  set S := ∑ k, ‖Lib.SUChart.mat (V ((plaqAt z q).links k)) - 1‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hiff : ∀ k, (plaqAt z q).links k = linkAt z e' ↔ q.links k = e' := by
    intro k
    rw [plaqAt_links]
    exact ⟨linkAt_inj hL z (hq k).1 he'.1, fun h => by rw [h]⟩
  have hW : ∀ k, expMul (atLink (linkAt z e') X) V ((plaqAt z q).links k) =
      if q.links k = e' then expSU X * V ((plaqAt z q).links k) else V ((plaqAt z q).links k) := by
    intro k
    rw [expMul_atLink_apply]
    by_cases h : q.links k = e'
    · rw [if_pos ((hiff k).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((hiff k).1 h')), if_neg h]
  have hne : ∀ k k', q.links k = e' → k' ≠ k → q.links k' ≠ e' := fun k k' hk hk' h' =>
    hk' (plaq_links_inj q (h'.trans hk.symm))
  have hσ := YMFlow.Lib.Torus.curlTest_apply q e'
  rw [Fin.sum_univ_four] at hσ
  have hH : 0 ≤ ‖Lib.SUChart.mat (hol V (plaqAt z q)) - 1‖ := norm_nonneg _
  have hE : 0 ≤ ‖Lib.SUChart.mat (expSU X) - 1‖ := norm_nonneg _
  have hd : ∀ k, ‖Lib.SUChart.mat (V ((plaqAt z q).links k)) - 1‖ ≤ S := fun k =>
    Finset.single_le_sum (f := fun k => ‖Lib.SUChart.mat (V ((plaqAt z q).links k)) - 1‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ k)
  rw [hol_links, hol_links]
  by_cases h0 : q.links 0 = e'
  · have h1 := hne 0 1 h0 (by decide)
    have h2 := hne 0 2 h0 (by decide)
    have h3 := hne 0 3 h0 (by decide)
    rw [hW 0, hW 1, hW 2, hW 3, if_pos h0, if_neg h1, if_neg h2, if_neg h3]
    rw [if_pos h0, if_neg h1, if_neg h2, if_neg h3] at hσ
    have eσ : curlTest q e' = 1 := by rw [hσ]; simp [plaqSign]
    rw [eσ, one_smul]
    refine (hol_case0 _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hE)
    linarith
  by_cases h1 : q.links 1 = e'
  · have h2 := hne 1 2 h1 (by decide)
    have h3 := hne 1 3 h1 (by decide)
    rw [hW 0, hW 1, hW 2, hW 3, if_neg h0, if_pos h1, if_neg h2, if_neg h3]
    rw [if_neg h0, if_pos h1, if_neg h2, if_neg h3] at hσ
    have eσ : curlTest q e' = 1 := by rw [hσ]; simp [plaqSign]
    rw [eσ, one_smul]
    refine (hol_case1 _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hE)
    linarith [hd 0]
  by_cases h2 : q.links 2 = e'
  · have h3 := hne 2 3 h2 (by decide)
    rw [hW 0, hW 1, hW 2, hW 3, if_neg h0, if_neg h1, if_pos h2, if_neg h3]
    rw [if_neg h0, if_neg h1, if_pos h2, if_neg h3] at hσ
    have eσ : curlTest q e' = -1 := by rw [hσ]; simp [plaqSign]
    rw [eσ, neg_one_smul, YMFlow.Lib.SUChart.expSU_neg]
    refine (hol_case2 _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hE)
    linarith [hd 3]
  by_cases h3 : q.links 3 = e'
  · rw [hW 0, hW 1, hW 2, hW 3, if_neg h0, if_neg h1, if_neg h2, if_pos h3]
    rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3] at hσ
    have eσ : curlTest q e' = -1 := by rw [hσ]; simp [plaqSign]
    rw [eσ, neg_one_smul, YMFlow.Lib.SUChart.expSU_neg]
    refine (hol_case3 _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hE)
    linarith
  rw [hW 0, hW 1, hW 2, hW 3, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3] at hσ
  simp only [add_zero] at hσ
  rw [hσ, zero_smul, YMFlow.Lib.SUChart.expSU_zero']
  have : Lib.SUChart.mat (1 : SU N) = 1 := rfl
  rw [this, sub_self, sub_self, sub_zero, norm_zero]
  exact mul_nonneg hE (add_nonneg (norm_nonneg _) (by linarith))

/-- The functional `M ↦ ⟪ξ, pr M⟫`. -/
@[expose] def ellF (ξ : Lie N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  (innerSL ℝ ξ).comp YMFlow.Lib.Taylor.skewCLM

theorem ellF_apply (ξ : Lie N) (M : Matrix (Fin N) (Fin N) ℂ) : ellF ξ M = inner ℝ ξ (skewPart M) := rfl

theorem abs_ellF_le {ξ : Lie N} (hξ : ‖ξ‖ = 1) (M : Matrix (Fin N) (Fin N) ℂ) : |ellF ξ M| ≤ Cpr N * ‖M‖ := by
  rw [ellF_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hξ, one_mul]
  exact norm_skewPart_le M

/-- The value bound along the perturbation. -/
theorem Fpxi_model (hT : Sixth.TreeClaims N) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq : PlaqWithin (InCube 0 r) q) {e' : Link ℤ} (he' : InBox r e') {ξ : Lie N} (hξ : ‖ξ‖ = 1)
    (U : Field (Torus L) (SU N)) (X : Lie N) :
    |Fpxi z r (plaqAt z q) ξ (expMul (atLink (linkAt z e') X) (rootedField z r U)) -
        ellF ξ (Lib.SUChart.mat (hol (rootedField z r U) (plaqAt z q))) - ellF ξ (Lib.SUChart.mat (expSU (curlTest q e' • X)) - 1)| ≤
      Cpr N * (‖Lib.SUChart.mat (expSU X) - 1‖ *
        ((2 * (∑ k, ((q.1 k).natAbs : ℝ)) + 1) * ‖Lib.SUChart.mat (hol (rootedField z r U) (plaqAt z q)) - 1‖ +
          2 * ∑ k, ‖Lib.SUChart.mat (rootedField z r U ((plaqAt z q).links k)) - 1‖) +
        8 * (∑ k, ((q.1 k).natAbs : ℝ)) * ‖Lib.SUChart.mat (expSU X) - 1‖ ^ 2) := by
  set V := rootedField z r U
  set W := expMul (atLink (linkAt z e') X) V
  set H0 := Lib.SUChart.mat (hol V (plaqAt z q))
  set δ := ‖Lib.SUChart.mat (expSU X) - 1‖
  set nP := ∑ k, ((q.1 k).natAbs : ℝ)
  set S := ∑ k, ‖Lib.SUChart.mat (V ((plaqAt z q).links k)) - 1‖
  have hq1 : InCube 0 r q.1 := (hq 0).1
  rw [Fpxi_eq hL z hq1 ξ W, real_inner_comm]
  rw [show Lib.SUChart.mat (pathProd W z q.1) * Lib.SUChart.mat (hol W (plaqAt z q)) * star (Lib.SUChart.mat (pathProd W z q.1)) =
    Lib.SUChart.mat (pathProd W z q.1 * hol W (plaqAt z q) * (pathProd W z q.1)⁻¹) from rfl, ← ellF_apply]
  rw [← map_sub, ← map_sub]
  refine (abs_ellF_le hξ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ Cpr_nonneg
  have hP : ‖Lib.SUChart.mat (pathProd W z q.1) - 1‖ ≤ nP * δ := by
    have h := norm_pathProd_perturb V (linkAt z e') X z q.1
    rwa [pathProd_rooted hT hr hL z hq1 U] at h
  have hHd := norm_hol_perturb V (linkAt z e') X (plaqAt z q)
  have hH1 : ‖Lib.SUChart.mat (hol W (plaqAt z q)) - 1‖ ≤ 4 * δ + ‖H0 - 1‖ := by
    have : Lib.SUChart.mat (hol W (plaqAt z q)) - 1 = (Lib.SUChart.mat (hol W (plaqAt z q)) - H0) + (H0 - 1) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have hconj := norm_conj_sub' (pathProd W z q.1) (hol W (plaqAt z q))
  have hmod := hol_model hL z hq he' V X
  have e2 : Lib.SUChart.mat (pathProd W z q.1 * hol W (plaqAt z q) * (pathProd W z q.1)⁻¹) - H0 -
      (Lib.SUChart.mat (expSU (curlTest q e' • X)) - 1) =
      (Lib.SUChart.mat (pathProd W z q.1 * hol W (plaqAt z q) * (pathProd W z q.1)⁻¹) - Lib.SUChart.mat (hol W (plaqAt z q))) +
      (Lib.SUChart.mat (hol W (plaqAt z q)) - H0 - (Lib.SUChart.mat (expSU (curlTest q e' • X)) - 1)) := by abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  have hδ : 0 ≤ δ := norm_nonneg _
  have hnP : 0 ≤ nP := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have hH0 : 0 ≤ ‖H0 - 1‖ := norm_nonneg _
  have h3 : 2 * ‖Lib.SUChart.mat (pathProd W z q.1) - 1‖ * ‖Lib.SUChart.mat (hol W (plaqAt z q)) - 1‖ ≤
      2 * (nP * δ) * (4 * δ + ‖H0 - 1‖) := by
    have a1 : 2 * ‖Lib.SUChart.mat (pathProd W z q.1) - 1‖ ≤ 2 * (nP * δ) := by linarith
    exact mul_le_mul a1 hH1 (norm_nonneg _) (by linarith [mul_nonneg hnP hδ])
  have key : 2 * (nP * δ) * (4 * δ + ‖H0 - 1‖) + δ * (‖H0 - 1‖ + 2 * S) =
      δ * ((2 * nP + 1) * ‖H0 - 1‖ + 2 * S) + 8 * nP * δ ^ 2 := by ring
  linarith

end YMFlow.M456.Proofs.RootComparisons
