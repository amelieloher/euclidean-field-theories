module

public import SigmaModel.Proofs.Exp.HolomorphicJets.BoundedLimit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Holomorphy of mixed real derivatives (L6982, L7030–L7037)

A bounded real difference quotient of holomorphic functions is holomorphic in the
limit. Only the derivatives of the requested order and lower orders are needed.
-/

public section

namespace SigmaModel.HolomorphicJets

open Filter Set Metric
open scoped Topology

theorem holomorphic_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} {D : Set E} {f : ℂ → E → ℂ} {r : ℕ} (hU : IsOpen U)
    (hD : IsOpen D) (hf : ∀ x ∈ D, DifferentiableOn ℂ (fun z => f z x) U)
    (hs : ∀ z ∈ U, ∀ x ∈ D, ContDiffAt ℝ r (f z) x)
    {B : ℝ} (hb : 0 ≤ B)
    (hbound : ∀ z ∈ U, ∀ x ∈ D, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (f z) x‖ ≤ B) :
    ∀ j ≤ r, ∀ x ∈ D, ∀ v : Fin j → E,
      DifferentiableOn ℂ (fun z => iteratedFDeriv ℝ j (f z) x v) U := by
  classical
  intro j
  induction j with
  | zero =>
    intro _ x hx v
    simpa only [iteratedFDeriv_zero_apply] using hf x hx
  | succ j ih =>
    intro hj x hx v
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
    let g (z : ℂ) (y : E) := iteratedFDeriv ℝ j (f z) y (Fin.tail v)
    let q (t : ℝ) (z : ℂ) := if x + t • v 0 ∈ ball x R then
      t⁻¹ • (g z (x + t • v 0) - g z x) else 0
    have hq (t : ℝ) : DifferentiableOn ℂ (q t) U := by
      by_cases ht : x + t • v 0 ∈ ball x R
      · simp only [q, ht, ite_true, Complex.real_smul]
        exact (differentiableOn_const (c := ((t⁻¹ : ℝ) : ℂ))).mul ((ih (by omega) _ (hsub ht) _).sub
          (ih (by omega) x hx _))
      · simp only [q, ht, ite_false]
        exact (differentiableOn_const (c := (0 : ℂ)))
    have hLip (z : ℂ) (hz : z ∈ U) (y : E) (hy : y ∈ ball x R) :
        ‖iteratedFDeriv ℝ j (f z) y - iteratedFDeriv ℝ j (f z) x‖ ≤ B * ‖y - x‖ := by
      refine (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (fun a ha => (hs z hz a (hsub ha)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show j < r by omega))) (fun a ha => ?_) (mem_ball_self hR) hy
      rw [norm_fderiv_iteratedFDeriv]
      exact hbound z hz a (hsub ha) _ hj
    let C := B * ‖v 0‖ * ∏ i : Fin j, ‖Fin.tail v i‖
    have hqb (t : ℝ) (z : ℂ) (hz : z ∈ U) : ‖q t z‖ ≤ C := by
      by_cases ht : x + t • v 0 ∈ ball x R
      · by_cases ht0 : t = 0
        · simp only [q, ht0, inv_zero, zero_smul, ite_self, norm_zero, C]
          positivity
        dsimp only [q]
        rw [ite_eq_left ht, norm_smul]
        have he : g z (x + t • v 0) - g z x =
            (iteratedFDeriv ℝ j (f z) (x + t • v 0) -
              iteratedFDeriv ℝ j (f z) x) (Fin.tail v) := rfl
        rw [he]
        refine (mul_le_mul_of_nonneg_left
          ((ContinuousMultilinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hLip z hz _ ht) (by positivity)))
          (norm_nonneg _)).trans_eq ?_
        rw [add_sub_cancel_left, norm_smul, norm_inv]
        dsimp [C]
        field_simp [abs_ne_zero.mpr ht0]
      · simp only [q, ht, ite_false, norm_zero, C]
        positivity
    have hpoint (z : ℂ) (hz : z ∈ U) :
        Tendsto (fun t => q t z) (𝓝[≠] 0)
          (𝓝 (iteratedFDeriv ℝ (j + 1) (f z) x v)) := by
      have hd := (hs z hz x hx).differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show j < r by omega))
      have hgd : DifferentiableAt ℝ (g z) x := hd.continuousMultilinear_apply_const _
      have he := hd.iteratedFDeriv_succ_apply_left' (m := v)
      have hline : HasDerivAt (fun t : ℝ => g z (x + t • v 0))
          (fderiv ℝ (g z) x (v 0)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => x + t • v 0) (v 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add x
        have hg' : HasFDerivAt (g z) (fderiv ℝ (g z) x) (x + (0 : ℝ) • v 0) := by
          simpa using hgd.hasFDerivAt
        exact hg'.comp_hasDerivAt (0 : ℝ) hlin
      have hlim := hline.tendsto_slope_zero
      rw [he]
      apply hlim.congr'
      have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • v 0 ∈ ball x R := by
        apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
        have hc : Continuous (fun t : ℝ => x + t • v 0) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have he : Tendsto (fun t : ℝ => x + t • v 0) (𝓝 0) (𝓝 x) := by
          simpa using (hc.continuousAt (x := 0)).tendsto
        exact he (ball_mem_nhds x hR)
      filter_upwards [hnear] with t ht
      simp only [q, ht, ite_true, zero_add, zero_smul, add_zero]
    exact (bounded_holomorphic_limit hU hq hqb hpoint).differentiableOn
      (Filter.Eventually.of_forall hq) hU

end SigmaModel.HolomorphicJets
