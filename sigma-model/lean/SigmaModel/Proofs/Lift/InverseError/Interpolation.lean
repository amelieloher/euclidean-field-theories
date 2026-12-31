module

public import SigmaModel.Proofs.Lift.GaussianCompare.ClosedJets
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Recover a small first derivative from a small value and a moderate second derivative
Used for the parameter residual of L3923 and L3981.
-/

public section

namespace SigmaModel.LiftInverseError

open Set Metric Filter
open scoped Topology

private theorem taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hc : Convex ℝ U) {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 2 f x)
    (h₂ : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  have hdiff (z : E) (hz : z ∈ U) :
      DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf z hz).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero
  have hL (z : E) (hz : z ∈ U) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖z - x‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le hdiff _ hc hx hz
    intro w hw
    have hh := h₂ w hw
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hh
    exact hh
  have hxy := hc.segment_subset hx hy
  have hbd (z : E) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤
      M * ‖y - x‖ := by
    refine (hL z (hxy hz)).trans (mul_le_mul_of_nonneg_left ?_ hM)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have he : a • x + b • y - x = b • (y - x) := by
      rw [smul_sub]
      have hxx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      rw [eq_sub_of_add_eq hxx]
      abel
    rw [he, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z (hxy hz)).differentiableAt (by decide)) hbd
    (convex_segment (𝕜 := ℝ) x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [pow_two, mul_assoc] using hh

private theorem derivative_on_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hc : Convex ℝ U) {f : E → ℝ} {M ε t : ℝ} (hM : 0 ≤ M)
    (ht : 0 < t) (hf : ∀ x ∈ U, ContDiffAt ℝ 2 f x)
    (h₂ : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    (hval : ∀ x ∈ U, |f x| ≤ ε) {x v : E} (hx : x ∈ U) (hy : x + t • v ∈ U) :
    |fderiv ℝ f x v| ≤ 2 * ε / t + M * t * ‖v‖ ^ 2 := by
  have h := taylor_bound hc hM hf h₂ hx hy
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, map_smul,
    Real.norm_eq_abs, smul_eq_mul, mul_pow] at h
  have hdiff : |f (x + t • v) - f x| ≤ 2 * ε :=
    (abs_sub _ _).trans (by linarith [hval _ hx, hval _ hy])
  have htriangle := abs_sub (f (x + t • v) - f x)
    (f (x + t • v) - f x - t * fderiv ℝ f x v)
  have he : f (x + t • v) - f x - (f (x + t • v) - f x - t * fderiv ℝ f x v) =
      t * fderiv ℝ f x v := by ring
  rw [he, abs_mul, abs_of_nonneg ht.le] at htriangle
  have hbound : |fderiv ℝ f x v| ≤
      (2 * ε + M * (t ^ 2 * ‖v‖ ^ 2)) / t := by
    apply (le_div_iff₀ ht).mpr
    linarith only [htriangle, hdiff, h]
  refine hbound.trans_eq ?_
  field_simp

private theorem inward_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (r : ℝ) (hr : 1 ≤ r) (x y : V)
    (hx : x ∈ interior (closedBall 0 r)) (hy : ‖y‖ ≤ 1) :
    x + t • (y - r⁻¹ • x) ∈ interior (closedBall 0 r) := by
  have htr : 0 < t / r := by positivity
  have htR : t / r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hin : (1 - t / r) • x + (t / r) • (r • y) ∈ interior (closedBall 0 r) :=
    (convex_closedBall (0 : V) r).combo_interior_closure_mem_interior hx
      (subset_closure (by simpa [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by linarith : 0 ≤ r)] using
          mul_le_mul_of_nonneg_left hy (show 0 ≤ r by linarith)))
      (sub_pos.mpr htR) htr.le (by ring)
  convert hin using 1
  rw [sub_smul, smul_sub, one_smul, smul_smul, smul_smul,
    div_mul_cancel₀ t (by linarith : r ≠ 0), div_eq_mul_inv]
  abel

/-- On a product of balls of radii at least one, a small value and a bounded second
derivative control the first derivative up to the boundary. -/
theorem derivative_on_closed_product {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R Z : ℝ} (hR : 1 ≤ R) (hZ : 1 ≤ Z)
    (f : E × F → ℝ) (ε M t : ℝ) (hε : 0 ≤ ε) (hM : 0 ≤ M) (ht : 0 < t) (ht1 : t < 1)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 R ×ˢ closedBall 0 Z))
    (hval : ∀ p ∈ closedBall 0 R ×ˢ closedBall 0 Z, |f p| ≤ ε)
    (hf₂ : ∀ p ∈ interior (closedBall 0 R ×ˢ closedBall 0 Z), ContDiffAt ℝ 2 f p)
    (h₂ : ∀ p ∈ interior (closedBall 0 R ×ˢ closedBall 0 Z),
      ‖iteratedFDeriv ℝ 2 f p‖ ≤ M) :
    ∀ p ∈ closedBall 0 R ×ˢ closedBall 0 Z, ‖fderiv ℝ f p‖ ≤ 4 * ε / t + 5 * M * t := by
  let U := closedBall (0 : E) R ×ˢ closedBall (0 : F) Z
  have hU : IsClosed U := isClosed_closedBall.prod isClosed_closedBall
  have hc : Convex ℝ U := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hne : (interior U).Nonempty := by
    rw [interior_prod_eq]
    exact ⟨(0, 0), interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by linarith)),
      interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by linarith))⟩
  have hcl := (hc.closure_interior_eq_closure_of_nonempty_interior hne).trans hU.closure_eq
  have hmain (p : E × F) (hp : p ∈ interior U) : ‖fderiv ℝ f p‖ ≤ 4 * ε / t + 5 * M * t := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv'
    have hv : ‖v‖ ≤ 1 := hv'.le
    let d : E × F := (-(R⁻¹ • p.1), -(Z⁻¹ • p.2))
    have hp' : p.1 ∈ interior (closedBall 0 R) ∧ p.2 ∈ interior (closedBall 0 Z) := by
      have hh := hp
      rwa [interior_prod_eq] at hh
    have hpn : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ Z := by
      have hh := interior_subset hp
      simpa [U, mem_closedBall, dist_zero_right] using hh
    have hd : ‖d‖ ≤ 1 := by
      change max ‖-(R⁻¹ • p.1)‖ ‖-(Z⁻¹ • p.2)‖ ≤ 1
      rw [norm_neg, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),
        Real.norm_of_nonneg (by positivity : 0 ≤ Z⁻¹)]
      exact max_le (by rw [mul_comm, ← div_eq_mul_inv, div_le_one (by linarith)]; exact hpn.1)
        (by rw [mul_comm, ← div_eq_mul_inv, div_le_one (by linarith)]; exact hpn.2)
    have hvd : ‖v + d‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have hstep (v : E × F) (hv : ‖v‖ ≤ 1) : p + t • (v + d) ∈ interior U := by
      rw [interior_prod_eq]
      refine ⟨?_, ?_⟩
      · simpa [d, sub_eq_add_neg] using
          inward_step t ht ht1 R hR p.1 v.1 hp'.1 ((norm_fst_le _).trans hv)
      · simpa [d, sub_eq_add_neg] using
          inward_step t ht ht1 Z hZ p.2 v.2 hp'.2 ((norm_snd_le _).trans hv)
    have h₁ := derivative_on_segment hc.interior hM ht hf₂ h₂
      (fun x hx => hval x (interior_subset hx)) hp (hstep v hv)
    have h₂' := derivative_on_segment hc.interior hM ht hf₂ h₂
      (fun x hx => hval x (interior_subset hx)) hp (by simpa using hstep 0 (by simp))
    have he : (fderiv ℝ f p) v = (fderiv ℝ f p) (v + d) - (fderiv ℝ f p) d := by
      rw [map_add, add_sub_cancel_right]
    rw [Real.norm_eq_abs, he]
    calc
      _ ≤ |fderiv ℝ f p (v + d)| + |fderiv ℝ f p d| := abs_sub _ _
      _ ≤ 4 * ε / t + 5 * M * t := by
        have hd' := pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hvd' := pow_le_pow_left₀ (norm_nonneg _) hvd 2
        calc
          _ ≤ (2 * ε / t + M * t * ‖v + d‖ ^ 2) +
              (2 * ε / t + M * t * ‖d‖ ^ 2) := add_le_add h₁ h₂'
          _ ≤ (2 * ε / t + M * t * 2 ^ 2) + (2 * ε / t + M * t * 1 ^ 2) := by gcongr
          _ = _ := by ring
  intro p hp
  have hpU : p ∈ U := hp
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hcl.symm ▸ hpU)
  have hu := uniqueDiffOn_convex hc hne
  have hcont := (hf.continuousOn_fderivWithin hu le_rfl).norm p hp
  have hT := hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlim, Eventually.of_forall fun n => interior_subset (hv n)⟩)
  have hB : ‖fderivWithin ℝ f U p‖ ≤ 4 * ε / t + 5 * M * t := by
    apply le_of_tendsto' hT
    intro n
    change ‖fderivWithin ℝ f U (v n)‖ ≤ _
    rw [fderivWithin_eq_fderiv (hu _ (interior_subset (hv n)))
      ((hf₂ _ (hv n)).differentiableAt (by decide))]
    exact hmain _ (hv n)
  have hh := LiftGaussianCompareAnalysis.norm_iteratedFDeriv_le_within hU hc hne hf hpU
    (k := 1) le_rfl
  rw [norm_iteratedFDeriv_one, norm_iteratedFDerivWithin_one f (hu p hpU)] at hh
  exact hh.trans hB

end SigmaModel.LiftInverseError