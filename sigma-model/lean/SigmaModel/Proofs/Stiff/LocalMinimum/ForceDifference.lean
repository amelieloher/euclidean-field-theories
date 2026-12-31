module

public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
public import SigmaModel.Proofs.Compact.Force.Remainder

/-!
# Force differences on the uncut coordinate box
ConditionalLocalMinimum, P2:L3122–3125.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactMinimumComparison Filter Set ContinuousLinearMap
open scoped Topology Matrix

noncomputable section

variable {g : Grid} {n : ℕ} {T : Config g.X n}

/-- Integrating a block Hessian bound gives an entrywise Lipschitz estimate for the force
along a straight segment, with the same kernel. -/
theorem force_difference (R : TangentCoords T → ℝ) (u : TangentCoords T)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 R (t • u))
    (K : g.X → g.X → ℝ)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)),
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |(fderiv ℝ (fderiv ℝ R) (t • u)) (Pi.single x v) (Pi.single y w)| ≤ K y x)
    (x : g.X) (v : Bg.SpinTangent (T x)) :
    |fderiv ℝ R u (Pi.single x v) - fderiv ℝ R 0 (Pi.single x v)| ≤
      (∑ y, K x y * ‖u y‖) * ‖v‖ := by
  classical
  let f (t : ℝ) := fderiv ℝ R (t • u) (Pi.single x v)
  let f' (t : ℝ) := fderiv ℝ (fderiv ℝ R) (t • u) u (Pi.single x v)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (f' t) t := by
    have h := ((hR t ht).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide) |>.hasFDerivAt
    have hh := h.comp_hasDerivAt t ((hasDerivAt_id t).smul_const u)
    simpa [f, f', Function.comp_def] using
      ((apply ℝ ℝ (Pi.single x v)).hasFDerivAt.comp_hasDerivAt t hh)
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖f' t‖ ≤ (∑ y, K x y * ‖u y‖) * ‖v‖ := by
    let H := fderiv ℝ (fderiv ℝ R) (t • u)
    have hunit (i j : g.X) (a : Bg.SpinTangent (T i)) (b : Bg.SpinTangent (T j)) :
        ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
        |H (Pi.single i a) (Pi.single j b) -
          (0 : Matrix g.X g.X ℝ) i j * inner ℝ (a : Amb n) (b : Amb n)| ≤ K j i := by
      intro ha hb
      simpa using hH t ⟨ht.1, ht.2.le⟩ i j a b ha hb
    have hscale := entry_scale T 0 H (fun i j => K j i) hunit
    have he : u = ∑ y, Pi.single y (u y) := by funext y; simp
    change ‖H u (Pi.single x v)‖ ≤ _
    conv_lhs => rw [he, map_sum, sum_apply, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    simpa using hscale y x (u y) v
  simpa [f, Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun t ht => (hd t ht).hasDerivWithinAt) hb 1 (by norm_num)

/-- Rescale a directional bound at the origin to arbitrary tangent directions. -/
theorem scale_force (L : TangentCoords T →L[ℝ] ℝ) (x : g.X) {C : ℝ}
    (h : ∀ v : Bg.SpinTangent (T x), ‖v‖ ≤ 1 → |L (Pi.single x v)| ≤ C)
    (v : Bg.SpinTangent (T x)) : |L (Pi.single x v)| ≤ C * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have he : v = ‖v‖ • u := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  conv_lhs => rw [he, Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hn.le]
  exact (mul_le_mul_of_nonneg_left (h u hu) hn.le).trans_eq (mul_comm _ _)

end

end SigmaModel.ConditionalLocalMinimum
