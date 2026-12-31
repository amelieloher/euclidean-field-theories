module

public import SigmaModel.Proofs.Compact.Minimum.Fixed
public import SigmaModel.Proofs.Compact.Minimum.Root
public import SigmaModel.Proofs.Compact.Minimum.TangentEnergy

/-!
# Tangent-ball minimization via the ambient scalar equation (P2:L1049–1051).
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

@[expose] def embedTangent (T : Config X n) (z : TangentCoords T) : X × Fin n → ℝ :=
  flattenArray fun x => (z x : Amb n)

omit [DecidableEq X] in
theorem tangent_embed (T : Config X n) (z : TangentCoords T) :
    tangentArray T (embedTangent T z) = z := by
  funext x
  simp [tangentArray_apply, embedTangent, project_eq_self]

omit [DecidableEq X] in
theorem normal_embed (T : Config X n) (z : TangentCoords T) (x : X) :
    normalMap T x (embedTangent T z) = 0 := by
  rw [normalMap_apply, embedTangent, ambient_flatten]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (z x).property

omit [DecidableEq X] in
theorem fixedEnergy_embed (T : Config X n) (W : TangentCoords T → ℝ) (z : TangentCoords T) :
    fixedEnergy T W (embedTangent T z) = W z := by
  simp [fixedEnergy, tangent_embed, normal_embed]

omit [DecidableEq X] in
theorem fixedEnergy_ge (T : Config X n) (W : TangentCoords T → ℝ) (z : X × Fin n → ℝ) :
    W (tangentArray T z) ≤ fixedEnergy T W z := by
  unfold fixedEnergy
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem fixedForce_bound (T : Config X n) (W : TangentCoords T → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hs : ContDiffAt ℝ 1 W 0)
    (hF : ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
      |fderiv ℝ W 0 (Pi.single x v)| ≤ B) :
    ‖scalarForce (fixedEnergy T W) 0‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  rintro ⟨x, i⟩
  rw [Real.norm_eq_abs, scalarForce, fixedEnergy_fderiv _ _ _ _
    (by simpa using hs.differentiableAt (by norm_num))]
  simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [tangentArray_single]
  exact hF x _ ((SpinOutput.project_norm_le _ _).trans (by simp))

theorem fixedHessian_bound (T : Config X n) (W : TangentCoords T → ℝ)
    (A : Matrix X X ℝ) (z : X × Fin n → ℝ) (hs : ContDiffAt ℝ 2 W (tangentArray T z))
    (w : X → X → ℝ)
    (hh : ∀ x y (v : Bg.SpinTangent (T x)) (u : Bg.SpinTangent (T y)),
      ‖v‖ ≤ 1 → ‖u‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 W (tangentArray T z) ![Pi.single x v, Pi.single y u] -
        A x y * inner ℝ (v : Amb n) (u : Amb n)| ≤ w x y)
    (xi yj : X × Fin n) :
    |iteratedFDeriv ℝ 2 (fixedEnergy T W) z ![Pi.single xi 1, Pi.single yj 1] -
      referenceHessian T A xi yj| ≤ w xi.1 yj.1 := by
  rw [fixedEnergy_hessian _ _ _ _ _ hs, referenceHessian]
  have hn : (∑ x : X, normalMap T x (Pi.single xi 1) * normalMap T x (Pi.single yj 1)) =
      if xi.1 = yj.1 then normalBasis T xi.1 xi.2 * normalBasis T yj.1 yj.2 else 0 := by
    rcases xi with ⟨x, i⟩
    rcases yj with ⟨y, j⟩
    simp only [normalMap_single]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  rw [hn, add_sub_add_right_eq_sub]
  rcases xi with ⟨x, i⟩
  rcases yj with ⟨y, j⟩
  rw [tangentArray_single, tangentArray_single]
  exact hh x y _ _ ((SpinOutput.project_norm_le _ _).trans (by simp))
    ((SpinOutput.project_norm_le _ _).trans (by simp))

omit [DecidableEq X] in
theorem tangentDomain_convex (T : Config X n) (r : ℝ) (hr : 0 ≤ r) :
    Convex ℝ {z : X × Fin n → ℝ | ∀ x, ‖tangentArray T z x‖ ≤ r} := by
  have he : {z : X × Fin n → ℝ | ∀ x, ‖tangentArray T z x‖ ≤ r} =
      (tangentArray T) ⁻¹' Metric.closedBall 0 r := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  rw [he]
  exact (convex_closedBall _ _).linear_preimage (tangentArray T).toLinearMap

omit [DecidableEq X] in
/-- Strict minimality on the ambient domain yields strict minimality on the
tangent ball and forces the normal component of the root to vanish. -/
theorem minimum_from_fixed (T : Config X n) (W : TangentCoords T → ℝ)
    (r : ℝ) (z : X × Fin n → ℝ) (hz : ∀ x, ‖tangentArray T z x‖ ≤ r)
    (hmin : ∀ v : X × Fin n → ℝ, (∀ x, ‖tangentArray T v x‖ ≤ r) →
      v ≠ z → fixedEnergy T W z < fixedEnergy T W v) :
    z = embedTangent T (tangentArray T z) ∧
      ∀ w : TangentCoords T, (∀ x, ‖w x‖ ≤ r) → w ≠ tangentArray T z →
        W (tangentArray T z) < W w := by
  have heq : z = embedTangent T (tangentArray T z) := by
    by_contra hne
    have h := hmin _ (by simpa [tangent_embed] using hz) (Ne.symm hne)
    rw [fixedEnergy_embed] at h
    exact (not_lt_of_ge (fixedEnergy_ge T W z)) h
  refine ⟨heq, fun w hw hne => ?_⟩
  have hne' : embedTangent T w ≠ z := by
    intro h
    apply hne
    rw [← h, tangent_embed]
  have hh := hmin _ (by simpa [tangent_embed] using hw) hne'
  rw [fixedEnergy_embed] at hh
  exact (fixedEnergy_ge T W z).trans_lt hh

end

end SigmaModel.CompactMinimumTools
