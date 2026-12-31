module

public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-! # Simultaneous ambient rotations for RegularSizeEstimate (P2:L2654–2658). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact NormedSpace

noncomputable section

/-- The skew field sending the reference unit spin to its tangent velocity. -/
def tangentGenerator {n : ℕ} (q u : Amb n) : Amb n →L[ℝ] Amb n :=
  (innerSL ℝ q).smulRight u - (innerSL ℝ u).smulRight q

theorem tangentGenerator_skew {n : ℕ} (q u : Amb n) : Bg.SpinSkew (tangentGenerator q u) := by
  intro v w
  simp only [tangentGenerator, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm v q, real_inner_comm v u]
  ring

theorem tangentGenerator_apply {n : ℕ} {q u : Amb n}
    (hq : ‖q‖ = 1) (hu : inner ℝ u q = 0) : tangentGenerator q u q = u := by
  simp [tangentGenerator, hq, hu]

theorem norm_tangentGenerator_le {n : ℕ} (q u : Amb n) :
    ‖tangentGenerator q u‖ ≤ 2 * ‖q‖ * ‖u‖ := by
  unfold tangentGenerator
  refine (norm_sub_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, innerSL_apply_norm]
  ring_nf
  rfl

theorem tangent_velocity_subtraction {n : ℕ} {q u : Amb n}
    (hq : ‖q‖ = 1) (hu : inner ℝ u q = 0) (q' u' : Amb n) :
    ‖u' - tangentGenerator q u q'‖ ≤ ‖u' - u‖ + (2*‖u‖) * ‖q'-q‖ := by
  let A := tangentGenerator q u
  change ‖u' - A q'‖ ≤ _
  have he : A q = u := tangentGenerator_apply hq hu
  have hA : ‖A‖ ≤ 2*‖u‖ := by
    change ‖tangentGenerator q u‖ ≤ _
    simpa only [hq, mul_one] using norm_tangentGenerator_le q u
  have hd : A (q'-q) = A q' - u := by rw [map_sub, he]
  have hbound : ‖A (q'-q)‖ ≤ (2*‖u‖) * ‖q'-q‖ :=
    (A.le_opNorm (q'-q)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg (q'-q)))
  calc
    _ ≤ ‖u' - u‖ + ‖u - A q'‖ := norm_sub_le_norm_sub_add_norm_sub u' u (A q')
    _ = ‖u' - u‖ + ‖A (q'-q)‖ := by rw [hd, norm_sub_rev u]
    _ ≤ _ := add_le_add_right hbound _

private theorem normalized_rotation {X : Type*} {n : ℕ} {U : Config X n → ℝ}
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) {y : X → Amb n} (hy : ∀ j, y j ≠ 0) :
    normalizedExtension U (r ∘ y) =
      U (rotConfig r (fun j => unitSpin (y j) (hy j))) := by
  have hn (j : X) : (r ∘ y) j ≠ 0 := by
    intro hz
    apply hy j
    exact r.injective (by simpa only [Function.comp_apply, map_zero] using hz)
  rw [normalizedExtension, dite_eq_left hn]
  congr 1
  funext j
  apply Subtype.ext
  change hat (r (y j)) = r (hat (y j))
  simp [hat]

/-- Rotational invariance on the chart implies the infinitesimal identity on its
open ambient inverse image. -/
theorem normalized_rotation_derivative {R n : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart τ)))
    (hrot : ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) q, q ∈ chart τ → U (rotConfig r q) = U q)
    {A : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A)
    {y : Site R R → Amb n} (hy : y ∈ ambientChart (chart τ)) :
    fderiv ℝ (normalizedExtension U) y (A ∘ y) = 0 := by
  have hopen := CompactMinimumComparison.ambientChart_open (R := R) (n := n) τ
  have hs := ((hU y hy).contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  let r := Bg.rotationExpIso A hA
  let f (t : ℝ) : Site R R → Amb n := r t ∘ y
  have hz (i : Site R R) : r 0 (y i) = y i := by
    simp [r, Bg.rotationExpIso_apply, Bg.rotationExp_zero]
  have h0 : f 0 = y := funext hz
  have hpath : HasDerivAt f (A ∘ y) (0 : ℝ) := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [f, r, Function.comp_apply, Bg.rotationExpIso_apply,
      Bg.rotationExp_zero, one_apply_eq_self] using
      Bg.hasDerivAt_rotationExp_apply A 0 (y i)
  have hderiv := (h0 ▸ hs.hasFDerivAt : HasFDerivAt (normalizedExtension U)
    (fderiv ℝ (normalizedExtension U) y) (f 0)).comp_hasDerivAt 0 hpath
  obtain ⟨hn, hchart⟩ := hy
  have hc : normalizedExtension U ∘ f = fun _ => U (fun i => unitSpin (y i) (hn i)) := by
    funext t
    exact (normalized_rotation (r t) hn).trans (hrot _ _ hchart)
  rw [hc] at hderiv
  exact hderiv.unique (hasDerivAt_const _ _)

end

end SigmaModel.RegularSizeEstimate
