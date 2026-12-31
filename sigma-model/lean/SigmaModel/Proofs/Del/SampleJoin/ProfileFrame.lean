module

public import SigmaModel.Defs.Del.Insertion
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Frame changes for the sampled profiles of DelSampleJoin

A source-plane isometry and a target-sphere isometry give the base, phase and
sign in the prescribed insertion coordinate, P2:L4074–4080 and P2:L4509–4515.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del

noncomputable section

private def cross (x y : Amb 3) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))

private theorem inner_dot (x y : Amb 3) :
    inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem cross_norm_orthogonality {b a : Amb 3} (hb : ‖b‖ = 1) (ha : ‖a‖ = 1)
    (hba : inner ℝ b a = 0) :
    ‖cross b a‖ = 1 ∧ inner ℝ b (cross b a) = 0 ∧ inner ℝ a (cross b a) = 0 := by
  have hnorm : ‖cross b a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dot, cross, WithLp.ofLp_toLp, cross_dot_cross,
      ← inner_dot, ← inner_dot, ← inner_dot, ← inner_dot,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb, ha]
    have hab : inner ℝ a b = 0 := by rw [real_inner_comm]; exact hba
    rw [hab, hba]
    norm_num
  refine ⟨by nlinarith [norm_nonneg (cross b a)], ?_, ?_⟩
  · rw [inner_dot, cross, WithLp.ofLp_toLp]
    exact dot_self_cross _ _
  · rw [inner_dot, cross, WithLp.ofLp_toLp]
    exact dot_cross_self _ _

private theorem cross_frame_coordinates {b a x : Amb 3} (hb : ‖b‖ = 1) (ha : ‖a‖ = 1)
    (hba : inner ℝ b a = 0) (hbx : inner ℝ b x = 0) :
    x = inner ℝ a x • a + inner ℝ (cross b a) x • cross b a ∧
      ‖x‖ ^ 2 = inner ℝ a x ^ 2 + inner ℝ (cross b a) x ^ 2 := by
  obtain ⟨hc, hbc, hac⟩ := cross_norm_orthogonality hb ha hba
  have hab : inner ℝ a b = 0 := by rw [real_inner_comm]; exact hba
  have hcb : inner ℝ (cross b a) b = 0 := by rw [real_inner_comm]; exact hbc
  have hca : inner ℝ (cross b a) a = 0 := by rw [real_inner_comm]; exact hac
  let f : Fin 3 → Amb 3 := ![b, a, cross b a]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hb, ha, hc, hba, hbc, hac, hab, hcb, hca]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (Amb 3) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let B := OrthonormalBasis.mk hf (hf.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have h1 := B.sum_repr' x
  have h2 := B.sum_sq_inner_right x
  rw [OrthonormalBasis.coe_mk, Fin.sum_univ_three] at h1 h2
  constructor
  · simpa [f, hbx] using h1.symm
  · simpa [f, hbx] using h2.symm

private theorem phase_of_tangent {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    {b : Sph 3} {a : Amb 3} (ha : ‖a‖ = 1) (hba : inner ℝ (b : Amb 3) a = 0) :
    ∃ v : Sph 2, frameVector frame b v = a := by
  have hbf : inner ℝ (b : Amb 3) (frame b : Amb 3) = 0 :=
    (real_inner_comm _ _).trans (hf.2 b)
  obtain ⟨hrep, hnorm⟩ := cross_frame_coordinates (norm_eq_of_mem_sphere b)
    (norm_eq_of_mem_sphere (frame b)) hbf hba
  let w : Amb 2 := WithLp.toLp 2 ![inner ℝ (frame b : Amb 3) a,
    inner ℝ (cross b (frame b)) a]
  have hw : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change inner ℝ (frame b : Amb 3) a ^ 2 + inner ℝ (cross b (frame b)) a ^ 2 = 1
      rw [← hnorm, ha, one_pow]
    nlinarith [norm_nonneg w]
  refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, ?_⟩
  exact hrep.symm

private theorem orientation_of_tangent {b a c : Amb 3}
    (hb : ‖b‖ = 1) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hba : inner ℝ b a = 0) (hbc : inner ℝ b c = 0) (hac : inner ℝ a c = 0) :
    ∃ e : Fin 2, c = -(if e = 0 then (1 : ℝ) else -1) • cross b a := by
  obtain ⟨hrep, hnorm⟩ := cross_frame_coordinates hb ha hba hbc
  rw [hac, zero_smul, zero_add] at hrep
  rw [hc, hac, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, one_pow] at hnorm
  rcases sq_eq_one_iff.mp hnorm.symm with h | h
  · exact ⟨1, by simpa [h] using hrep⟩
  · exact ⟨0, by simpa [h] using hrep⟩

private def tangentEmbed : E2 →ₗ[ℝ] Amb 3 where
  toFun x := WithLp.toLp 2 ![x 0, -x 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

private theorem tangentEmbed_inner (x y : E2) :
    inner ℝ (tangentEmbed x) (tangentEmbed y) = inner ℝ x y := by
  simp [PiLp.inner_apply, tangentEmbed, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem axis_inner_tangentEmbed (w : E2) :
    inner ℝ (EuclideanSpace.single 2 (1 : ℝ)) (tangentEmbed w) = 0 := by
  simp [EuclideanSpace.inner_single_left, tangentEmbed]

private theorem profile_linear_form (ψ : ℝ → ℝ) (ρ t : ℝ) (A : E2 ≃ₗᵢ[ℝ] E2) (x : E2) :
    let k := t * ψ (‖x‖ / ρ)
    let d := ‖x‖ ^ 2 + k ^ 2
    insertionProfile ψ ρ t A.toContinuousLinearEquiv x =
      (2 * k / d) • tangentEmbed (A x) + ((‖x‖ ^ 2 - k ^ 2) / d) • EuclideanSpace.single 2 1 := by
  dsimp only
  ext i
  fin_cases i <;> simp [insertionProfile, tangentEmbed] <;> ring

/-- Every orthogonal image of a round continuum profile is a lattice profile with
some base, phase and sign, with the same scale and cutoff radius. -/
theorem profile_isometry (ψ : ℝ → ℝ) (ρ t : ℝ) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    ∃ (b : Sph 3) (v : Sph 2) (sign : Fin 2),
      (b : Amb 3) = O (EuclideanSpace.single 2 1) ∧
      ∀ x, O (insertionProfile ψ ρ t A.toContinuousLinearEquiv x) =
        profileAt ψ ρ t frame b v sign x := by
  let e : Fin 2 → E2 := fun i => EuclideanSpace.single i 1
  let T : E2 →ₗ[ℝ] Amb 3 := O.toLinearEquiv.toLinearMap ∘ₗ tangentEmbed ∘ₗ A.toLinearEquiv
  let b₀ : Amb 3 := O (EuclideanSpace.single 2 1)
  have hb : ‖b₀‖ = 1 := by simp [b₀]
  let b : Sph 3 := ⟨b₀, mem_sphere_zero_iff_norm.mpr hb⟩
  have hinner (x y : E2) : inner ℝ (T x) (T y) = inner ℝ x y := by
    simp [T, O.inner_map_map, tangentEmbed_inner, A.inner_map_map]
  have hperp (x : E2) : inner ℝ b₀ (T x) = 0 := by
    simp [b₀, T, O.inner_map_map, axis_inner_tangentEmbed]
  have hn (x : E2) : ‖T x‖ = ‖x‖ := by
    have h := hinner x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  have h₀ : ‖T (e 0)‖ = 1 := by simp [hn, e]
  have h₁ : ‖T (e 1)‖ = 1 := by simp [hn, e]
  have h01 : inner ℝ (T (e 0)) (T (e 1)) = 0 := by
    rw [hinner]
    simp [e, EuclideanSpace.inner_single_left]
  obtain ⟨v, hv⟩ := phase_of_tangent hf (b := b) h₀ (hperp (e 0))
  obtain ⟨sign, hsign⟩ := orientation_of_tangent hb h₀ h₁ (hperp _) (hperp _) h01
  refine ⟨b, v, sign, rfl, fun x => ?_⟩
  let k := t * ψ (‖x‖ / ρ)
  let d := ‖x‖ ^ 2 + k ^ 2
  have he : x 0 • e 0 + x 1 • e 1 = x := by
    ext i
    fin_cases i <;> simp [e]
  have hTx : T x = x 0 • T (e 0) + x 1 • T (e 1) := by
    conv_lhs => rw [← he]
    rw [map_add, map_smul, map_smul]
  rw [profile_linear_form, map_add, map_smul, map_smul]
  change (2 * k / d) • T x + ((‖x‖ ^ 2 - k ^ 2) / d) • b₀ =
    profileAt ψ ρ t frame b v sign x
  rw [hTx, hsign]
  have hN : profileAt ψ ρ t frame b v sign x =
      (2 * k * x 0 / d) • T (e 0) +
        ((if sign = 0 then 1 else -1) * (-2 * k * x 1 / d)) • cross b₀ (T (e 0)) +
        ((‖x‖ ^ 2 - k ^ 2) / d) • b₀ := by
    simp only [profileAt, hv, cross, b, k, d, insertionProfile,
      ContinuousLinearEquiv.refl_apply, PiLp.toLp_apply, Matrix.cons_val]
  rw [hN, smul_add, smul_smul, smul_smul, smul_smul]
  congr 2 <;> ring_nf

end
end SigmaModel.DelSampleJoin


