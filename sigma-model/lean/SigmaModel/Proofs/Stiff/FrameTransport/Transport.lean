module

public import SigmaModel.Defs.Stiff.Potential

/-!
# The local shortest rotation `Stiff.transport` on tangent vectors
P2:L2465, L2538. General facts on `transport T T'`: it is linear, sends every vector to the
tangent space at `T'`, preserves inner products of tangent vectors at `T`, and is the identity
on the tangent space at `T` when `T' = T`. The only condition on the pair is that it is not
antipodal, `1 + ⟪T, T'⟫ ≠ 0`.
-/

public section

namespace SigmaModel.ConditionalFrameTransport

open SigmaModel.Stiff

variable {n : ℕ}

/-- `transport T T'` as a linear map. -/
noncomputable def transportLinear (T T' : Amb n) : Amb n →ₗ[ℝ] Amb n where
  toFun := transport T T'
  map_add' v w := by
    simp only [transport, inner_add_right, add_div, add_smul]
    abel
  map_smul' c v := by
    simp only [transport, real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul,
      mul_div_assoc]

@[simp]
theorem transportLinear_apply (T T' v : Amb n) : transportLinear T T' v = transport T T' v :=
  (rfl)

/-- The image of any vector is tangent at the new base point. -/
theorem inner_transport_base {T T' : Amb n} (hT' : ‖T'‖ = 1) (h : 1 + inner ℝ T T' ≠ 0)
    (v : Amb n) : inner ℝ T' (transport T T' v) = 0 := by
  unfold transport
  rw [inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hT',
    real_inner_comm T T']
  field_simp
  ring

/-- `transport T T'` preserves inner products of tangent vectors at `T`. -/
theorem inner_transport_transport {T T' v w : Amb n} (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1)
    (h : 1 + inner ℝ T T' ≠ 0) (hv : inner ℝ T v = 0) (hw : inner ℝ T w = 0) :
    inner ℝ (transport T T' v) (transport T T' w) = inner ℝ v w := by
  have hsum : inner ℝ (T + T') (T + T') = 2 * (1 + inner ℝ T T') := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hT, hT', real_inner_comm T T']
    ring
  have hv' : inner ℝ v (T + T') = inner ℝ T' v := by
    rw [inner_add_right, real_inner_comm T v, hv, zero_add, real_inner_comm T' v]
  have hw' : inner ℝ (T + T') w = inner ℝ T' w := by
    rw [inner_add_left, hw, zero_add]
  unfold transport
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hsum, hv', hw']
  field_simp
  ring

/-- With equal base points the transport does not move tangent vectors. -/
theorem transport_self {T v : Amb n} (hv : inner ℝ T v = 0) : transport T T v = v := by
  simp [transport, hv]

end SigmaModel.ConditionalFrameTransport
