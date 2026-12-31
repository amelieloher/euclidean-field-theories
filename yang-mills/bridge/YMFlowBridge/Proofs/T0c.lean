import YMFlowBridge.Statements.Group

/-!
# Proof of T0c

The native Lie submodule is the Core's traceless skew-Hermitian submodule.
The trace identity gives the norm of the transported colour coordinates.
-/

namespace Bridge.T0c

open YMFlow
open scoped InnerProductSpace Matrix.Norms.Frobenius

private theorem lieSub_eq (n : ℕ) : (G n).lie = lieSub (n + 2) := by
  ext X
  exact YM.HS.SU.mem

private noncomputable def coordinates (n : ℕ) : (G n).Color ≃ₗ[ℝ] Lie (n + 2) :=
  (G n).colorIso.trans
    { toFun := fun X => ⟨X.val, lieSub_eq n ▸ X.property⟩
      invFun := fun X => ⟨X.mat, (lieSub_eq n).symm ▸ X.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem coordinates_mat (n : ℕ) (c : (G n).Color) :
    (coordinates n c).mat = (G n).colorMat c := rfl

private theorem coordinates_norm (n : ℕ) (c : (G n).Color) :
    ‖coordinates n c‖ = ‖c‖ := by
  have h : inner ℝ (coordinates n c) (coordinates n c) = inner ℝ c c := by
    change lieInner (coordinates n c) (coordinates n c) = _
    change -(((G n).colorMat c * (G n).colorMat c).trace.re) /
      (↑(n + 2) : ℝ) = _
    rw [(G n).trace_color]
    change (↑(n + 2) : ℝ) * inner ℝ c c / ↑(n + 2) = _
    have hn : (↑(n + 2) : ℝ) ≠ 0 := by positivity
    rw [mul_comm, mul_div_cancel_right₀ _ hn]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (coordinates n c), norm_nonneg c]

theorem proof : T0c.Stmt := fun n => by
  let e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2) :=
    { coordinates n with norm_map' := coordinates_norm n }
  refine ⟨e, coordinates_mat n, fun c => ?_⟩
  apply Subtype.ext
  exact (G n).mat_lieExp c

end Bridge.T0c
