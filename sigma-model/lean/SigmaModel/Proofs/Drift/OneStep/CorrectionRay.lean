module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionCoordinateData

/-!
# Short admissible correction rays

L2341–L2348 and L2418. A short coordinate ray stays in the scalar
neighborhood and increases each bounded higher tensor norm by at most one.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapRegularity

namespace CorrectionCoordinates

variable {d : ℕ} {J : Type} [Fintype J] {h : ℝ}

theorem short_ray (S : CorrectionCoordinates d J h) (hh : 0 < h) {F : FormClass}
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 ≤ U) (u v : J → ℝ)
    (hk : IsDriftScalar F h 0 (S.scalar u))
    (hF : driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).F ≤ ENNReal.ofReal U)
    (hG : driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).G ≤ ENNReal.ofReal U) :
    ∃ e : ℝ, 0 < e ∧
      IsDriftScalar F h ε (S.scalar (u+e • v)) ∧
      driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input (u+e • v)).F ≤
        ENNReal.ofReal (U+1) ∧
      driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input (u+e • v)).G ≤
        ENNReal.ofReal (U+1) := by
  obtain ⟨hVs,hVz,hVS,hVA,_⟩ := scalar_linear_direction hh S.K v S.B S.hB
    S.hKs S.hz S.hSym S.hAff S.hNorm
  obtain ⟨τ,hτ,hRad⟩ := scalar_direction_radius hh hε hk hVs hVz hVS hVA
  let e := min τ (1/(S.budget v+1))
  have he : 0 < e := lt_min hτ (div_pos one_pos (by linarith [S.budget_nonneg v]))
  have hSmall : e * S.budget v ≤ 1 := by
    have h := min_le_right τ (1/(S.budget v+1))
    have hh' := (le_div_iff₀ (by linarith [S.budget_nonneg v] : 0 < S.budget v+1)).mp h
    linarith
  have hK : IsDriftScalar F h ε (S.scalar (u+e • v)) := by
    rw [scalar, scalarFamily_line]
    exact (hRad e (by rw [abs_of_pos he]; exact min_le_left _ _)).1
  obtain ⟨hf,hg⟩ := S.tensor_distance u (e • v)
  have hN : ENNReal.ofReal (S.budget (e • v)) ≤ 1 := by
    rw [show S.budget (e • v) = e * S.budget v by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos he]]
    exact (ENNReal.ofReal_le_ofReal hSmall).trans_eq ENNReal.ofReal_one
  refine ⟨e,he,hK,?_,?_⟩
  · have hEq : (S.input (u+e • v)).F =
        (S.input (u+e • v)).F-(S.input u).F+(S.input u).F := by abel
    conv_lhs => rw [hEq]
    exact (tensorNorm_add_le _ _ _ _).trans ((add_le_add (hf.trans hN) hF).trans_eq
      (by rw [add_comm, ENNReal.ofReal_add hU (show 0 ≤ (1:ℝ) by norm_num), ENNReal.ofReal_one]))
  · have hEq : (S.input (u+e • v)).G =
        (S.input (u+e • v)).G-(S.input u).G+(S.input u).G := by abel
    conv_lhs => rw [hEq]
    exact (tensorNorm_add_le _ _ _ _).trans ((add_le_add (hg.trans hN) hG).trans_eq
      (by rw [add_comm, ENNReal.ofReal_add hU (show 0 ≤ (1:ℝ) by norm_num), ENNReal.ofReal_one]))

end CorrectionCoordinates

end SigmaModel.DriftMapOneStepBounds

