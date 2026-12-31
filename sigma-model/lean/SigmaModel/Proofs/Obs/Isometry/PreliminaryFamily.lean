module

public import SigmaModel.Proofs.Obs.EdgeLift.Lift
public import SigmaModel.Proofs.Obs.Isometry.Conjugation
public import SigmaModel.Proofs.Obs.Isometry.DepthZero

/-!
# Preliminary lifts and their canonical inverse kernels (Isometry, L952–L988).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

/-- One family of preliminary lifts, with their inverses selected at all
admissible forms. -/
structure PreliminaryFamily (F : FormClass) where
  β : (Lattice → ℝ) → EdgeCoef
  J : (Lattice → ℝ) → EdgeCoef
  c : ℝ
  B : ℝ
  c_pos : 0 < c
  B_pos : 0 < B
  base : β laplaceForm = edgeScalar 1
  lift : ∀ κ, IsForm F κ → (β κ).IsLift κ c B
  swap : ∀ κ, IsForm F κ → β (fun z => κ (swapAxes z)) = (β κ).swap
  diff : ∀ κ κ' t, IsForm F κ → IsForm F κ' → FormDistLe κ κ' F.rate t →
    (β κ).DistLe (β κ') c (B * t)
  inverse : ∀ κ, IsForm F κ → (J κ).DistLe 0 c B ∧
    kerMul (edgeKer (β κ)) (edgeKer (J κ)) = kerOne

theorem exists_preliminary_family (F : FormClass) : Nonempty (PreliminaryFamily F) := by
  classical
  obtain ⟨β, c, B, hc, hB, hbase, hβ, hd⟩ := EdgeLift.proof F
  let J (κ : Lattice → ℝ) : EdgeCoef :=
    if h : IsForm F κ then Classical.choose (hβ κ h).1.inverse else 0
  have hJ κ (h : IsForm F κ) : (J κ).DistLe 0 c B ∧
      kerMul (edgeKer (β κ)) (edgeKer (J κ)) = kerOne := by
    simpa only [J, dite_eq_left h] using Classical.choose_spec (hβ κ h).1.inverse
  exact ⟨⟨β, J, c, B, hc, hB, hbase, fun κ h => (hβ κ h).1,
    fun κ h => (hβ κ h).2, hd, hJ⟩⟩

namespace PreliminaryFamily

variable {F : FormClass} (p : PreliminaryFamily F)

theorem J_symm {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    ∀ z i j, p.J κ (-z) j i = p.J κ z i j :=
  inverse_coef_symm p.c_pos.le (p.lift κ hκ).bound (p.inverse κ hκ).1
    (p.lift κ hκ).symm (p.inverse κ hκ).2

theorem J_left {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    kerMul (edgeKer (p.J κ)) (edgeKer (p.β κ)) = kerOne :=
  inverse_coef_right p.c_pos.le (p.lift κ hκ).bound (p.inverse κ hκ).1
    (p.lift κ hκ).symm (p.inverse κ hκ).2

theorem J_turn {κ : Lattice → ℝ} (hκ : IsForm F κ) : (p.J κ).IsTurnInvariant :=
  inverse_rotate p.c_pos.le (p.lift κ hκ).bound (p.inverse κ hκ).1
    (p.J_left hκ) (p.inverse κ hκ).2 (p.lift κ hκ).turn

theorem J_swap {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    p.J (fun z => κ (swapAxes z)) = (p.J κ).swap :=
  inverse_swap p.c_pos.le (p.lift κ hκ).bound (p.inverse κ hκ).1
    (p.inverse _ hκ.swap).1 (p.swap κ hκ) (p.J_left hκ) (p.inverse _ hκ.swap).2

theorem J_base (hκ : IsForm F laplaceForm) : p.J laplaceForm = edgeScalar 1 := by
  have h := (p.inverse _ hκ).2
  rw [p.base, edgeKer_scalar, one_smul, kerMul_one_left] at h
  apply edgeKer_injective
  rw [h, edgeKer_scalar, one_smul]

theorem J_diff {κ κ' : Lattice → ℝ} {t : ℝ}
    (hκ : IsForm F κ) (hκ' : IsForm F κ') (hd : FormDistLe κ κ' F.rate t) :
    (p.J κ).DistLe (p.J κ') p.c (2 * p.B ^ 3 * t) := by
  have h := edge_inverse_difference p.c_pos.le (p.lift κ hκ).bound (p.lift κ' hκ').bound
    (p.inverse κ hκ).1 (p.inverse κ' hκ').1 (p.J_left hκ) (p.inverse κ' hκ').2
    (p.diff κ κ' t hκ hκ' hd)
  convert h using 1
  ring

theorem symbol_coercive {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    let γ := (2 * p.B ^ 2)⁻¹ / (4 * p.B)
    (∀ q : Fin 2 → ℝ, Bg.IsKernelCoercive (edgeSymbol (p.β κ) (realMomentum q)) γ) ∧
      ∀ q : Fin 2 → ℝ, Bg.IsKernelCoercive (edgeSymbol (p.J κ) (realMomentum q)) γ :=
  inverse_pair_coercive p.c_pos p.B_pos (p.lift κ hκ).bound (p.inverse κ hκ).1
    (p.lift κ hκ).symm (symbol_at_zero (p.lift κ hκ).zero_mode) (p.inverse κ hκ).2

theorem J_zero_mode {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    edgeSymbol (p.J κ) (realMomentum 0) = 1 := by
  have h := symbol_inverse p.c_pos (p.lift κ hκ).bound (p.inverse κ hκ).1
    (p.inverse κ hκ).2 0
  rw [symbol_at_zero (p.lift κ hκ).zero_mode, Matrix.one_mul] at h
  exact h

end PreliminaryFamily

end SigmaModel.ObsIsometry
