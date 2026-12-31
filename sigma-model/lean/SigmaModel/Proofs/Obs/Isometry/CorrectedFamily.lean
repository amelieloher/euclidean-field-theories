module

public import SigmaModel.Proofs.Obs.Isometry.PreliminaryFamily
public import SigmaModel.Proofs.Obs.Isometry.CorrectedInverse
public import SigmaModel.Proofs.Obs.Isometry.DefectAlgebra

/-!
# A common family of corrected positive lifts (Isometry, L996–L1000).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsFold ObsEdgeLift

/-- The corrected lift is the inverse of the corrected preliminary inverse.
The gradient it represents is unchanged. -/
structure CorrectedFamily {F : FormClass} (p : PreliminaryFamily F) (lam : ℝ) where
  β : (Lattice → ℝ) → EdgeCoef
  a : ℝ
  M : ℝ
  K : ℝ
  γ : ℝ
  a_pos : 0 < a
  M_pos : 0 < M
  K_pos : 0 < K
  γ_pos : 0 < γ
  bound : ∀ κ, IsForm F κ → (β κ).DistLe 0 a M
  inv_bound : ∀ κ, IsForm F κ → (correctedInv lam (p.J κ)).DistLe 0 a M
  inv : ∀ κ, IsForm F κ →
    kerMul (edgeKer (correctedInv lam (p.J κ))) (edgeKer (β κ)) = kerOne
  inv' : ∀ κ, IsForm F κ →
    kerMul (edgeKer (β κ)) (edgeKer (correctedInv lam (p.J κ))) = kerOne
  symm : ∀ κ, IsForm F κ → ∀ z i j, β κ (-z) j i = β κ z i j
  turn : ∀ κ, IsForm F κ → (β κ).IsTurnInvariant
  swap : ∀ κ, IsForm F κ → β (fun z => κ (swapAxes z)) = (β κ).swap
  diff : ∀ κ κ' t, IsForm F κ → IsForm F κ' → FormDistLe κ κ' F.rate t →
    (β κ).DistLe (β κ') a (K * t)
  coercive : ∀ κ, IsForm F κ → ∀ q : Fin 2 → ℝ,
    IsKernelCoercive (edgeSymbol (β κ) (realMomentum q)) γ
  gradient : ∀ κ, IsForm F κ →
    kerMul (edgeKer (β κ)) (gradKer unitStep) =
      kerMul (edgeKer (p.β κ)) (gradKer unitStep)

theorem exists_corrected_family {F : FormClass} (p : PreliminaryFamily F)
    (lam : ℝ) (hl : 0 ≤ lam) : Nonempty (CorrectedFamily p lam) := by
  classical
  have hpB := p.B_pos
  let B₀ := p.B + lam * (64 * Real.exp (2 * p.c) * p.B ^ 2)
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  let γ₀ := (2 * p.B ^ 2)⁻¹ / (4 * p.B)
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; positivity
  let J (κ : Lattice → ℝ) := correctedInv lam (p.J κ)
  have hJ (κ : Lattice → ℝ) (hk : IsForm F κ) : (J κ).DistLe 0 p.c B₀ :=
    correctedInv_bound p.c_pos.le hl (p.inverse κ hk).1
  have hs (κ : Lattice → ℝ) (hk : IsForm F κ) :
      ∀ z i j, J κ (-z) j i = J κ z i j :=
    correctedInv_symm p.c_pos.le (p.inverse κ hk).1 (p.J_symm hk)
  have hzero (κ : Lattice → ℝ) (hk : IsForm F κ) :
      edgeSymbol (J κ) (realMomentum 0) = 1 :=
    correctedInv_zero p.c_pos (p.inverse κ hk).1 (p.J_zero_mode hk)
  have hJpos (κ : Lattice → ℝ) (hk : IsForm F κ) : EdgeLower (J κ) γ₀ := by
    have hh := coeff_edges_lower (half_pos p.c_pos) (edgeSymbol_strip p.c_pos (hJ κ hk))
      (fun q _ => correctedInv_coercive p.c_pos hl (p.inverse κ hk).1 (p.J_symm hk)
        (p.symbol_coercive hk).2 q)
    rwa [edgeSymbol_coeff p.c_pos (hJ κ hk)] at hh
  obtain ⟨a₁, B₁, ha₁, hB₁, hinv⟩ :=
    exists_edge_inverse p.c B₀ γ₀ p.c_pos hB₀ hγ₀
  let β (κ : Lattice → ℝ) : EdgeCoef :=
    if h : IsForm F κ then Classical.choose (hinv (J κ) (hJ κ h) (hJpos κ h)) else 0
  have hβ κ (hk : IsForm F κ) : (β κ).DistLe 0 a₁ B₁ ∧
      kerMul (edgeKer (J κ)) (edgeKer (β κ)) = kerOne := by
    simpa only [β, dite_eq_left hk] using Classical.choose_spec (hinv (J κ) (hJ κ hk) (hJpos κ hk))
  let a := min p.c a₁
  let M := max B₀ B₁
  have ha : 0 < a := lt_min p.c_pos ha₁
  have hM : 0 < M := hB₁.trans_le (le_max_right _ _)
  have hβb κ (hk : IsForm F κ) : (β κ).DistLe 0 a M :=
    dist_mono (hβ κ hk).1 (min_le_right _ _) (le_max_right _ _)
  have hJb κ (hk : IsForm F κ) : (J κ).DistLe 0 a M :=
    dist_mono (hJ κ hk) (min_le_left _ _) (le_max_left _ _)
  have hsym κ (hk : IsForm F κ) : ∀ z i j, β κ (-z) j i = β κ z i j :=
    inverse_coef_symm ha.le (hJb κ hk) (hβb κ hk) (hs κ hk) (hβ κ hk).2
  have hinv' κ (hk : IsForm F κ) :
      kerMul (edgeKer (β κ)) (edgeKer (J κ)) = kerOne :=
    inverse_coef_right ha.le (hJb κ hk) (hβb κ hk) (hs κ hk) (hβ κ hk).2
  let γ := (2 * M ^ 2)⁻¹ / (4 * M)
  let L := (1 + lam * (128 * Real.exp (2 * p.c) * p.B)) * (2 * p.B ^ 3)
  let K := 2 * (M * L * M)
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨⟨β, a, M, K, γ, ha, hM, hK, hγ, hβb, hJb,
    fun κ hk => (hβ κ hk).2, hinv', hsym, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro κ hk
    exact inverse_rotate ha.le (hJb κ hk) (hβb κ hk) (hinv' κ hk) (hβ κ hk).2
      (correctedInv_turn lam (p.J_turn hk))
  · intro κ hk
    have he : J (fun z => κ (swapAxes z)) = (J κ).swap := by
      dsimp [J]
      rw [p.J_swap hk, ← correctedInv_swap]
    exact inverse_swap ha.le (hJb κ hk) (hβb κ hk) (hβb _ hk.swap) he
      (hinv' κ hk) (hβ _ hk.swap).2
  · intro κ κ' t hk hk' hd
    have hJd : (J κ).DistLe (J κ') a (L * t) := by
      have he := correctedInv_difference p.c_pos.le hl
        (p.inverse κ hk).1 (p.inverse κ' hk').1 (p.J_diff hk hk' hd)
      have hh := dist_mono he (min_le_left p.c a₁) le_rfl
      simpa only [J, L, mul_assoc] using hh
    have he := edge_inverse_difference ha.le (hJb κ hk) (hJb κ' hk')
      (hβb κ hk) (hβb κ' hk') (hinv' κ hk) (hβ κ' hk').2 hJd
    simpa only [K, mul_assoc, mul_comm M t, mul_left_comm _ t] using he
  · intro κ hk
    exact (inverse_pair_coercive ha hM (hJb κ hk) (hβb κ hk)
      (hs κ hk) (hzero κ hk) (hβ κ hk).2).2
  · intro κ hk
    have hB := kernel_abs p.c_pos.le (p.lift κ hk).bound
    have hJ₁ := kernel_abs p.c_pos.le (p.inverse κ hk).1
    have hJ₂ := kernel_abs ha.le (hJb κ hk)
    have hβ₂ := kernel_abs ha.le (hβb κ hk)
    have hc := curl_abs
    have he : edgeKer (J κ) =
        edgeKer (p.J κ) + lam • kerMul (edgeKer (p.J κ))
          (kerMul (kerT curlKer) (kerMul curlKer (edgeKer (p.J κ)))) := by
      have he₀ : edgeKer (J κ) = edgeKer (p.J κ) + lam •
          edgeKer (coefMul (p.J κ) (coefMul curlCoef (p.J κ))) := rfl
      rw [he₀, edgeKer_mul, edgeKer_mul, curlCoef_gram,
        kerMul_assoc hc.transpose hc hJ₁]
    exact corrected_preserves_gradient hB hJ₁ hJ₂ hβ₂ ObsTorus.grad_abs hc
      (p.J_left hk) (hinv' κ hk) curl_gradient_zero he

end SigmaModel.ObsIsometry
