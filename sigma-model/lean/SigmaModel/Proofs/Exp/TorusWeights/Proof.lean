module

public import SigmaModel.Proofs.Exp.TorusWeights.Integral
public import SigmaModel.Proofs.Exp.TorusWeights.Scale
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep

/-! TorusSelectionIntegral and TorusWeights (paper L1505, L1752, L2112). -/

public section

open scoped Classical Matrix

namespace SigmaModel

open Bg.Polymer TorusWeightsProof

/-- The integral of a small selection agrees with the corresponding plane integral. -/
theorem TorusSelectionIntegral.proof : TorusSelectionIntegral.Stmt := by
  intro n Cl hn hCl
  obtain ⟨P₀, hLarge⟩ := LargeStep.proof n 0 Cl hn
  refine ⟨0, 2, P₀, fun L hL σ a => ?_⟩
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ => ?_⟩⟩
  let K : ℝ := max 1000 (max (5 * (L : ℝ) + 1) Cl.R)
  have hK : 1000 ≤ K := le_max_left _ _
  have hKL : 5 * (L : ℝ) + 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKR : Cl.R ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK₁ : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 1000).trans hK
  refine ⟨K, hK₁, fun Pcut hPcut => ?_⟩
  obtain ⟨H₀, hLarge⟩ := hLarge Pcut hPcut L hL K hK₁
  refine ⟨H₀, fun H hH k hk D hD 𝕜 _ G G' _ _ X r δ κ hXD hX => ?_⟩
  subst D
  have hLrg := hLarge H hH σ a W Kc k hk X.toStepData hD
  have hd := integration_data hCl hD hLrg hK hKL hKR
  have hside := side_ge hL hD
  have hg : X.g.IsLawful := by
    obtain ⟨ε, κ₀, C₀, he, hker, hsym⟩ := hD.kernels
    exact hker.grid.lawful
  intro Y w₀ hY hFold f C hs hc V
  have hr := region_lift hLrg hK hg hside hX hFold hs hc
  exact hr.selection_weight_eq hd hY hX hs hside (by omega) V

/-- Geometry and the integral of a small selection on the torus and the plane. -/
theorem TorusWeights.proof : TorusWeights.Stmt :=
  torusWeights TorusSelectionGeometry.proof TorusSelectionIntegral.proof

end SigmaModel
