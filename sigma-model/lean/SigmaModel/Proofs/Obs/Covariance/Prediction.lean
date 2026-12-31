module

public import SigmaModel.Proofs.Obs.Covariance.PredictionRows
public import SigmaModel.Proofs.Obs.Covariance.Affine

/-! Prediction (L795–L798, L849–L867, L6670 and L6697). -/

public section

open scoped Matrix

namespace SigmaModel

open FreeStep ObsPrediction

theorem Prediction.proof : Prediction.Stmt := by
  intro A F
  obtain ⟨c,B,hc,hB,hbound⟩ := prediction_kernel_bound A
  obtain ⟨N₁,hN₁⟩ := principal_approximation F
  obtain ⟨N₂,hN₂⟩ := nonprincipal_alias_bound F
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt (1 / F.rate)
  refine ⟨c,B,max (max N₁ N₂) N₃,hc,hB,?_⟩
  intro g hg hℓ κ C hκ hC
  have h1 := (le_max_left N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hℓ)
  have h2 := (le_max_right N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hℓ)
  have hside : 1 / F.rate ≤ (g.side : ℝ) :=
    hN₃.le.trans (by exact_mod_cast (le_max_right (max N₁ N₂) N₃).trans hℓ)
  obtain ⟨D,hD,h0⟩ := digits_containing_zero g.matᵀ
    (by rw [Matrix.det_transpose]; exact grid_det_ne hg.lawful)
  have H : AliasSetup A F g κ D :=
    ⟨hg,hκ,hD,h0,hside,hN₂ g hg.lawful h2 κ hκ D hD h0,
      hN₁ g hg.lawful h1 κ hκ⟩
  exact ⟨hbound H hC, prediction_affine H hC⟩

end SigmaModel
