module

public import SigmaModel.Proofs.Drift.OneStep.PlaneLimit

/-!
# Weighted limits on unit tensor arguments

L2414–L2420. The entry norm requires convergence only on the
unit external arguments. The eventual equality of the finite
and plane diameters preserves the weighted estimate.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

theorem plane_tensor_bound_unit_limit {d m : ℕ} {h : ℝ} {B : ℝ≥0∞}
    {T : DriftTensor d Lattice m}
    (T₀ : (s : ℕ) → DriftTensor d (Site (s+3) (s+3)) m)
    (hLim : ∀ I w, (∀ i, ‖w i‖ ≤ 1) →
      Tendsto (fun s => T₀ s ((squarePeriods s).proj ∘ I) w) atTop (𝓝 (T I w)))
    (hSquare : ∀ s, driftTensorNorm (squarePeriods s).dist h (T₀ s) ≤ B) :
    driftTensorNorm (fun x y => euclNorm (y-x)) h T ≤ B := by
  by_cases hB : B = ∞
  · exact hB ▸ le_top
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  rw [← ENNReal.ofReal_toReal hB]
  apply ENNReal.ofReal_le_ofReal
  let D := ⨆ (i : Fin m) (j : Fin m), euclNorm (I j-I i)
  have hDist : ∀ᶠ s : ℕ in atTop,
      (⨆ (i : Fin m) (j : Fin m), (squarePeriods s).dist
        ((squarePeriods s).proj (I i)) ((squarePeriods s).proj (I j))) = D := by
    have he : ∀ᶠ s : ℕ in atTop, ∀ i j : Fin m, (squarePeriods s).dist
        ((squarePeriods s).proj (I i)) ((squarePeriods s).proj (I j)) =
          euclNorm (I j-I i) := by
      simpa only [Filter.eventually_all] using fun i j => square_dist_eventually_eq (I i) (I j)
    filter_upwards [he] with s hs
    simp only [hs,D]
  refine le_of_tendsto (((hLim I w hw).abs).const_mul (Real.exp (h*D))) ?_
  filter_upwards [hDist] with s hs
  have he : ENNReal.ofReal (Real.exp (h*D) * |T₀ s ((squarePeriods s).proj ∘ I) w|) ≤
      driftTensorNorm (squarePeriods s).dist h (T₀ s) := by
    rw [← hs]
    exact le_iSup_of_le ((squarePeriods s).proj ∘ I) (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    ((he.trans (hSquare s)).trans_eq (ENNReal.ofReal_toReal hB).symm)

end SigmaModel.DriftMapOneStepBounds
