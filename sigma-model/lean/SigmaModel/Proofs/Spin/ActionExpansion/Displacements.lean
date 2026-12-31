module

public import SigmaModel.Defs.Spin.Action
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Finite polynomial displacements for SpinActionExpansion

The cutoff in L3254–L3260 gives a finite sum over the polynomial templates
whose incidence weights are used at L3477.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

open LocSiteSums ObsTorus

private def cutOffsets (σ : ℝ) : Finset (Site 0 0) :=
  (spinWindow 0 ⌈σ ^ 5⌉₊).image toPlane

/-- A finite domain containing the displacements surviving the action cutoff. -/
def cutTemplates (σ : ℝ) (h : ℕ) : Finset (Fin h → Site 0 0 × Site 0 0) :=
  Fintype.piFinset fun _ => cutOffsets σ ×ˢ cutOffsets σ

private theorem mem_cutOffsets {σ : ℝ} (x : Site 0 0)
    (hx : euclNorm (toLattice x) ≤ σ ^ 5) : x ∈ cutOffsets σ := by
  refine Finset.mem_image.mpr ⟨toLattice x, ?_, by cases x; rfl⟩
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]
  intro i
  have ha := (coord_abs_le (toLattice x) i).trans (hx.trans (Nat.le_ceil _))
  have hia : |toLattice x i| ≤ (⌈σ ^ 5⌉₊ : ℤ) := by exact_mod_cast ha
  exact abs_le.mp hia

theorem mem_cutTemplates {σ : ℝ} {h : ℕ} {r : Fin h → Site 0 0 × Site 0 0}
    (hr : (∑ j, (euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2))) ≤ σ ^ 5) :
    r ∈ cutTemplates σ h := by
  simp only [cutTemplates, Fintype.mem_piFinset, Finset.mem_product]
  intro j
  have hj : euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2) ≤ σ ^ 5 :=
    (Finset.single_le_sum
      (f := fun i => euclNorm (toLattice (r i).1) + euclNorm (toLattice (r i).2))
      (fun i _ => add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)) (Finset.mem_univ j)).trans hr
  exact ⟨mem_cutOffsets _ ((le_add_of_nonneg_right (euclNorm_nonneg _)).trans hj),
    mem_cutOffsets _ ((le_add_of_nonneg_left (euclNorm_nonneg _)).trans hj)⟩

theorem tsum_cutTemplates {σ : ℝ} {h : ℕ} (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) :
    (∑' r, if (∑ j, (euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2))) ≤ σ ^ 5 then
      a r else 0) =
      ∑ r ∈ cutTemplates σ h,
        if (∑ j, (euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2))) ≤ σ ^ 5 then
          a r else 0 := by
  apply tsum_eq_sum
  intro r hr
  exact ite_eq_right (fun h => hr (mem_cutTemplates h))

end

end SigmaModel.SpinActionExpansion


