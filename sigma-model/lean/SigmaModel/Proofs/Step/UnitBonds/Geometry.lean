module

public import SigmaModel.Defs.Exp.Place
import SigmaModel.Proofs.Exp.ReferenceWindows.Geometry
import SigmaModel.Proofs.Exp.BondTerms.CoarseGeometry

/-! Unit bonds of widened supports (RawUnitBonds, L1471, L2097–L2106). -/

public section

namespace SigmaModel

open Classical

/-- Every generating centre of a wide set retains all four incident unit bonds
as soon as the radius is at least one. -/
theorem wide_unitBonds {G : Type} [AddCommGroup G] (T : Periods G)
    (g : StepGrid) (M : ℕ) (t : ℝ) (P : Finset G) {Y : G}
    (hY : Y ∈ P) (hr : 1 ≤ t * M / g.side + 3) (μ : Fin 2) :
    (Y, μ) ∈ T.bondsIn (wide g T M t P) ∧
      (Y - T.step μ, μ) ∈ T.bondsIn (wide g T M t P) := by
  have hmem (z : Lattice) (hz : euclNorm z ≤ 1) :
      Y + T.proj z ∈ wide g T M t P := by
    refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr ⟨T.lift Y + z, ?_, ?_⟩⟩
    · apply (ExpReferenceWindows.mem_planeBall ..).mpr
      rw [add_sub_cancel_left]
      exact hz.trans hr
    · rw [map_add, T.proj_lift]
  have h₀ : Y ∈ wide g T M t P := by
    simpa using hmem 0 (by norm_num [euclNorm])
  have hplus : Y + T.step μ ∈ wide g T M t P :=
    hmem (unitStep μ) (BondTerms.norm_unit μ).le
  have hminus : Y - T.step μ ∈ wide g T M t P := by
    simpa [Periods.step, sub_eq_add_neg] using
      hmem (-unitStep μ) (by rw [ObsTorus.euclNorm_neg, BondTerms.norm_unit])
  have hb (e : EdgeOf G) (ha : e.1 ∈ wide g T M t P)
      (ht : T.tip e ∈ wide g T M t P) : e ∈ T.bondsIn (wide g T M t P) := by
    unfold Periods.bondsIn
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ht⟩
  exact ⟨hb (Y, μ) h₀ hplus, hb (Y - T.step μ, μ) hminus
    (by simpa [Periods.tip] using h₀)⟩

end SigmaModel

