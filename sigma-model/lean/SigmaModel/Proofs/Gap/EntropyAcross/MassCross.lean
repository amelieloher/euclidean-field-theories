module

public import SigmaModel.Proofs.Gap.DirectInfluence.Influence
public import SigmaModel.Proofs.Gap.Annulus.Mass

/-!
# The direct influence as a comparison of exterior masses (P2:L5971)

For two arrays which agree off `O` the conditional weights on `I` given all other sites differ
at most by the factor `exp (interaction C c I O)`. This is GapDirectInfluence written without
quotients. Used by GapEntropyAcross.
-/

public section

open MeasureTheory

namespace SigmaModel.GapEntropyAcross

open Gap

/-- `p(x_I | x_{Iᶜ}) ≤ exp Δ · p(y_I | y_{Iᶜ})` cross-multiplied, for `x = y` off `O`. -/
theorem weight_mul_mass_le {X : Type} [MeasurableSpace X]
    (v : VertexLaw X) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hinc : v.increments C c)
    (I O : v.Sites) (hIO : Disjoint I O) (x y : v.Array) (hxy : ∀ i ∉ O, x i = y i) :
    Real.exp (-v.energy x) * v.mass (Finset.univ \ I) y ≤
      Real.exp (interaction C c I O) *
        (Real.exp (-v.energy y) * v.mass (Finset.univ \ I) x) := by
  have h : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  obtain ⟨lo, hi, hlo, hmass⟩ := h.mass_bounds
  have hpos : ∀ z : v.Array, 0 < v.mass (Finset.univ \ I) z := fun z =>
    hlo.trans_le (hmass _ z).1
  have hcd : ∀ z : v.Array, v.conditionalDensity I (Finset.univ \ I) z =
      Real.exp (-v.energy z) / v.mass (Finset.univ \ I) z := by
    intro z
    unfold VertexLaw.conditionalDensity
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ I), GapAnnulus.mass_univ]
  have hle := (abs_le.mp (GapDirectInfluence.proof X v C c hC hc hinc I O I hIO subset_rfl
    x y hxy)).2
  rw [hcd, hcd] at hle
  have hx := div_pos (Real.exp_pos (-v.energy x)) (hpos x)
  have hy := div_pos (Real.exp_pos (-v.energy y)) (hpos y)
  have h2 := (Real.log_le_iff_le_exp (div_pos hx hy)).mp hle
  rw [div_le_iff₀ hy, ← mul_div_assoc, div_le_iff₀ (hpos x), div_mul_eq_mul_div,
    le_div_iff₀ (hpos y), mul_assoc] at h2
  exact h2

end SigmaModel.GapEntropyAcross
