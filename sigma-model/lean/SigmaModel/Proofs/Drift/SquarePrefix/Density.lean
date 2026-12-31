module

public import SigmaModel.Proofs.Model.Level.LevelDensitySmooth

/-! Integrability of the literal level density of L327–332 and L773, for SquarePrefix. -/

public section

open MeasureTheory

namespace SigmaModel.SquarePrefix

/-- Smoothness of the density implies integrability on the compact spin space. -/
theorem obsIter_gibbs_integrable {n L w : ℕ} [NeZero L] [NeZero w]
    (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ) (hL : 8 ≤ L)
    {β : ℝ} (hβ : 0 < β) (hw : 3 ≤ w) (j : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i < j, 0 < b i) :
    Integrable (obsIter φ L w j b (fun q => Real.exp (-torusEnergy (n := n) β q)))
      (productUnif (Site w w) n) := by
  obtain ⟨F, hF, hEq⟩ := LevelDensitySmooth.proof n hn φ hφ L hL β hβ w hw j b hb
  let embed (q : Config (Site w w) n) : Site w w → Amb n := fun x => q x
  have he : Continuous embed :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hf : (fun q => F (embed q)) =
      obsIter φ L w j b (fun q => Real.exp (-torusEnergy β q)) :=
    funext fun q => (hEq q).2
  rw [← hf]
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure (productUnif (Site w w) n) := by
    unfold productUnif
    infer_instance
  exact (hF.continuous.comp he).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end SigmaModel.SquarePrefix
