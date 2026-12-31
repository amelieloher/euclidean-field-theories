module

public import SigmaModel.Defs.Tilt.Rectangles
public import SigmaModel.Statements.Tilt.Moments
public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Statements.Tilt.Rectangles

/-!
# u.tilt.rectangle, u.tilt.rectmom, P2:L5303–5353
Localize the conditional tests on the trimmed rectangles. The inner limit
takes h,beta large at fixed k,b. The high moment estimate is spatially
averaged and is uniform over the fixed exterior assignments.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel

/-- The common output test varies little when the exterior vertices are
replaced, P2:L5310–5312. The all-point conditional law is literal. -/
def TiltRectangleLocalization.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ j k : ℕ, j < k →
    ∀ A : Finset (Site 0 0), A.Nonempty → ∀ u : (n : ℕ) → A × Fin n → ℝ,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Cal.Reference D true, E.Valid r → PointwiseOutputSupport E r →
    ∀ (hk : k ≤ s.J) (hj : j ≤ s.J), let ik := Cal.levelAt s k hk
    ∀ [NeZero (s.sideAt true ik / s.mesh)],
    ∀ (o : s.LevelSite true (Fin.last s.J)) (h b : ℕ), 64 ≤ b → b ≤ h →
      2*h ≤ s.sideAt true s.J →
      ∀ i : Tile h b, ∀ x ∈ trimmed o i 2,
        let Y := vertexTest E ik j hj A (u s.n) x
        let Yloc := localTest E r ik (vertexRectangle hs ik o i) Y
        Measurable Y ∧ Measurable Yloc ∧
          ∀ w, |Y w - Yloc w| ≤ C * Real.exp (-c * Real.sqrt b)

/-- Conditional rectangle moments, P2:L5335–5340. All three bounds have
the prescribed order of the errors (P2:L5328). Fixed completions of the
other rectangles may vary arbitrarily, including at null exteriors. -/
def TiltRectangleMoments.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ m : ℕ, 0 < m →
      (∀ a < m, DegreeMoments r H a) →
    ∀ j : ℕ, ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ u : (n : ℕ) → A × Fin n → ℝ, AdmissibleProfile (u r.n) →
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
    ∃ k₀ : ℕ, j < k₀ ∧ ∀ k ≥ k₀,
    ∃ b₀ : ℕ, 64 ≤ b₀ ∧ ∀ b ≥ b₀,
      UniformTilts r H k fun s hs _ E hk T o h =>
        ∀ hj : j ≤ s.J, 64 ≤ b → b ≤ h →
        let ik := Cal.levelAt s k hk
        ∀ [NeZero (s.sideAt true ik / s.mesh)],
        let ρT := (E.T0 T).map (Cal.Run.ωApp ik)
        let R := fun i : Tile h b => vertexRectangle hs ik o i
        let W := Finset.univ \ Finset.univ.biUnion R
        let norm := (Fintype.card (Tile h b) : ℝ) * ((b-4*collar b : ℕ) : ℝ)^2
        let Z := runTest hs j hj A (u s.n)
        ∀ fixed : Cal.VArray s true ik,
        let π := fun i w => vertexGiven E r ik (Finset.univ \ R i) (probPatch W w fixed)
        let Y := fun i x => localTest E r ik (R i) (vertexTest E ik j hj A (u s.n) x)
        let ma := fun x a => ∫ z, Z x z ^ a ∂E.P
        let mt := fun x a => ∫ z, Z x z ^ a ∂E.T0 T
        let ra := fun i x a w => ∫ ω, Y i x ω ^ a ∂π i w
        (∀ i x a, Measurable (ra i x a)) ∧
        (∀ w, ∀ a : ℕ, 1 ≤ a → a < m →
          (∑ i : Tile h b, ∑ x ∈ trimmed o i 2, |ra i x a w - ma x a|) / norm ≤ δ) ∧
        (∀ w, (∑ i : Tile h b, ∑ x ∈ trimmed o i 2, ra i x (2*m+2) w) / norm ≤ C+δ) ∧
        (∑ i : Tile h b, ∑ x ∈ trimmed o i 2,
          |(∫ w, ra i x m w ∂ρT) - mt x m|) / norm ≤ δ

end SigmaModel
