module

public import SigmaModel.Defs.Range.Heat

/-!
# t.range/lower, l.range.bonds, u.range.plane-pair
P2:L6358–6364, L6462–6479.

The uncentred plane representatives are fixed before choosing a period.
The same two tests give the pairing for every allowed shift.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

/-- Lower-test data before deriving the component estimate by Cauchy–Schwarz.
Scalar pairing here is identified with the gradient pairing by a theorem. -/
def RelaxTestPair {R n : ℕ} (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (β z c C : ℝ) (A B : Finset (Site R R))
    (F G : RangeState μ) : Prop :=
  let ξ := rangeLength n β z
  A.Nonempty ∧ B.Nonempty ∧ IsInvariantTest μ A F ∧ IsInvariantTest μ B G ∧
  F ∈ gradGraph μ ∧ G ∈ gradGraph μ ∧ ‖F.fst‖ ≤ 1 ∧ ‖G.fst‖ ≤ 1 ∧
  (∀ x ∈ A, ∀ y ∈ B, c * ξ ≤ siteDist x y) ∧
  (∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, (siteDist x y : ℝ) ≤ C * ξ) ∧
  ‖F.snd‖ ^ 2 + ‖G.snd‖ ^ 2 ≤ C * β / ξ ^ 2 ∧
  ∀ v : ℝ, 0 ≤ v → v ≤ min β (β / ξ ^ 2) →
    c ≤ (relaxScalarPairing v G.fst F.fst).re

/-- Common test representatives and their centred torus lifts, P2:L6363, L6462.
The image sets preserve their distance data on each eligible period. -/
def RelaxCommonTestPair (n : ℕ) (a β z c C : ℝ)
    (F G : LocalFun (Site 0 0) n) : Prop :=
  F.sites.Nonempty ∧ G.sites.Nonempty ∧
  (∀ x ∈ F.sites, ∀ y ∈ G.sites, c * rangeLength n β z ≤ siteDist x y) ∧
  (∀ x ∈ F.sites ∪ G.sites, ∀ y ∈ F.sites ∪ G.sites,
    (siteDist x y : ℝ) ≤ C * rangeLength n β z) ∧
  ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    let μ := torusLaw β R R n
    ∀ [IsProbabilityMeasure μ],
    (∀ x ∈ F.sites ∪ G.sites, ∀ y ∈ F.sites ∪ G.sites,
      siteDist (toTorus R x) (toTorus R y) = siteDist x y) ∧
    ∃ f g : RangeState μ,
      RelaxTestPair μ β z c C (F.sites.image (toTorus R)) (G.sites.image (toTorus R)) f g ∧
      (f.fst =ᵐ[μ] fun q => F.val (q ∘ toTorus R) -
        ∫ η, F.val (η ∘ toTorus R) ∂μ) ∧
      (g.fst =ᵐ[μ] fun q => G.val (q ∘ toTorus R) -
        ∫ η, G.val (η ∘ toTorus R) ∂μ)

end SigmaModel
