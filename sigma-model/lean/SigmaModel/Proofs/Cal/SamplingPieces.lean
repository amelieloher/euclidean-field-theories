module

public import SigmaModel.Statements.Cal.SamplingSteps

/-!
# CalSamplingPieces from its two pieces, P2:L4567, L4596–4604
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Cal

noncomputable section

/-- The samplers of all ordered shapes, from the two pieces. -/
theorem CalSamplingPieces.proof_of (geom : CalPieceGeometry.Stmt) (samp : CalPieceSampler.Stmt) :
    CalSamplingPieces.Stmt := by
  intro n hn
  obtain ⟨aMin, ha, geom⟩ := geom n hn
  refine ⟨aMin, ha, fun a₂ ha₂ => ?_⟩
  obtain ⟨K₀, hK₀, geom⟩ := geom a₂ ha₂
  refine ⟨K₀, hK₀, fun K hK cut => ?_⟩
  obtain ⟨cK, hc, geom⟩ := geom K hK cut
  classical
  let Shape := fun a b : ℕ => K ≤ a ∧ a ≤ 2*K ∧ (b = 0 ∨ K ≤ b ∧ b ≤ 2*K)
  have key : ∀ a b : ℕ, Shape a b →
      ∃ f : Config (Cal.boundary a b) n × unitInterval → Config (Box a b) n,
        Measurable f ∧ ∀ v : Config (Cal.boundary a b) n, boundaryAdmissible K v →
          ((volume : Measure unitInterval).map fun u => f (v,u)) = pieceLaw K a₂ cut v ∧
          ∀ u, (∀ x : Cal.boundary a b, f (v,u) x.val = v x) ∧
            0 < pieceWeight K a₂ cut (f (v,u)) := by
    intro a b h
    obtain ⟨hZ, g, hg, hpos⟩ := geom a b h.1 h.2.1 h.2.2
    obtain ⟨f, hf, h'⟩ := samp n hn a b K a₂ cut g hg
    exact ⟨f, hf, fun v hv => h' v hv (hc.trans_le (hZ v hv).1) (hpos v hv)⟩
  have e : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let S : Samplers n := ⟨fun a b =>
    if h : Shape a b then Classical.choose (key a b h) else fun _ _ => e⟩
  refine ⟨cK, hc, S, fun a b h1 h2 h3 => ?_⟩
  have h : Shape a b := ⟨h1, h2, h3⟩
  have hS : S.sample a b = Classical.choose (key a b h) := dite_eq_left h
  obtain ⟨hf, hp⟩ := Classical.choose_spec (key a b h)
  rw [hS]
  refine ⟨hf, fun v hv => ?_⟩
  have hZ := (geom a b h1 h2 h3).1 v hv
  exact ⟨hZ.1, hZ.2, (hp v hv).1, (hp v hv).2⟩

end
end SigmaModel
