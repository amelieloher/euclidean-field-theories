module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Proofs.Ends.Weights.Compare
public import SigmaModel.Proofs.Ends.Geometry

/-!
# Families of windows which stay near their centres (P2:L5759–5764)

A family of sets indexed by the sites of a torus, each within distance `r` of its index, has
diameter at most `2r` and multiplicity at most `(2r+1)^2`, uniformly in the period.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.TiltAnchorWindows

theorem bounds_of_near {R r : ℕ} [NeZero R] (B : Site R R → Finset (Site R R))
    (h : ∀ x, ∀ y ∈ B x, siteDist y x ≤ r) :
    (∀ x, Hist.setDiameter (B x) ≤ 2 * r) ∧
      ∀ y, (Finset.univ.filter fun x => y ∈ B x).card ≤ (2 * r + 1) ^ 2 := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine Finset.sup_le fun a ha => Finset.sup_le fun b hb => ?_
    have h1 := h x a ha
    have h2 := h x b hb
    have h3 := Bg.PathGeometry.dist_triangle a x b
    rw [Bg.PathGeometry.dist_comm x b] at h3
    omega
  · refine (Finset.card_le_card (t := ball y r) fun x hx => ?_).trans
      (CompactReplacementWeights.card_ball_le y r)
    exact CompactReplacementWeights.mem_ball_of_dist (h x y (Finset.mem_filter.mp hx).2)

end SigmaModel.TiltAnchorWindows
