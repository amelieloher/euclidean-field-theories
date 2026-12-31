module

public import SigmaModel.Proofs.Stiff.Inverse.WallTransfer
public import SigmaModel.Proofs.Stiff.Inverse.Pair
public import SigmaModel.Proofs.Stiff.Inverse.Range
public import SigmaModel.Proofs.Stiff.Inverse.Weights

/-!
# ConditionalInverse: the same coupling controls all coordinate moments
P2:L2570–2573.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

/-- On one stationary coupling the coordinate difference has every finite moment allowed
in the statement. The prefactor is a uniform row-mass bound for the scaled Green kernel. -/
theorem coordinate_coupling {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {m : ℕ} (hg : g.Legal) (hb : 0 < D.b)
    {c a B r : ℝ} (hc : 0 < c) (ha : 0 < a) (hB : 0 ≤ B)
    (hE : Stiff.IsFrame (D.pred V) E)
    (hW : EuclidPotential (D.W V E) (c/(g.L : ℝ)^2))
    (hM : EuclidPotential (D.WM V E m) (c/(g.L : ℝ)^2))
    (hR : ConditionalRange a B (D.W V E))
    (A κ : ℝ≥0 → ℝ) (hA : ∀ p, 0 ≤ A p)
    (hwall : ∀ p : ℝ≥0, 2 ≤ p →
      WallJetMoments D V E m p (A p * Real.exp (-κ p * D.b)) r) :
    ∃ P : GibbsPair D.b (D.W V E) (D.WM V E m),
    ∀ (p : ℝ≥0), 2 ≤ p → ∀ x,
      let S₀ := (2/(c/(g.L : ℝ)^2)) * DriftHighPrediction.latticeExpSum (euclidRate c a B/g.L)
      let f := fun z => euclidSite (z.2-z.1) x
      MemLp f (p : ℝ≥0∞) P.measure ∧
        euclidLp P.measure p f ≤ (S₀ * (d : ℝ) * A p) * Real.exp (-κ p * D.b) := by
  let _ := CompactMinimumTools.siteMetric g.fine
  have hL : 0 < g.L := lt_of_lt_of_le (by decide : 0 < 2) hg.2.1
  obtain ⟨H, hH⟩ := range_graph ha hL hB hR
  obtain ⟨P⟩ := gibbsPair_exists hb hW hM
  refine ⟨P, fun p hp x => ?_⟩
  let S₀ := (2/(c/(g.L : ℝ)^2)) * DriftHighPrediction.latticeExpSum (euclidRate c a B/g.L)
  have hFp := hwall p hp
  obtain ⟨hm, hle⟩ := P.coordinate_bound hb hW hM hH
    (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (hA p) (Real.exp_nonneg _)))
    (kernel_exp_sum hg ha hc hB) p hp
    (fun y => (wall_force_moment ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp) hE hFp y).2) x
  refine ⟨hm, hle.trans_eq ?_⟩
  change S₀ * ((d : ℝ) * (A p * Real.exp (-κ p * D.b))) =
    (S₀ * (d : ℝ) * A p) * Real.exp (-κ p * D.b)
  ring

end SigmaModel.ConditionalInverse
