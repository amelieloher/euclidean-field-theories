module

public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth

/-!
# Differentiability in the stiffness of the Gaussian reference

The smoothness of the entries on the positive quadrant gives the derivatives
in Proposition 7.1 by restriction to the line with fixed mass.
-/

open Filter
open scoped ContDiff

namespace Phi44.Proofs

private theorem differentiable_stiffness {f : ℝ × ℝ → ℝ} {ν t : ℝ}
    (h : ContDiffOn ℝ ∞ f (Set.Ioi 0 ×ˢ Set.Ioi 0)) (hν : 0 < ν) (ht : 0 < t) :
    DifferentiableAt ℝ (fun ν' => f (ν', t)) ν := by
  have hn : Set.Ioi 0 ×ˢ Set.Ioi (0 : ℝ) ∈ nhds (ν, t) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hν, ht⟩
  have hline : DifferentiableAt ℝ (fun r : ℝ => (r, t)) ν :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  exact ((h.contDiffAt hn).differentiableAt (by simp)).comp ν hline

/-- The precision has an entrywise stiffness derivative at positive parameters. -/
public theorem refPrecision_differentiableAt_stiffness (b m N : ℕ) [NeZero b] [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (x y : TorusSite N) :
    DifferentiableAt ℝ (fun ν' => (refCov b m N ν' t)⁻¹ x y) ν :=
  differentiable_stiffness ((referenceMatricesContDiff b N m).1 x y).2 hν ht

/-- The conditional mean has an entrywise stiffness derivative at positive
parameters, including at the endpoints of the stiffness interval. -/
public theorem condMean_differentiableAt_stiffness (b i m N : ℕ) [NeZero b] [NeZero N]
    (him : i ≤ m) (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N) :
    DifferentiableAt ℝ (fun ν' => condMean b i m N ν' t x y) ν :=
  differentiable_stiffness ((referenceMatricesContDiff b N m).2 i him x y) hν ht

end Phi44.Proofs
