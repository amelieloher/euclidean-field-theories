module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetMatrix
public import SigmaModel.Proofs.Exp.ResidualTerms.PowersetTransport

/-!
# Reading the support coefficient of a row or diagonal contraction (L1621–L1628)

The coefficient norm pays for every block in the raw set. A final sum over the
fine starting sites costs only their cardinality.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coefficient_jet_le (q : ℝ) (hq : 0 < q) (r : ℕ) (z : E)
    (f : E → Finset I → ℝ) (P : Finset I) (B : ℝ) (hB : jetMass q r z f ≤ B) :
    Bg.jetNorm r (fun v => coefficient (f v) P) z ≤ B * q⁻¹ ^ P.card := by
  have h : q ^ P.card * Bg.jetNorm r (fun v => coefficient (f v) P) z ≤ jetMass q r z f :=
    Finset.single_le_sum
      (f := fun P => q ^ P.card * Bg.jetNorm r (fun v => coefficient (f v) P) z)
      (fun P _ => mul_nonneg (by positivity) (Bg.JetNormNonneg.proof r _ z)) (Finset.mem_univ P)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using h.trans hB

/-- At a fixed starting site, the diagonal is bounded by the full row budget. -/
theorem JetRowBound.diagonal {q B : ℝ} {r : ℕ} {z : E}
    {F : E → Finset I → Matrix J J ℝ} (hq : 0 ≤ q)
    (hF : JetRowBound q r z F B) (x : J) :
    jetMass q r z (fun v R => F v R x x) ≤ B :=
  (Finset.single_le_sum (f := fun y => jetMass q r z (fun v R => F v R x y))
    (fun _ _ => jetMass_nonneg q hq r z _) (Finset.mem_univ x)).trans (hF.2 x)

/-- At a fixed starting site, the tangent row sum keeps the row budget. -/
theorem JetRowBound.rowSum {q B : ℝ} {r : ℕ} {z : E}
    {F : E → Finset I → Matrix J J ℝ} (hq : 0 ≤ q)
    (hF : JetRowBound q r z F B) (x : J) :
    jetMass q r z (fun v R => ∑ y, F v R x y) ≤ B :=
  (jetMass_sum q hq r z _ _ (fun y _ R => hF.1 R x y)).trans (hF.2 x)

omit [Fintype J] in
theorem starting_site_sum {q B : ℝ} {r : ℕ} {z : E}
    (hq : 0 ≤ q) (S : Finset J) (f : J → E → Finset I → ℝ)
    (hf : ∀ x ∈ S, ∀ R, ContDiffAt ℝ r (fun v => f x v R) z)
    (hB : ∀ x ∈ S, jetMass q r z (f x) ≤ B) :
    jetMass q r z (fun v R => ∑ x ∈ S, f x v R) ≤ S.card * B := by
  refine (jetMass_sum q hq r z S f hf).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hB

end SigmaModel.ResidualWalks
