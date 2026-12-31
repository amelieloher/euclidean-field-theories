module

public import SigmaModel.Proofs.Exp.ResidualTerms.Literal
public import SigmaModel.Proofs.Exp.ResidualTerms.Readout
public import SigmaModel.Proofs.Exp.ResidualTerms.PrimitiveBudget

/-!
# Reading the total residual from the matrix budgets (L1616–L1628)

The scalar terms are read at the diagonal, the endpoint terms at a row sum.
Finite row sums commute with the locally absolutely convergent insertion series.
-/

public section

namespace SigmaModel.ResidualWalks

open Filter
open scoped Topology Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem jetMass_eventuallyEq (q : ℝ) (r : ℕ) (z : E) {f g : E → Finset I → ℝ}
    (h : ∀ᶠ v in 𝓝 z, ∀ R, f v R = g v R) : jetMass q r z f = jetMass q r z g := by
  unfold jetMass
  apply Finset.sum_congr rfl
  intro P _
  congr 1
  have he : (fun v => coefficient (f v) P) =ᶠ[𝓝 z] (fun v => coefficient (g v) P) :=
    h.mono fun v hv => congrArg (fun w => coefficient w P) (funext hv)
  unfold Bg.jetNorm Bg.jetNormOver
  apply Finset.sum_congr rfl
  intro k _
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]

private theorem endpoint_jet_mass (q : ℝ) (hq : 0 ≤ q) (r : ℕ) (z : E)
    (b B₁ B₂ : ℝ) (H A C : Finset I → Matrix J J ℝ)
    (T : E → J → Sph n) (ξ : E → J → Amb n) (i : J)
    (hDirect : JetRowBound q r z (fun v R => directEntry (H R - A R) (ξ v)) B₁)
    (hTangent : JetRowBound q r z (fun v R i j =>
      ∑' k : ℕ, tangentDifference (H R) (A R) (C R) (T v) (ξ v) k i j) B₂)
    (hs : ∀ᶠ v in 𝓝 z, ∀ R i j, Summable fun k : ℕ =>
      tangentDifference (H R) (A R) (C R) (T v) (ξ v) k i j) :
    (∀ R, ContDiffAt ℝ r (fun v => residualEndpoint b (H R) (A R) (C R) (T v) (ξ v) i) z) ∧
    jetMass q r z (fun v R => residualEndpoint b (H R) (A R) (C R) (T v) (ξ v) i) ≤
      |b / 2| * (B₁ + B₂) := by
  let f (v : E) (R : Finset I) := ∑ j, directEntry (H R - A R) (ξ v) i j
  let g (v : E) (R : Finset I) := ∑ j, ∑' k : ℕ,
    tangentDifference (H R) (A R) (C R) (T v) (ξ v) k i j
  have hf (R : Finset I) : ContDiffAt ℝ r (fun v => f v R) z :=
    ContDiffAt.sum fun j _ => hDirect.1 R i j
  have hg (R : Finset I) : ContDiffAt ℝ r (fun v => g v R) z :=
    ContDiffAt.sum fun j _ => hTangent.1 R i j
  have hEq : ∀ᶠ v in 𝓝 z, ∀ R,
      residualEndpoint b (H R) (A R) (C R) (T v) (ξ v) i = b / 2 * f v R - b / 2 * g v R :=
    hs.mono fun v hv R => by
      unfold residualEndpoint f g
      rw [Summable.tsum_finsetSum fun j _ => hv R i j]
  have hSmooth (R : Finset I) :
      ContDiffAt ℝ r (fun v => b / 2 * f v R - b / 2 * g v R) z :=
    (contDiffAt_const.mul (hf R)).sub (contDiffAt_const.mul (hg R))
  refine ⟨fun R => (hSmooth R).congr_of_eventuallyEq (hEq.mono fun v hv => hv R), ?_⟩
  rw [jetMass_eventuallyEq q r z hEq]
  refine (jetMass_sub q hq r z _ _ (fun R => contDiffAt_const.mul (hf R))
    (fun R => contDiffAt_const.mul (hg R))).trans ?_
  rw [jetMass_smul q (b / 2) r z f hf, jetMass_smul q (b / 2) r z g hg, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (hDirect.rowSum hq i) (hTangent.rowSum hq i))
    (abs_nonneg _)

theorem residual_jet_mass (q : ℝ) (hq : 0 ≤ q) (r : ℕ) (z : E)
    (b S₀ S₁ D₀ D₁ : ℝ) (C U : ℝ → Finset I → Matrix J J ℝ)
    (H A : Finset I → Matrix J J ℝ) (T : E → J → Sph n) (ξ μ : E → J → Amb n)
    (hScalar : RowBound q (fun R i j => (∑' k : ℕ, scalar0 (fun v => U v R) k i j) +
      ∑' k : ℕ, ∫ v in Set.Ioi (0 : ℝ), scalar1 (fun v => C v R) (fun v => U v R) v k i j) S₀)
    (hTrace : JetRowBound q r z (fun v R i j => ∑' k : ℕ,
      traceDifference (H R) (A R) (C 0 R) (T v) k i j) S₁)
    (hDirectξ : JetRowBound q r z (fun v R => directEntry (H R - A R) (ξ v)) D₀)
    (hDirectμ : JetRowBound q r z (fun v R => directEntry (H R - A R) (μ v)) D₀)
    (hTangentξ : JetRowBound q r z (fun v R i j => ∑' k : ℕ,
      tangentDifference (H R) (A R) (C 0 R) (T v) (ξ v) k i j) D₁)
    (hTangentμ : JetRowBound q r z (fun v R i j => ∑' k : ℕ,
      tangentDifference (H R) (A R) (C 0 R) (T v) (μ v) k i j) D₁)
    (hsξ : ∀ᶠ v in 𝓝 z, ∀ R i j, Summable fun k : ℕ =>
      tangentDifference (H R) (A R) (C 0 R) (T v) (ξ v) k i j)
    (hsμ : ∀ᶠ v in 𝓝 z, ∀ R i j, Summable fun k : ℕ =>
      tangentDifference (H R) (A R) (C 0 R) (T v) (μ v) k i j)
    (i : J) :
    (∀ R, ContDiffAt ℝ r (fun v => residualAt b (fun w => C w R) (fun w => U w R)
      (H R) (A R) (T v) (ξ v) (μ v) i) z) ∧
    jetMass q r z (fun v R => residualAt b (fun w => C w R) (fun w => U w R)
      (H R) (A R) (T v) (ξ v) (μ v) i) ≤
      |((n : ℝ) - 1) / 2| * S₀ + S₁ + 2 * (|b / 2| * (D₀ + D₁)) := by
  let f₀ (_ : E) (R : Finset I) := (∑' k : ℕ, scalar0 (fun v => U v R) k i i) +
    ∑' k : ℕ, ∫ v in Set.Ioi (0 : ℝ), scalar1 (fun v => C v R) (fun v => U v R) v k i i
  let f₁ (v : E) (R : Finset I) := ∑' k : ℕ, traceDifference (H R) (A R) (C 0 R) (T v) k i i
  let fξ (v : E) (R : Finset I) := residualEndpoint b (H R) (A R) (C 0 R) (T v) (ξ v) i
  let fμ (v : E) (R : Finset I) := residualEndpoint b (H R) (A R) (C 0 R) (T v) (μ v) i
  have hf₀ (R : Finset I) : ContDiffAt ℝ r (fun v => f₀ v R) z := contDiffAt_const
  have hf₁ (R : Finset I) : ContDiffAt ℝ r (fun v => f₁ v R) z := hTrace.1 R i i
  obtain ⟨hfξ, hξ⟩ := endpoint_jet_mass q hq r z b D₀ D₁ H A (C 0) T ξ i hDirectξ hTangentξ hsξ
  obtain ⟨hfμ, hμ⟩ := endpoint_jet_mass q hq r z b D₀ D₁ H A (C 0) T μ i hDirectμ hTangentμ hsμ
  have h₀ : jetMass q r z f₀ ≤ S₀ := (hScalar.toJet r z).diagonal hq i
  have h₁ : jetMass q r z f₁ ≤ S₁ := hTrace.diagonal hq i
  let d := ((n : ℝ) - 1) / 2
  have hSmooth (R : Finset I) :
      ContDiffAt ℝ r (fun v => d * f₀ v R + f₁ v R) z :=
    (contDiffAt_const.mul (hf₀ R)).add (hf₁ R)
  refine ⟨fun R => (hSmooth R).add ((hfξ R).sub (hfμ R)), ?_⟩
  change jetMass q r z (fun v R => d * f₀ v R + f₁ v R + (fξ v R - fμ v R)) ≤ _
  refine (jetMass_add q hq r z _ _ hSmooth (fun R => (hfξ R).sub (hfμ R))).trans ?_
  have hleft := jetMass_add q hq r z (fun v R => d * f₀ v R) f₁
    (fun R => contDiffAt_const.mul (hf₀ R)) hf₁
  rw [jetMass_smul q d r z f₀ hf₀] at hleft
  have hright := (jetMass_sub q hq r z fξ fμ hfξ hfμ).trans (add_le_add hξ hμ)
  exact (add_le_add (hleft.trans (add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)) h₁))
    hright).trans_eq (by dsimp [d]; ring)

end SigmaModel.ResidualWalks
