module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.Foundations.FerroContinuity.Variance
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Infrared.Threshold
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Threshold.Isolated

/-!
# The critical mass is a real number (Proposition 5.10(i))

Paper `paper/phi44eps.tex`, lines 1105 and 1115–1117. If `χ(λ) < ∞`, then `χ(λ') < ∞` for all `λ' > λ`, and Lemma 5.9(ii) gives `E[φ²(0)] ≤ A⁻¹(0)`; this alternative of its hypothesis does not read `λ_c`. For
`g < ∞` the variance `v ≤ E[φ²(0)]` of an isolated spin tends to infinity as `λ → -∞`, and for `g = ∞` the left side is `b = -λ`. So the set `{χ < ∞}` is bounded below.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Threshold

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- `E[φ²(0)] ≤ A⁻¹(0)` if `χ(λ) < ∞`. -/
private theorem twoPoint_le_green (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hχ : susceptibility ε g lam 0 < ⊤) :
    twoPoint (cutLawTop ε g lam ⊤ 0) 0 ≤ greenKernel ε 0 := by
  obtain ⟨C, hC⟩ := infraredBoundLattice
  have h := (hC ε hε g lam hgb (.inr fun lam' hlt hgb' => ?_)).2.1 {0} fun _ => 1
  · simpa [linearSum, twoPoint, cutLawTop_top, pow_two] using h
  · have hle := ((freeLawLimitsMonotone ε hε g lam ⊤ hgb ENNReal.zero_lt_top).2.2.2.2 ⊤ lam' ENNReal.zero_lt_top le_rfl hlt.le hgb').1
    rw [chiTop_top, chiTop_top] at hle
    exact hle.trans_lt hχ

/-- In the Ising model `b ≤ A⁻¹(0)` if `χ < ∞`. -/
private theorem neg_le_green (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hχ : susceptibility ε ⊤ lam 0 < ⊤) : -lam ≤ greenKernel ε 0 := by
  rcases le_or_gt 0 lam with h0 | h0
  · obtain ⟨c, hc, C, hC⟩ := kineticKernelBounds
    linarith [(hC ε hε).2.2.2.1]
  have hgb : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 h0⟩
  refine le_trans (le_of_eq ?_) (twoPoint_le_green hε hgb hχ)
  have hP : IsProbabilityMeasure (cutLawTop ε ⊤ lam ⊤ 0) := (freeStateLimit ⊤ _ _ hgb (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top)).2.1.1
  have hae := ((secondMomentBound ε hε ⊤ lam ⊤ hgb ENNReal.zero_lt_top).1 rfl).2
  calc -lam = ∫ _, -lam ∂cutLawTop ε ⊤ lam ⊤ 0 := by simp
    _ = twoPoint (cutLawTop ε ⊤ lam ⊤ 0) 0 := integral_congr_ae (hae.mono fun φ hφ => ((pow_two (φ 0)).symm.trans (hφ 0)).symm)

/-- For `g < ∞` the masses with `χ < ∞` are bounded below, since the variance of an isolated spin diverges (line 1117). -/
private theorem bddBelow_of_lt_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (ht : g < ⊤) : BddBelow {lam : ℝ | susceptibility ε g lam 0 < ⊤} := by
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 ((oneSpinVarianceDiverges g 0 hg ht).eventually_gt_atTop (greenKernel ε 0))
  refine ⟨-(kineticKernel ε 0 + a₀), fun lam hχ => ?_⟩
  by_contra! hlt
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h ht.ne⟩
  have h1 := ha₀ (cutInteraction ε lam ⊤ 0) (by rw [cutInteraction_top_zero]; linarith)
  have h2 : ferroLaw g 0 (fun _ _ : Unit => cutInteraction ε lam ⊤ 0) 0 = ferroLaw g (-lam) (fun _ _ : Unit => cutInteraction ε lam ⊤ 0) 0 :=
    ferroLaw_congr_param ht.ne _ _ _ _
  rw [h2, ← twoPoint_isolated hε hgb] at h1
  exact absurd (h1.trans_le (Sources.pairMoment_boxLaw_le hgb (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top) {0} 0 0))
    (twoPoint_le_green hε hgb hχ).not_gt

end Threshold

open Threshold

/-- **Proposition 5.10(i)** (`p.ferro.crit`, line 1105). -/
theorem susceptibilityThresholdFinite : Phi44Eps.SusceptibilityThreshold.partFinite.Stmt := by
  intro ε hε g hg
  obtain ⟨a, hga, ha⟩ := Infrared.exists_susceptibility_lt_top hε hg
  have hbdd : BddBelow {lam : ℝ | susceptibility ε g lam 0 < ⊤} := by
    by_cases ht : g = ⊤
    · subst ht
      exact ⟨-greenKernel ε 0, fun lam hχ => neg_le.1 (neg_le_green hε hχ)⟩
    · exact bddBelow_of_lt_top hε hg (lt_top_iff_ne_top.2 ht)
  refine ⟨⟨a, ha⟩, hbdd, fun ht => ⟨?_, fun lam hlam => susceptibility_le_inv hε hg ht hlam⟩, fun ht => ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    exact csInf_le hbdd ((susceptibility_le_inv hε hg ht hδ).trans_lt ENNReal.ofReal_lt_top)
  · subst ht
    exact ⟨neg_pos.2 ((csInf_le hbdd ha).trans_lt (neg_pos.1 (hga.2 rfl))), neg_le.1 (le_csInf ⟨a, ha⟩ fun lam hχ => neg_le.1 (neg_le_green hε hχ))⟩

end Phi44Eps.Proofs
