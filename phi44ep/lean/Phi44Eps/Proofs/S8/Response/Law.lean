module

public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S7.Running.Joins
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.Uniform
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.TwoPoint
import Phi44Eps.Proofs.S7.Smooth.Rate

/-!
# The laws with an insertion

Paper `paper/phi44eps.tex`, lines 1683–1692 and 2300. The law (e.flow.law) is a free state for the kernel `J_R + sQ`. So its signed cumulants are nonnegative, invariant under translations, and increase with
`s` (Theorem 5.4). The kernel `α d_r K_r` is an insertion that decays exponentially.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.InsertionResponse

open FlowRunning

/-- What the summation of the flow equation uses of a law: translation invariance, `V_n ≥ 0`, and `V₁ = G`. -/
structure IsGood (μ : Measure Field) : Prop where
  invariant : IsInvariant μ
  nonneg : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Even (Fintype.card κ) → 0 < Fintype.card κ → ∀ x : κ → Site, 0 ≤ signedCumulant μ x
  pair : ∀ x : Fin 2 → Site, signedCumulant μ x = pairMoment μ (x 0) (x 1)

variable {ε : ℝ} {g : ℝ≥0∞} {lam R s s' : ℝ} {Q : Site → ℝ}

private theorem kernel (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hR : 0 < R) (hs : 0 ≤ s) :
    IsInteractionKernel (interactionKernel ε lam (insertedCutoff ε R s Q)) := by
  rw [FlowSmooth.interactionKernel_inserted]
  exact FlowEquations.isInteractionKernel_add (FlowSeries.isInteractionKernel_cutKernel ⟨hp.1, hp.2.1.trans (by norm_num)⟩ lam hR) hQ.1 hQ.2.1 hQ.2.2 hs

theorem lawExists_inserted (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hR : 0 < R) (hs : 0 ≤ s) : LatticeLawExists ε g lam (insertedCutoff ε R s Q) 0 :=
  (freeStateLimit g (-lam) _ hp.2.2 (kernel hp hQ hR hs)).1

theorem isGood_inserted (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hR : 0 < R) (hs : 0 ≤ s) : IsGood (insertedLaw ε g lam R s Q) := by
  have hJ := kernel hp hQ hR hs
  refine ⟨fun κ _ _ x a => ?_, fun κ _ _ h2 h0 x => FlowEquations.free_nonneg hp.2.2 hJ h2 h0 x, fun x => FlowEquations.free_pair hp.2.2 hJ x⟩
  have h : (insertedLaw ε g lam R s Q).map (fun φ x => φ (x + a)) = insertedLaw ε g lam R s Q :=
    (freeStateInvariant.1 g (-lam) _ 0 hp.2.2 hJ le_rfl (freeStateLimit g (-lam) _ hp.2.2 hJ).1).1 a
  have h1 := FreeLaws.signedCumulant_map (insertedLaw ε g lam R s Q) (fun z : Site => z + a) x
  rw [h] at h1
  exact h1.symm

/-- The signed cumulants increase with `s`. -/
theorem inserted_mono (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hR : 0 < R) (hs : 0 ≤ s) (h : s ≤ s') {κ : Type} [Fintype κ] [DecidableEq κ]
    (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ) (x : κ → Site) :
    signedCumulant (insertedLaw ε g lam R s Q) x ≤ signedCumulant (insertedLaw ε g lam R s' Q) x := by
  refine FlowEquations.free_mono hp.2.2 (kernel hp hQ hR hs) (kernel hp hQ hR (hs.trans h)) (fun z => ?_) h2 h0 x
  simp only [FlowSmooth.interactionKernel_inserted]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (hQ.1 z))

/-! ### The kernel `α d_r K_r` -/

theorem flowKernel_total (ε R : ℝ) : HasSum (flowKernel ε R) (alphaExp ε * cutMass ε R) := by
  have h := (Kernels.hasSum_heatKernel (sq_nonneg R)).mul_left (alphaExp ε * cutMass ε R)
  rw [mul_one] at h
  exact h

theorem flowKernel_nonneg' (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : 0 ≤ flowKernel ε R x :=
  FlowSeries.flowKernel_nonneg ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hR x

theorem flowKernel_neg (ε R : ℝ) (x : Site) : flowKernel ε R (-x) = flowKernel ε R x := by rw [flowKernel, smoothingKernel_neg, flowKernel]

theorem isInsertion_flowKernel (hp : IsFlowParam ε g lam) (hR : 0 < R) : IsInsertion (flowKernel ε R) :=
  ⟨flowKernel_nonneg' hp hR, flowKernel_neg ε R, (flowKernel_total ε R).summable⟩

theorem decays_flowKernel (hp : IsFlowParam ε g lam) (hR : 0 < R) : DecaysExponentially (flowKernel ε R) := by
  obtain ⟨C, hC0, hC⟩ := FlowSeries.exists_smoothingKernel_le R
  have hF := (FlowSeries.flowFactor_pos (ε := ε) ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hR).le
  have h1 : Summable fun x : Site => Real.exp (-(1 / 2 * siteNorm x)) := by
    refine (ENNReal.summable_toReal (FiniteSet.tsum_exp_siteNorm_lt_top (t := 1 / 2) (by norm_num)).ne).congr fun x => ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine ⟨1 / 2, by norm_num, .of_nonneg_of_le (fun x => mul_nonneg (flowKernel_nonneg' hp hR x) (Real.exp_pos _).le) (fun x => ?_)
    (h1.mul_left (alphaExp ε * cutMass ε R * C))⟩
  calc flowKernel ε R x * Real.exp (1 / 2 * siteNorm x) ≤ alphaExp ε * cutMass ε R * (C * Real.exp (-siteNorm x)) * Real.exp (1 / 2 * siteNorm x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC R hR.le le_rfl x) hF) (Real.exp_pos _).le
    _ = _ := by
        rw [← mul_assoc, mul_assoc _ (Real.exp _), ← Real.exp_add]
        congr 2
        ring

end Phi44Eps.Proofs.InsertionResponse
