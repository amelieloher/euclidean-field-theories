module

public import Phi44Eps.Proofs.S8.Mass.Response
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Mass.Average
import Phi44Eps.Proofs.S8.Replica.Derivative
import Phi44Eps.Proofs.S8.Replica.Main
import Phi44Eps.Proofs.S8.Response.Law
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The responses are measurable functions of the mass

For the integrals over the masses in e.magn.timing (paper `paper/phi44eps.tex`, line 4953). The susceptibility with the additional term `(s/2)⟨φ,Qφ⟩` decreases in the mass, so it is a measurable function of it; the derivative at `s = 0` is
the limit of difference quotients. The function `∫_{R_*}^R θ_{r,R} dr/r` is the response to the insertion of the kernel `∫_{R_*}^R α d_r K_r dr/r` (`averaged_eq`).
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.NearCriticalExit

open InsertionMass

variable {ε : ℝ} {g : ℝ≥0∞} {lam R R₀ : ℝ} {Q : Site → ℝ}

private theorem isInteractionKernel_inserted (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hR : 0 < R) (hQ : IsInsertion Q) {s : ℝ} (hs : 0 ≤ s) :
    IsInteractionKernel (interactionKernel ε lam (insertedCutoff ε R s Q)) := by
  obtain ⟨h0, h1, h2⟩ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have he : interactionKernel ε lam (insertedCutoff ε R s Q) = fun z => interactionKernel ε lam (cutKernel ε R) z + s * Q z := by
    funext z
    simp only [interactionKernel, insertedCutoff]
    ring
  rw [he]
  exact ⟨fun x => by simp only [h0, hQ.2.1], fun x hx => add_nonneg (h1 x hx) (mul_nonneg hs (hQ.1 x)), h2.add (hQ.2.2.mul_left s)⟩

private theorem susceptibility_antitone (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (hQ : IsInsertion Q) {s : ℝ} (hs : 0 ≤ s) {l l' : ℝ} (hl : IsFerroParam g (-l'))
    (h : l ≤ l') : susceptibility ε g l' (insertedCutoff ε R s Q) ≤ susceptibility ε g l (insertedCutoff ε R s Q) := by
  refine ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_
  have h1 := ((freeLawsIncrease g (-l') (-l) _ _ hl (isInteractionKernel_inserted hε l' hR hQ hs) (isInteractionKernel_inserted hε l hR hQ hs) (neg_le_neg h) fun z => by
    simp only [interactionKernel]
    split_ifs <;> linarith).1 2 ![0, x]).2.2
  simpa [spinMoment, twoPoint, latticeLaw, Fin.prod_univ_two] using h1

/-- The response to the insertion of `Q` is a measurable function of the mass. -/
theorem aestronglyMeasurable_response {m : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hm : Monotone m) (hR : 0 < R) (hQ : IsInsertion Q)
    (h : ∀ s ∈ S, IsFlowParam ε g (m s) ∧ cutSusceptibility ε g (m s) R < ⊤) :
    AEStronglyMeasurable (fun s => insertedChi ε g (m s) R Q / cutChi ε g (m s) R) (volume.restrict S) := by
  have h1 (u : ℝ) (hu : 0 ≤ u) : AEMeasurable (fun s => perturbedChi ε g (m s) R Q u) (volume.restrict S) := by
    refine AEMeasurable.ennreal_toReal (aemeasurable_restrict_of_antitoneOn hS fun a ha b hb hab => ?_)
    exact susceptibility_antitone (range (h a ha).1) hR hQ hu (h b hb).1.2.2 (hm hab)
  have h2 : AEMeasurable (fun s => insertedChi ε g (m s) R Q) (volume.restrict S) := by
    have hu (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun (n : ℕ) s => slope (perturbedChi ε g (m s) R Q) 0 (1 / ((n : ℝ) + 1))) (fun n => ?_) ?_
    · simp only [slope_def_field]
      exact ((h1 _ (hu n).le).sub (h1 0 le_rfl)).div_const _
    · refine (ae_restrict_iff' hS).2 (.of_forall fun s hs => ?_)
      obtain ⟨hp, hχ⟩ := h s hs
      have h3 := (replicaDerivatives ε (range hp) g (m s) R hp.2.2 hR hχ).2.2.2.2.2.2 Q hQ.1 hQ.2.1 hQ.2.2
      have h4 := h3.2.differentiableWithinAt.hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope] at h4
      exact h4.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => ⟨(hu n).le, (hu n).ne'⟩⟩)
  have h5 : AEMeasurable (fun s => cutChi ε g (m s) R) (volume.restrict S) := by
    simpa only [perturbedChi_zero] using h1 0 le_rfl
  exact (h2.div h5).aestronglyMeasurable

/-- The kernel `∫_{R₀}^R α d_r K_r dr/r`. -/
@[expose] noncomputable def averagedKernel (ε R₀ R : ℝ) (x : Site) : ℝ := ∫ r in R₀..R, flowKernel ε r x / r

theorem isInsertion_averagedKernel (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (h0 : 1 ≤ R₀) (hR : R₀ ≤ R) : IsInsertion (averagedKernel ε R₀ R) := by
  have hR0 : 0 < R₀ := one_pos.trans_le h0
  have hpos (x : Site) : 0 ≤ averagedKernel ε R₀ R x :=
    intervalIntegral.integral_nonneg hR fun r hr => div_nonneg (FlowSeries.flowKernel_nonneg hε (hR0.trans_le hr.1) x) (hR0.trans_le hr.1).le
  refine ⟨hpos, fun x => by simp only [averagedKernel, InsertionResponse.flowKernel_neg], ?_⟩
  obtain ⟨C, hC, hQ⟩ := FlowSeries.exists_flowKernel_le hε hR0 R
  have hexp : Summable fun i : Site => Real.exp (-siteNorm i) := by
    refine (ENNReal.summable_toReal (FiniteSet.tsum_exp_siteNorm_lt_top one_pos).ne).congr fun x => ?_
    rw [one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine Summable.of_nonneg_of_le hpos (fun x => ?_) ((hexp.mul_left C).mul_right |R - R₀|)
  refine (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Real.exp (-siteNorm x)) fun r hr => ?_)
  rw [uIoc_of_le hR] at hr
  have hr1 := h0.trans hr.1.le
  have h1 := FlowSeries.flowKernel_nonneg hε (one_pos.trans_le hr1) x
  rw [Real.norm_of_nonneg (div_nonneg h1 (zero_le_one.trans hr1))]
  exact (div_le_self h1 hr1).trans (hQ r ⟨hr.1.le, hr.2⟩ x)

/-- `∫_{R₀}^R θ_{r,R} dr/r` is the response to the insertion of the averaged kernel. -/
theorem averaged_eq (hp : IsFlowParam ε g lam) (h0 : 1 ≤ R₀) (hR : R₀ ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hX : 0 < cutChi ε g lam R) :
    ∫ r in R₀..R, response ε g lam R r / r = insertedChi ε g lam R (averagedKernel ε R₀ R) / cutChi ε g lam R := by
  obtain ⟨h1, h2, h3⟩ := isInsertion_averagedKernel (range hp) h0 hR
  rw [(insertedChi_eq_sum hp (one_pos.trans_le (h0.trans hR)) hχ h1 h2 h3).2, eq_div_iff hX.ne']
  exact (response_average hp h0 hR hχ hX).2.tsum_eq.symm

end Phi44Eps.Proofs.NearCriticalExit
