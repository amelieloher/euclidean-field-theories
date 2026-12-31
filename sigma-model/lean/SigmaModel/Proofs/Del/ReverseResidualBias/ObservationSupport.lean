module

public import SigmaModel.Statements.Del.ReverseBias
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Compact.PassExtension.Ambient
public import SigmaModel.Proofs.Hist.TerminalData.Tests

/-!
# Compact residual support for the deletion estimate

P2:L3784 and P2:L3825–3835. The wall confines the residual law to a compact
subset of the fine chart. The unpenalized noise energy is smooth on the
chart by the lower bound on the observed block means.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped Topology ENNReal

namespace SigmaModel.DelReverseResidualBias

variable {g : Grid} [LinearOrder g.TestLabel]

omit [LinearOrder g.TestLabel] in
/-- The closed residual band contains the whole residual law and lies in the
fine chart at an observation satisfying the cutoff guard. -/
theorem compact_residual_support (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) {θ : ℝ} {alloc : Allocation g}
    (ht : CutoffGuards (R := g.coarse) (n := 3) D.tests)
    (hobs : ObservationStep g p D.φ D.tests D.incoming.U D.centres θ alloc)
    {V : Config g.Y 3} (hV : Ecut D.tests.rate V < 8 * D.tests.T) :
    ∃ K : Set (Config g.X 3), IsCompact K ∧ K ⊆ chart D.tests.τ ∧
      (∀ q ∈ K, (q,V) ∈ p.output) ∧ ∀ᵐ q ∂compactResidual D V, q ∈ K := by
  obtain ⟨-, -, -, -, -, houtput, -, -, -, -, -, hguard, -⟩ := hobs
  have hVc : V ∈ chart D.tests.τ := by
    intro e
    have he : chord V e ^ Compact.p ≤ weightedEnergy D.tests.rate V e.1 := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e' =>
        Real.exp (-D.tests.rate * bondDistance e.1 e') * chord V e' ^ Compact.p)
        (fun e' _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.mem_univ e))
      simp [bondDistance, siteDist]
    have hb := (HistoryTerminalData.Ecut_lt_iff _ _ _).mp hV e.1
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) ht.1.2.2.2.2.1.le
      (by norm_num [Compact.p])).mp (he.trans_lt (hb.trans ht.2.1))
  have hτ := ht.1.2.2.2.2.1
  have hs : 0 < D.tests.σ := ht.1.2.2.2.2.2.2.2.2.2.2.1
  let K : Set (Config g.X 3) := {q | ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ}
  have hK : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact (((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const)).norm
  refine ⟨K, hK.isCompact, fun q hq e => ((hguard V hVc q hq).1 e).trans (by linarith), ?_, ?_⟩
  · intro q hq
    rw [houtput]
    exact ⟨hV, hq⟩
  rw [ae_iff]
  change compactResidual D V Kᶜ = 0
  unfold compactResidual Grid.conditionalFine
  rw [withDensity_apply _ hK.measurableSet.compl, Measure.restrict_restrict hK.measurableSet.compl]
  refine setLIntegral_eq_zero
    (hK.measurableSet.compl.inter (CompactLocalCentres.isOpen_chart _).measurableSet)
    fun q hq => ?_
  obtain ⟨x, hx⟩ := not_forall.mp hq.1
  have hzero : D.tests.ξ (residualChord q (D.centres V) x) = 0 := by
    unfold Tests.ξ
    refine ite_eq_right (not_lt.mpr ?_)
    have h := (not_le.mp hx).le
    nlinarith
  unfold Grid.regularIntegrand
  rw [Finset.prod_eq_zero (Finset.mem_univ x) hzero, mul_zero, zero_div, ENNReal.ofReal_zero]
  rfl

private theorem contDiffOn_normalized_via_spins {X : Type*} [Fintype X] {n : ℕ}
    {f : Config X n → ℝ} {A : Set (Config X n)}
    (hf : ∀ q ∈ A, ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension f) (Bg.ambientConfig q)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart A) := by
  intro w hw
  let rad (v : X → Amb n) (x : X) := hat (v x)
  let q : Config X n := fun x => unitSpin (w x) (hw.1 x)
  have hq : q ∈ A := hw.2
  have hrad : ContDiffAt ℝ (⊤ : ℕ∞) rad w := by
    refine contDiffAt_pi.2 fun x => ?_
    have hhat : ContDiffAt ℝ (⊤ : ℕ∞) (hat (n := n)) (w x) :=
      CompactPass.hat_at (hw.1 x)
    have happ : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : X → Amb n => v x) w :=
      (contDiff_apply ℝ (Amb n) x).contDiffAt
    exact hhat.comp (f := fun v : X → Amb n => v x) w happ
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension f ∘ rad) w :=
    (hf q hq).comp w hrad
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [CompactPass.nonzero_nhds hw.1] with v hv
  have he : normalizedExtension f v = f (fun x => unitSpin (v x) (hv x)) := by
    unfold normalizedExtension
    rw [dite_eq_left hv]
  rw [he, Function.comp_apply]
  exact (CompactLocalCentres.normalizedExtension_coe f _).symm

omit [LinearOrder g.TestLabel] in
/-- The unpenalized energy in the empty-history increment is regular on the chart. -/
theorem smooth_empty_energy (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) {θ : ℝ} {alloc : Allocation g}
    (hobs : ObservationStep g p D.φ D.tests D.incoming.U D.centres θ alloc)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ))) (V : Config g.Y 3) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q V))
      (ambientChart (chart D.tests.τ)) := by
  obtain ⟨-, -, -, -, -, -, -, hm, -, -, -, -, -⟩ := hobs
  rw [CompactMinimumComparison.normalized_add]
  refine hU.add (contDiffOn_normalized_via_spins fun q hq => ?_)
  exact CompactMinimumComparison.noise_smooth g D.φ V q
    (fun Y => norm_ne_zero_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans (hm q hq Y)).ne')

end SigmaModel.DelReverseResidualBias
