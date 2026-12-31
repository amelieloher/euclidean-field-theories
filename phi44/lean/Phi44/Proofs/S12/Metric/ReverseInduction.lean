module

public import Phi44.Proofs.S12.Metric.Induction
public import Phi44.Proofs.S12.Metric.ReverseEnergy
public import Phi44.Proofs.S12.Metric.NativeFormStep

/-!
# Induction in the reversed indexing of the transported forms

The state (e.Qhyp) starts at depth `n` and is propagated toward
depth zero. Every transition uses the native types of the step
from level `j` to level `j + 1`.
-/

open Filter MeasureTheory Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The state of (e.Qhyp) is invariant under the equality of sides. -/
public theorem metric_induction_transport {N N' : ℕ} [NeZero N] [NeZero N']
    (h : N = N') (H : TorusField N → ℝ)
    (Q : TorusField N' → Matrix (TorusSite N') (TorusSite N') ℝ)
    (b r C g a : ℝ) :
    TransferInduction (gibbsLaw (transportEnergy h H)) Q b r C g a ↔
      TransferInduction (gibbsLaw H) (metric_native_form h Q) b r C g a := by
  subst N'
  rfl

/-- Run the induction over a reversed chain, using the native one-step
bounds and the identity at the initial level. -/
public theorem metric_reverse_induction (C : ObservationChain) (J : C.LinkFamily)
    (e n : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1)
    (Q : ChainForm C.b (C.extSide (e + n)))
    (hQ : IsTransportedForm n (transferReverseEnergy C e n he hn)
      (transferReverseLink C J e n he hn) Q)
    (r K : ℝ) (hK : 1 ≤ K) (gm : ℕ → ℝ)
    (hg : 0 ≤ gm (e - 1))
    (hprob : IsProbabilityMeasure (gibbsLaw (transferReverseEnergy C e n he hn n)))
    (hstep : ∀ d (hd : d < n), ∀ j (hj : e + (n - (d + 1)) = j + 1)
      (hs : C.side (j + 1) = chainSide C.b (C.extSide (e + n)) d),
      TransferInduction (gibbsLaw (C.stepEnergy j (by omega)))
        (metric_native_form (congrArg (C.b * ·) hs) (Q (d + 1)))
        C.b r K (gm j) (∑ l ∈ Ico (e - 1) j, gm l ^ 2) →
      TransferInduction (gibbsLaw (C.H (j + 1))) (metric_native_form hs (Q d))
        C.b r K (gm (j + 1)) (∑ l ∈ Ico (e - 1) (j + 1), gm l ^ 2)) :
    ∀ d ≤ n, TransferInduction (gibbsLaw (transferReverseEnergy C e n he hn d))
      (Q d) C.b r K (gm (e + (n - d) - 1))
      (∑ l ∈ Ico (e - 1) (e + (n - d) - 1), gm l ^ 2) := by
  let H := transferReverseEnergy C e n he hn
  have hh (k d : ℕ) (hkd : d + k = n) :
      TransferInduction (gibbsLaw (H d)) (Q d) C.b r K (gm (e + (n - d) - 1))
        (∑ l ∈ Ico (e - 1) (e + (n - d) - 1), gm l ^ 2) := by
    induction k generalizing d with
    | zero =>
      have hd : d = n := by omega
      subst d
      have h := metric_induction_base (r := r) (gibbsLaw (H n)) (Nat.cast_nonneg C.b) hK hg
      rw [funext hQ.base, Nat.sub_self, Nat.add_zero, Ico_self, sum_empty]
      exact h
    | succ k ih =>
      have hd : d < n := by omega
      let j := e + (n - (d + 1)) - 1
      have hj : e + (n - (d + 1)) = j + 1 := by dsimp [j]; omega
      have hj' : e + (n - d) = (j + 1) + 1 := by omega
      have hs := metric_reverse_side C e n d (j + 1) he hn hd.le hj'
      have hprev := ih (d + 1) (by omega)
      have hdEq : H (d + 1) = transportEnergy (congrArg (C.b * ·) hs) (C.stepEnergy j (by omega)) :=
        metric_reverse_energy_step C e n d j he hn hd hj hs
      rw [hdEq] at hprev
      have hprev' := (metric_induction_transport (congrArg (C.b * ·) hs) (C.stepEnergy j (by omega))
        (Q (d + 1)) C.b r K (gm j) (∑ l ∈ Ico (e - 1) j, gm l ^ 2)).mp hprev
      have hnext := hstep d hd j hj hs hprev'
      have hnext' := (metric_induction_transport hs (C.H (j + 1)) (Q d) C.b r K
        (gm (j + 1)) (∑ l ∈ Ico (e - 1) (j + 1), gm l ^ 2)).mpr hnext
      change TransferInduction (gibbsLaw (transferReverseEnergy C e n he hn d)) _ _ _ _ _ _
      rw [metric_reverse_energy_level C e n d (j + 1) he hn hd.le hj' hs, hj']
      exact hnext'
  intro d hd
  exact hh (n - d) d (by omega)

end Phi44.Proofs
