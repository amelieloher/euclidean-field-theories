module

public import SigmaModel.Proofs.Spin.Divergence.LiftGeometry
public import SigmaModel.Proofs.Spin.Divergence.MeasurableDerivative
public import SigmaModel.Proofs.Tools.History.ReverseIBP

/-!
# Jointly measurable weak divergence of the actual transferred field

L3308–L3317 and L3358–L3364. For a fixed realized chart the error
is the difference of the test and the sphere divergence.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg

noncomputable section

variable {n L r : ℕ} [NeZero L]

theorem true_action_measurable (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hr : ∀ k < i+1, (g k).IsRegular A ∧ 0 < b k) :
    Measurable (fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      X.liftReverseAction g b β i q.1 q.2) := by
  open LocDerivative in
  have hq := (ambientDensity_smooth_pos (n := n) X BlockKernel.proof hn
    g b β A i (fun k hk => hr k (by omega))).1.continuous
  have hV := (ambientDensity_smooth_pos (n := n) X BlockKernel.proof hn
    g b β A (i+1) hr).1.continuous
  have ht := (ambientTransition_smooth (n := n) X BlockKernel.proof hn
    (hr i (by omega)).1 (hr i (by omega)).2 i).continuous
  have hf (j : ℕ) (v : Config (X.Grp j) n) :
      X.locDensity g b β j v =
        ambientDensity X g b β j (ambientConfig v) / periodPartition (X.per 0).proj n β := by
    rw [ambientDensity_eq]
    rfl
  have he (p : Config (X.Grp i) n × Config (X.Grp (i+1)) n) :
      X.locTransition g b i p.1 p.2 =
        ambientTransition X (g i) (b i) i (ambientConfig p.2, ambientConfig p.1) := rfl
  unfold TorusChain.liftReverseAction TorusChain.locAction
  simp_rw [hf, he]
  exact (((hq.measurable.comp (ambientConfig_continuous.measurable.comp measurable_fst)).div_const
    _).log.neg.sub (ht.measurable.comp
      ((ambientConfig_continuous.measurable.comp measurable_snd).prodMk
        (ambientConfig_continuous.measurable.comp measurable_fst))).log).sub
      ((hV.measurable.comp (ambientConfig_continuous.measurable.comp measurable_snd)).div_const
        _).log.neg

end

end SigmaModel.SpinDivergence
