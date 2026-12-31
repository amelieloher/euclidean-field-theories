module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupTransfer

/-! L5222–L5237. Read averaged group replacements on the full history. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

/-- The averaged coordinate difference of two group families is measurable. -/
theorem averaged_group_measurable {I G G' : Type} [DecidableEq I]
    [Fintype G] [Fintype G'] [AddCommGroup G] [AddCommGroup G']
    {n r r' : ℕ} {o o' : I → Lattice} {B B' : ℝ}
    (T : Periods G) (T' : Periods G') (A : Finset (FactorGroup I))
    (F : GroupTests o r n B) (F' : GroupTests o' r' n B')
    (s : Finset Lattice) (z z' : Lattice → Lattice) (J : I → Fin n) :
    StronglyMeasurable (fun q : Config G n × Config G' n =>
      (s.card:ℝ)⁻¹ * ∑ x ∈ s,
      ((∏ C ∈ A, coordinate_read T F C (z x) J (ambientConfig q.1)) -
        ∏ C ∈ A, coordinate_read T' F' C (z' x) J (ambientConfig q.2))) := by
  apply StronglyMeasurable.const_mul
  refine Finset.stronglyMeasurable_fun_sum s fun x _ => ?_
  apply StronglyMeasurable.sub
  · refine Finset.stronglyMeasurable_fun_prod A fun C _ => ?_
    exact (SpinPredictionBounds.continuous_config
      (coordinate_read_smooth T F C (z x) J)).stronglyMeasurable
      |>.comp_measurable measurable_fst
  · refine Finset.stronglyMeasurable_fun_prod A fun C _ => ?_
    exact (SpinPredictionBounds.continuous_config
      (coordinate_read_smooth T' F' C (z' x) J)).stronglyMeasurable
      |>.comp_measurable measurable_snd

/-- Lift a norm estimate on the actual two-level joint to any compatible later history. -/
theorem history_lp_of_joint {n i k : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hik : i < k)
    (hX : X.IsCompatible g k) (hr : ∀ u < k, (g u).IsRegular Ag ∧ 0 < b u)
    {E : Type} [NormedAddCommGroup E] {f : Config (X.Grp i) n × Config (X.Grp (i+1)) n → E}
    {p : ℝ≥0} {C : ℝ} (hf : StronglyMeasurable f)
    (h : eLpNorm f (p:ℝ≥0∞) (X.spinJoint g b β i) ≤ ENNReal.ofReal C) :
    SpinLpLe (X.locHistoryLaw (n := n) g b β k) p
      (fun q => f (q ⟨i,by omega⟩,q ⟨i+1,by omega⟩)) C := by
  have hpres := history_joint_preserving (β := β) hn hik hX hr
  exact ⟨hf.comp_measurable hpres.measurable,
    (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hpres).le.trans h⟩

end SigmaModel.MobRadialReduction
