module

public import SigmaModel.Proofs.Mob.Radial.HistoryStep
public import SigmaModel.Proofs.Mob.Radial.Initial

/-!
# Initial and terminal centered errors
L5243 and L5253–L5261. The first subtraction is exact on the
small good set, and the last cutoff test is bounded by its contracted seminorm.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal

theorem historyCell_bound {n k : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g k)
    (hr : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (i : Fin (k+1)) (d : ℕ) (hd : 0 < d) (a : Lattice) (r : ℕ)
    (p : ℝ≥0) (hp : 1 ≤ p)
    (W : (spinWindow 0 r → Amb n) → Tensor n 1)
    (hW : SpinCOne W) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ q : Config (spinWindow 0 r) n, ‖W (ambientConfig q)‖ ≤ M) :
    SpinLpLe (X.locHistoryLaw g b β k) p (historyCell X i d a r W) M := by
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β k) :=
    (LocHistoryMarginals.proof n hn g Ag b β k X hcomp hr).1
  apply cellMean_lp hp hd a _ hM
  intro z hz
  let read := fun q : X.LocHistory k n =>
    fun y : spinWindow 0 r => q i ((X.per i).proj (y.1+z))
  have hm : Measurable read := Measurable.of_eval fun y =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  exact lp_bound ((continuous_config hW).stronglyMeasurable.comp_measurable hm)
    hM hp (fun q => hbound (read q))

/-- The first subtraction incurs only the cutoff error. -/
theorem history_initial {n k : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g k)
    (hr : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (i : Fin (k+1)) (hb : 1 < b i) (d : ℕ) (hd : 0 < d) (a : Lattice)
    (p : ℝ≥0) (hp : 1 ≤ p)
    (W V R : (spinWindow 0 (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (c : ℝ) (hR : R = W-c • V)
    (hW : SpinCOne W) (hV : SpinCOne V)
    (hcut : SpinCOne (fun q => spinChordCutoff (descendingCutoff 1 2) (b i) q • R q))
    (M N P T : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hWb : ∀ q : Config (spinWindow 0 (spinRadius 1 (b i))) n,
      ‖W (ambientConfig q)‖ ≤ M)
    (hVb : ∀ q : Config (spinWindow 0 (spinRadius 1 (b i))) n,
      ‖V (ambientConfig q)‖ ≤ N)
    (hRb : ∀ q : Config (spinWindow 0 (spinRadius 1 (b i))) n,
      ‖spinChordCutoff (descendingCutoff 1 2) (b i) (ambientConfig q) •
        R (ambientConfig q)‖ ≤ P)
    (htail : ∀ z : Lattice, (X.locMarginal (n := n) g b β i)
      {q | ¬ spinGood (b i) 1 (fun y : spinWindow 0 (spinRadius 1 (b i)) =>
        q ((X.per i).proj (z+y.1)))} ≤ ENNReal.ofReal (T^(p:ℝ))) :
    SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCell X i d a (spinRadius 1 (b i)) W -
        c • historyCell X i d a (spinRadius 1 (b i)) V - historyCut X i d a (b i) R)
      ((M+|c| * N+P)*T) := by
  let ν := X.locMarginal (n := n) g b β i
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β k X hcomp hr).2 i |>.2.2.1
  let F := fun q => spinChordCutoff (descendingCutoff 1 2) (b i) q • R q
  have hpoint (z : Lattice) :
      SpinLpLe ν p (fun q => W (fun y => q ((X.per i).proj (y.1+z))) -
        c • V (fun y => q ((X.per i).proj (y.1+z))) -
        F (fun y => q ((X.per i).proj (y.1+z)))) ((M+|c| * N+P)*T) := by
    let read := fun q : Config (X.Grp i) n =>
      fun y : spinWindow 0 (spinRadius 1 (b i)) => q ((X.per i).proj (z+y.1))
    let f := fun q => W (ambientConfig (read q))-c • V (ambientConfig (read q)) -
      F (ambientConfig (read q))
    have hread : Measurable read := shifted_config_measurable _ _
    have hf : StronglyMeasurable f :=
      (((continuous_config hW).stronglyMeasurable.comp_measurable hread).sub
        (((continuous_config hV).stronglyMeasurable.comp_measurable hread).const_smul c)).sub
        ((continuous_config hcut).stronglyMeasurable.comp_measurable hread)
    have hbound (q : Config (X.Grp i) n) : ‖f q‖ ≤ M+|c| * N+P := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hRb (read q)))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (hWb _) (mul_le_mul_of_nonneg_left (hVb _) (abs_nonneg _))
    let bad := {q | ¬ spinGood (b i) 1 (read q)}
    have hbad : MeasurableSet bad := (spinGood_measurable _ _).compl.preimage hread
    have hgood (q : Config (X.Grp i) n) (hq : q ∉ bad) : ‖f q‖ ≤ 0 := by
      have hg : spinGood (b i) 1 (read q) := by simpa [bad] using hq
      simp [f,F,hR,cutoff_good_one hb _ hg]
    have h := Tools.integral_exceptional_event (show 1 ≤ (p:ℝ) by exact_mod_cast hp)
      (A := 0) (B := M+|c| * N+P) (by norm_num) (by positivity)
      (Real.rpow_nonneg hT _) hf.aestronglyMeasurable hbad (htail z) hbound hgood
    rw [zero_add, ← Real.rpow_mul hT, mul_one_div_cancel] at h
    · have hh : SpinLpLe ν p f ((M+|c| * N+P)*T) :=
        ⟨hf,by simpa only [Real.rpow_one,ENNReal.ofReal_coe_nnreal] using h⟩
      convert hh using 1
      funext q
      simp only [f,read,add_comm z]
      rfl
    · exact ne_of_gt (zero_lt_one.trans_le (show 1 ≤ (p:ℝ) by exact_mod_cast hp))
  have hmean := cellMean_lp hp hd a _ (show 0 ≤ (M+|c| * N+P)*T by positivity)
    (fun z _ => hpoint z)
  have h := lp_comp hmean (Tools.history_level_measurePreserving (β := β) hn hcomp hr i)
  convert h using 1
  funext q
  unfold historyCut historyCell spinCellMean
  simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply]
  rw [smul_comm c, ← smul_sub, ← smul_sub]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

end SigmaModel.MobRadialBounds

