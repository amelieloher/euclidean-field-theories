module

public import SigmaModel.Proofs.Mob.Radial.TransferRead
public import SigmaModel.Proofs.Mob.Radial.Cutoff
public import SigmaModel.Proofs.Mob.Radial.CellMoments
public import SigmaModel.Proofs.Tools.SphereBasics.Moments
public import SigmaModel.Proofs.Spin.Prediction.Tail

/-!
# Restoring the output cutoff
L5253–L5255. On the good parent window the deterministic recursion is
exact, and the bounded discrepancy on its complement is estimated by the chord tail.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal

/-- The plane read of a translated local window is measurable on a period. -/
theorem shifted_config_measurable {G : Type} [AddCommGroup G] [Fintype G]
    {n : ℕ} {S : Finset Lattice} (T : Periods G) (z : Lattice) :
    Measurable (fun q : Config G n => fun y : S => q (T.proj (z+y.1))) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

open Classical in
/-- The value error at a parent cut off outside the good window. -/
theorem parent_error {n L i : ℕ} [NeZero L] {X : TorusChain}
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (hg : (g i).IsLawful)
    (hg' : g = fun _ => ordinaryGrid φ L)
    (R : (spinWindow 0 (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (F : ∀ o : Lattice, (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (hf : ∀ o (q : Config Lattice n), F o (fun y => q y.1) = cutoffRead (b i) R q o)
    (hroom : ∀ Y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      ((spinAux L (spinRadius 1 (b i))).per 1).lift Y ∈ spinWindow 0 (spinRadius 1 (b (i+1))))
    (μ : Measure (Config (X.Grp (i+1)) n)) [IsProbabilityMeasure μ]
    (p : ℝ≥0) (hp : 1 ≤ p)
    (V R' : (spinWindow 0 (spinRadius 1 (b (i+1))) → Amb n) → Tensor n 1) (a : ℝ)
    (hV : SpinCOne V)
    (hR' : SpinCOne (fun q => spinChordCutoff (descendingCutoff 1 2) (b (i+1)) q • R' q))
    (hb : 1 < b (i+1))
    (hstep : ∀ q : Config (spinWindow 0 (spinRadius 1 (b (i+1)))) n,
      spinGood (b (i+1)) 3 q →
        spinCellMean L 0 none (fun x => childPrediction D (g i) R x q) =
          a • V (ambientConfig q) + R' (ambientConfig q))
    {Mf MV MR T : ℝ} (hMf : 0 ≤ Mf) (hMV : 0 ≤ MV) (hMR : 0 ≤ MR) (hT : 0 ≤ T)
    (hF : ∀ o q, ‖F o (ambientConfig q)‖ ≤ Mf)
    (hVm : ∀ q : Config (spinWindow 0 (spinRadius 1 (b (i+1)))) n,
      ‖V (ambientConfig q)‖ ≤ MV)
    (hRm : ∀ q : Config (spinWindow 0 (spinRadius 1 (b (i+1)))) n,
      ‖spinChordCutoff (descendingCutoff 1 2) (b (i+1)) (ambientConfig q) •
        R' (ambientConfig q)‖ ≤ MR)
    (hQ : ∀ o, StronglyMeasurable (transferQ X g b (spinWindow o (spinRadius 1 (b i)))
      (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) o D (F o)))
    (z : Lattice)
    (htail : μ {q | ¬ spinGood (b (i+1)) 1
      (fun y : spinWindow 0 (spinRadius 1 (b (i+1))) =>
        q ((X.per (i+1)).proj (z+y.1)))} ≤ ENNReal.ofReal (T^(p:ℝ))) :
    SpinLpLe μ p (fun q => parentQ X g b D R q z -
      a • V (fun y => q ((X.per (i+1)).proj (z+y.1))) -
      cutoffRead (b (i+1)) R' (fun y => q ((X.per (i+1)).proj y)) z)
      ((Mf + |a| * MV + MR)*T) := by
  let Q := fun o => transferQ X g b (spinWindow o (spinRadius 1 (b i)))
    (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) o D (F o)
  have hparent (q : Config (X.Grp (i+1)) n) :
      parentQ X g b D R q z = spinCellMean L z none (fun o => Q o q) := by
    have hh := average_transfer_parent D hg hg' R F hf hroom
      (show i < i+1 by omega) z q
    dsimp only at hh
    rw [show i+1-i=1 by omega,Nat.sub_self,pow_one,pow_zero,cellMean_one] at hh
    exact hh.symm
  have hparentm : StronglyMeasurable (fun q => parentQ X g b D R q z) := by
    simp_rw [hparent]
    exact cellMean_measurable L z Q (fun o _ => hQ o)
  have hparentb (q : Config (X.Grp (i+1)) n) : ‖parentQ X g b D R q z‖ ≤ Mf := by
    rw [hparent]
    exact cellMean_norm_le (NeZero.pos L) z _ hMf (fun o _ =>
      transferQ_bound X g b _ _ o D (F o) Mf hMf (hF o) q)
  let read := fun q : Config (X.Grp (i+1)) n =>
    fun y : spinWindow 0 (spinRadius 1 (b (i+1))) => q ((X.per (i+1)).proj (z+y.1))
  let f := fun q : Config (X.Grp (i+1)) n => parentQ X g b D R q z -
    a • V (ambientConfig (read q)) - spinChordCutoff (descendingCutoff 1 2) (b (i+1))
      (ambientConfig (read q)) • R' (ambientConfig (read q))
  have hr : Measurable read := shifted_config_measurable (X.per (i+1)) z
  have hf₁ := (continuous_config hV).stronglyMeasurable.comp_measurable hr
  have hf₂ := (continuous_config hR').stronglyMeasurable.comp_measurable hr
  have hf : StronglyMeasurable f := (hparentm.sub (hf₁.const_smul a)).sub hf₂
  have heq : (fun q : Config (X.Grp (i+1)) n => parentQ X g b D R q z -
      a • V (fun y => q ((X.per (i+1)).proj (z+y.1))) -
      cutoffRead (b (i+1)) R' (fun y => q ((X.per (i+1)).proj y)) z) = f := by
    funext q
    change parentQ X g b D R q z - a • V (ambientConfig (read q)) -
      cutoffRead (b (i+1)) R' (fun y => q ((X.per (i+1)).proj y)) z = f q
    have hread : (fun y : spinWindow 0 (spinRadius 1 (b (i+1))) =>
        (q ((X.per (i+1)).proj (y.1+z)) : Amb n)) = ambientConfig (read q) := by
      funext y
      change (q ((X.per (i+1)).proj (y.1+z)) : Amb n) =
        q ((X.per (i+1)).proj (z+y.1))
      rw [add_comm y.1 z]
    unfold cutoffRead
    dsimp only
    rw [hread]
  rw [heq]
  refine ⟨hf,?_⟩
  · have hpR : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    let bad := {q | ¬ spinGood (b (i+1)) 1 (read q)}
    have hbad : MeasurableSet bad := (spinGood_measurable _ _).compl.preimage hr
    have hgood (q : Config (X.Grp (i+1)) n) (hq : q ∉ bad) : ‖f q‖ ≤ 0 := by
      have hq₀ : spinGood (b (i+1)) 1 (read q) := by simpa [bad] using hq
      have hq₁ := good_one_three (read q) hq₀
      have he := hstep (read q) hq₁
      have hf₀ : f q = 0 := by
        dsimp only [f]
        rw [show parentQ X g b D R q z =
          spinCellMean L 0 none (fun x => childPrediction D (g i) R x (read q)) by
          unfold parentQ; exact ite_eq_left hq₁,he,cutoff_good_one hb _ hq₀,one_smul]
        abel
      simp [hf₀]
    have hbound (q : Config (X.Grp (i+1)) n) : ‖f q‖ ≤ Mf + |a| * MV+MR := by
      dsimp only [f]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hRm (read q)))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (hparentb q) (mul_le_mul_of_nonneg_left (hVm (read q)) (abs_nonneg _))
    have h := Tools.integral_exceptional_event hpR (A := 0) (B := Mf + |a| * MV + MR)
      (by norm_num) (by positivity) (Real.rpow_nonneg hT _)
      hf.aestronglyMeasurable hbad htail hbound hgood
    rw [zero_add, ← Real.rpow_mul hT, mul_one_div_cancel] at h
    · simpa only [Real.rpow_one, ENNReal.ofReal_coe_nnreal] using h
    · exact ne_of_gt (zero_lt_one.trans_le hpR)

end SigmaModel.MobRadialBounds
