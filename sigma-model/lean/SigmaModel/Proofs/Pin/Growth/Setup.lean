module

public import SigmaModel.Proofs.Pin.Growth.Run
public import SigmaModel.Proofs.Lift.Preliminary.Scales
public import SigmaModel.Proofs.Lift.ProductGradient.Scales
public import SigmaModel.Proofs.Lift.SourceExpansion.Prediction
public import SigmaModel.Proofs.Lift.PredMatrices.Closed.LiftPredMatrices
public import SigmaModel.Statements.Pin.Assembly

/-! Scale and period bounds for the final Pin recurrence, L4648 and L4681–L4682. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PinGrowthProof

theorem finite_row {I Y : Type} [Fintype Y] {P : I → Y → ℝ}
    {B B' : ℝ} (hP : KernelLe (fun _ _ => 0) 0 P B B') (i : I) :
    ∑ y, |P i y| ≤ B := by
  simpa [tsum_fintype, Real.norm_eq_abs] using (hP.1 i).2

theorem major_mono {n L : ℕ} [NeZero L] {D : LiftStepData n L} {order : ℕ}
    {X : TorusChain} {i : ℕ} {T rate B B' : ℝ} (h : PinTransportMajorized D order X i T rate B)
    (hB : B ≤ B') : PinTransportMajorized D order X i T rate B' := by
  obtain ⟨W,W₁,W₂,hW,hW₁,hW₂,hp⟩ := h
  exact ⟨W,W₁,W₂,fun x => (hW x).trans hB,fun x => (hW₁ x).trans hB,
    fun x => (hW₂ x).trans hB,hp⟩

open Filter in
/-- The compensated row error is smaller than the reciprocal stiffness. -/
theorem tail_threshold {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ b ≥ T, 2*(Real.exp (-a*Real.log b^6)*B) ≤ spinNoise b^2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (Tools.eventually_rpow_mul_exp_log_le_inv ha (show 0 < 2*B by positivity) 0 1
      (p := 6) (by decide))
  refine ⟨max T 1, le_max_right _ _, fun b hb => ?_⟩
  have h := hT b ((le_max_left _ _).trans hb)
  have hb' : 0 < b := by linarith [(le_max_right T 1).trans hb]
  rw [Real.rpow_zero, mul_one, Real.rpow_neg hb'.le, Real.rpow_one] at h
  rw [SpinPredictionBounds.noise_sq hb']
  linarith

variable {n L : ℕ} [NeZero L] {X : TorusChain}
  {R : PinRun n L} {bB : ℕ → ℝ} {J m : ℕ}
  {β M₀ T B S rate : ℝ} {Cfree : ℕ → Lattice → Lattice → ℝ}

/-- Assemble the uniform scale estimates with the available local rows and tensors. -/
theorem make_geometry (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hsc : LiftPreliminary.ScaleData n L X β M₀ T R.strength bB J m)
    (hm : m ≤ J) (hT : 1 ≤ T) (hTM : M₀ ≤ T)
    (hr : ∃ Ag : ℕ → ℝ, ∀ j, (R.grid j).IsRegular Ag)
    (hbudget : ∀ k ≤ m, ∀ i ≤ k, (∑ j ∈ Finset.Ico i k, (R.strength j)⁻¹) ≤
      S*(1+Real.log (bB i / bB k)))
    (hmatch : ∀ j < m, (R.lift j).strength = R.strength j)
    (hmajor : ∀ j < m, PinTransportMajorized (R.lift j) R.order X j R.transport rate B)
    (hpatch : ∀ j < m, PinPatchCoefficients (R.lift j) R.order X j)
    (hrows : ∀ i d, i+d ≤ m → ∀ x, ∑ y, |X.liftPred R.grid Cfree i d x y| ≤ B)
    (hgrad : ∀ i < m, ∃ P : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+1))) ℝ,
      X.liftGradPred R.grid Cfree i 1 = P * Matrix.of (gradKer (X.per (i+1)).step) ∧
      ∀ e, ∑ y, |P e y| ≤ 1/2)
    (htail : ∀ i < m, ∀ x, ∑ y, |clippedPred (R := R) (X := X) i x y -
        X.liftPred R.grid Cfree i 1 x y| ≤ spinNoise (R.strength i)^2) :
    RunGeometry R X J m Cfree bB rate B S := by
  obtain ⟨Ag,hr⟩ := hr
  refine ⟨⟨Ag,fun j hj => ⟨hr j,hsc.pos j hj.le⟩⟩,fun j hj => hT.trans (hsc.large j hj),
    hmatch,fun j hj => (hsc.ratio j hj).1,hmajor,hpatch,hrows,hgrad,htail,?_,?_,?_⟩
  · intro i j hij hj
    exact (one_le_div ((hsc.Bpos j hj).trans' zero_lt_one)).mpr
      (SpinPredictionBounds.remaining_anti hn hL (hsc.remaining i (hij.trans hj)).1
        (hsc.remaining j hj).1 hij)
  · intro i hi
    have h := (abs_le.mp (hsc.remaining i hi).2).1
    linarith [hsc.large i hi]
  · intro i j hij hj
    have h := hbudget j hj i hij
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro l hl
    exact SpinPredictionBounds.noise_sq (hsc.pos l ((Finset.mem_Ico.mp hl).2.le.trans
      (hj.trans hm)))

end SigmaModel.PinGrowthProof
