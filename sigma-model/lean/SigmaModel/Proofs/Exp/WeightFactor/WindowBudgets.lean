module

public import SigmaModel.Proofs.Exp.WeightFactor.ScalarReadout
public import SigmaModel.Proofs.Exp.WeightFactor.WindowPerturbation
public import SigmaModel.Proofs.Exp.WeightFactor.CorrectedMatrix

/-! # Common bounds and difference budgets on a restricted resolvent (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The row norm estimate, also for a zero-dimensional restriction. -/
theorem norm_le_rows {ι : Type} [Fintype ι] (D : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ x, ∑ y, |D x y| ≤ q) : ‖D‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun i => ∑ j, ‖D i j‖₊ : NNReal) : ℝ) ≤ q
  lift q to NNReal using hq
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using h i

/-- Restricted covariance and defect estimates from their full regional precision bounds. -/
theorem readWindow_difference {X Y X₀ : StepOn ℝ n G G'} (h : Common X Y)
    (hX₀ : RegionalAgreement X X₀) (B : Finset G') (m : Finset (Mark G G')) (S : Finset G)
    {c D a t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hA : IsWindowPrecision X.prec X.T.dist c D a X.range)
    (hA' : IsWindowPrecision Y.prec Y.T.dist c D a Y.range)
    (hAD : ∀ i j, |X.prec i j-Y.prec i j| ≤ t) (hDb : ∀ i j, |Y.prec i j| ≤ D)
    (v : ℝ) (hv : 0 ≤ v) :
    let N : ℝ := (X₀.free B m).card
    let M : ℝ := S.card
    let I := (min c 1)⁻¹
    ‖readCV X B m S v-readCV Y B m S v‖ ≤ M*(N^2*I^2)*t/(1+v) ∧
    ‖readUV X B m S v-readUV Y B m S v‖ ≤
      M*(N*(I+max 1 D*N^2*I^2))*t/(1+v) := by
  dsimp only
  let N : ℝ := (X₀.free B m).card
  let M : ℝ := S.card
  let I := (min c 1)⁻¹
  have hT : Y.T = X.T := by rw [h.same]
  have hr : Y.range = X.range := by rw [h.same]; rfl
  have hA'' : IsWindowPrecision Y.prec X.T.dist c D a X.range := by rw [← hT,← hr]; exact hA'
  have hV (x y : S) := window_decay_difference hA hA'' hc ht hAD hD hDb
    (X.free B m) v hv x y
  have hI : 0 ≤ I := inv_nonneg.mpr (le_min hc.le zero_le_one)
  have hv' : 0 < 1+v := by linarith
  have h₁ : 0 ≤ N^2*I^2*t/(1+v) := by positivity
  have h₂ : 0 ≤ N*(I+max 1 D*N^2*I^2)*t/(1+v) := by dsimp [N]; positivity
  constructor
  · refine (Bg.ChartEstimates.normMatrixOfEntryBound (K := N^2*I^2*t/(1+v))
      h₁ (A := readCV X B m S v-readCV Y B m S v) (fun x y => ?_)).trans_eq ?_
    · simp only [Matrix.sub_apply,readCV,Real.norm_eq_abs,hT,hr,← h.free]
      simpa only [hX₀.free,N,I] using (hV x y).1
    · rw [Fintype.card_coe]
      ring
  · refine (Bg.ChartEstimates.normMatrixOfEntryBound (K := N*(I+max 1 D*N^2*I^2)*t/(1+v))
      h₂ (A := readUV X B m S v-readUV Y B m S v) (fun x y => ?_)).trans_eq ?_
    · simp only [Matrix.sub_apply,readUV,Real.norm_eq_abs,hT,hr,← h.free]
      simpa only [hX₀.free,N,I] using (hV x y).2
    · rw [Fintype.card_coe]
      ring

/-- Scalar defect estimates used for both absolute and difference budgets. -/
theorem fixedScalar_abs (X : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) (x : S)
    {D : ℝ} (hD : 0 ≤ D)
    (hC : ∀ v ≥ 0, ‖readCV X B m S v‖ ≤ D/(1+v))
    (hU : ∀ v ≥ 0, ‖readUV X B m S v‖ ≤ 1/4/(1+v))
    (hi : ∀ k : ℕ, IntegrableOn (fun v =>
      (readCV X B m S v*(-readUV X B m S v)^(k+1)) x x) (Set.Ioi 0))
    (hs : Summable fun k : ℕ => ∫ v in Set.Ioi (0:ℝ),
      (readCV X B m S v*(-readUV X B m S v)^(k+1)) x x) :
    |fixedScalar X B m S x| ≤ |((n:ℝ)-1)/2| * (1/2+(D+1)*(D+1)*Real.pi) := by
  let Z : ℝ → Matrix S S ℝ := fun _ => 0
  have hZ (v : ℝ) (hv : 0 ≤ v) : ‖Z v‖ ≤ 1/4/(1+v) := by
    simp only [Z,norm_zero]; positivity
  have hZ' (v : ℝ) (hv : 0 ≤ v) : ‖Z v‖ ≤ D/(1+v) := by
    simp only [Z,norm_zero]; positivity
  have hCD (v : ℝ) (hv : 0 ≤ v) : ‖readCV X B m S v-Z v‖ ≤ (D+1)/(1+v) := by
    simp only [Z,sub_zero]
    exact (hC v hv).trans (by gcongr; linarith)
  have hUV (v : ℝ) (hv : 0 ≤ v) : ‖readUV X B m S v-Z v‖ ≤ (D+1)/(1+v) := by
    simp only [Z,sub_zero]
    exact (hU v hv).trans (by gcongr; linarith)
  have hzi (k : ℕ) : IntegrableOn (fun v => (Z v*(-Z v)^(k+1)) x x) (Set.Ioi 0) := by
    simp [Z]
  have hzs : Summable fun k : ℕ => ∫ v in Set.Ioi (0:ℝ), (Z v*(-Z v)^(k+1)) x x := by
    simp [Z]
  have H := scalar_integral_difference (readCV X B m S) Z (readUV X B m S) Z
    hD (by positivity) hZ' hU hZ hCD hUV x hi hzi hs hzs
  simp only [Z,neg_zero,zero_mul,Matrix.zero_apply,integral_zero,tsum_zero,sub_zero] at H
  have hu : ‖readUV X B m S 0‖ ≤ 1/4 := by simpa using hU 0 le_rfl
  have hL := scalar_log_difference (readUV X B m S 0) (0:Matrix S S ℝ) hu
    (by simp) x
  simp only [zero_pow (Nat.succ_ne_zero _),Matrix.zero_apply,mul_zero,tsum_zero,sub_zero] at hL
  unfold fixedScalar
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add (hL.trans (by linarith)) H)

end SigmaModel.WeightFactor
