module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Lift.MomentDerivative.Expansion
public import SigmaModel.Proofs.Lift.ProductError.Columns

/-! # Linearity of the accumulated history score (L7553–L7573). -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PointReturn

open Bg Tools Classical

private theorem derivative_mulVec {G H : Type} [Fintype G] [Fintype H] {n : ℕ}
    {U : LiftKernel G H n} (hU : LiftSmoothKernel U) (a : LiftLabel G n)
    (c : LiftLabel H n → ℝ) (q : Config G n) (V : Config H n) :
    liftBasisDeriv a (fun p => (U p V *ᵥ c) a) q =
      ∑ d, c d * liftBasisDeriv a (fun p => U p V a d) q := by
  classical
  choose F hF hEq using fun d => smoothKernel_coeff_smooth hU a d
  let f (d : LiftLabel H n) (p : G → Amb n) := F d (p, ambientConfig V)
  have hf (d : LiftLabel H n) : Differentiable ℝ (f d) :=
    ((hF d).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have he : (fun p => (U p V *ᵥ c) a) =
      fun p => (fun z => ∑ d, c d * f d z) (ambientConfig p) := by
    funext p
    simp [Matrix.mulVec, dotProduct, f, hEq, mul_comm]
  have he' (d : LiftLabel H n) : (fun p => U p V a d) =
      fun p => f d (ambientConfig p) := funext fun p => (hEq d p V).symm
  rw [he, liftBasisDeriv_eq_rotDeriv a (Differentiable.fun_sum fun d _ =>
    (hf d).const_mul _)]
  simp_rw [he', liftBasisDeriv_eq_rotDeriv a (hf _)]
  unfold rotDeriv
  rw [fderiv_fun_sum (fun d _ => (hf d _).const_mul _)]
  simp only [fderiv_const_mul (hf _ _), sum_apply, smul_apply, smul_eq_mul]

/-- The score is linear in the frozen outgoing array, even for a nonsmooth potential. -/
theorem jointDiv_columns {G H : Type} [Fintype G] [Fintype H] {n : ℕ}
    {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (D : Config G n → Config H n → ℝ) (c : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) :
    liftJointDiv D U c q V = ∑ d, c d * liftJointDiv D U (Pi.single d 1) q V := by
  classical
  have hsingle (d : LiftLabel H n) :
      liftJointDiv D U (Pi.single d 1) q V =
        (∑ a, (U q V a d * liftBasisDeriv a (fun p => D p V) q -
          liftBasisDeriv a (fun p => U p V a d) q)) + liftBasisDeriv d (D q) V := by
    unfold liftJointDiv liftDiv
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hsingle]
  unfold liftJointDiv liftDiv
  dsimp only
  simp_rw [derivative_mulVec hU]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (f := fun a d => U q V a d * c d *
    liftBasisDeriv a (fun p => D p V) q)]
  rw [Finset.sum_comm (f := fun a d => c d * liftBasisDeriv a (fun p => U p V a d) q)]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  ring

variable {X : TorusChain} {n L J i : ℕ} [NeZero L]

/-- Expand a finite product acting on a variable array into its fixed columns. -/
theorem liftedArray_columns (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    {h : ℕ} (hh : h ≤ i) (A : LiftLabel (X.Grp i) n → ℝ) :
    X.pointLiftedArray D q h i hh A =
      ∑ a, A a • X.pointLiftedArray D q h i hh (Pi.single a 1) := by
  classical
  have he : A = ∑ a, A a • Pi.single a 1 := by
    funext a
    simp [Pi.single_apply]
  conv_lhs => rw [he]
  unfold TorusChain.pointLiftedArray
  generalize (show i = h + (i-h) by omega) = e
  have hc {j k : ℕ} (e : j = k) (M : Matrix (LiftLabel (X.Grp h) n)
      (LiftLabel (X.Grp k) n) ℝ) (A : LiftLabel (X.Grp j) n → ℝ) :
      M *ᵥ cast (congrArg (fun z => LiftLabel (X.Grp z) n → ℝ) e)
        (∑ a, A a • Pi.single a 1) =
        ∑ a, A a • M *ᵥ cast (congrArg (fun z => LiftLabel (X.Grp z) n → ℝ) e)
          (Pi.single a 1) := by
    subst k
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
  exact hc e _ A

/-- The error of the variable input is the sum of the column errors times its amplitudes. -/
theorem errors_columns (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (hi : i ≤ J) (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel X k)) (q : X.LocHistory J n) :
    X.pointLiftErrors g b β D i hi A q =
      ∑ h : Fin i, ∑ a, A q a * X.liftHistoryError (J := J) D g b β ⟨h.val, by omega⟩
        (fun z => X.pointLiftedArray D z (h.val+1) i (by omega) (Pi.single a 1)) q := by
  classical
  unfold TorusChain.pointLiftErrors
  apply Finset.sum_congr rfl
  intro h _
  simp only [TorusChain.liftHistoryError, TorusChain.liftError]
  rw [jointDiv_columns (hs h h.isLt)]
  rw [liftedArray_columns D q (by omega)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← jointDiv_columns (hs h h.isLt)]

private theorem fixedScore_continuous {G H : Type} [Fintype G] [Fintype H]
    {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : LiftMomentDerivativeAux.Smooth D)
    (d : LiftLabel H n) :
    Continuous (fun z : Config G n × Config H n => liftJointDiv D U (Pi.single d 1) z.1 z.2) :=
  (LiftMomentDerivativeAux.jointDiv_smooth hU (Pi.single d 1) hD).continuous

private theorem weighted_measurable {I Ω P : Type} [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace P] (A : Ω → I → ℝ) (hA : Measurable A)
    (C : I → P → ℝ) (hC : ∀ d, Measurable (C d)) (z : Ω → P) (hz : Measurable z) :
    Measurable (fun x => ∑ d, A x d * C d (z x)) :=
  Finset.measurable_sum _ fun d _ => ((measurable_pi_apply d).comp hA).mul ((hC d).comp hz)

private theorem variableScore_measurable {G H Ω : Type} [Fintype G] [Fintype H]
    [MeasurableSpace Ω] {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : LiftMomentDerivativeAux.Smooth D)
    (A : Ω → LiftLabel H n → ℝ) (hA : Measurable A)
    (q : Ω → Config G n) (V : Ω → Config H n) (hq : Measurable q) (hV : Measurable V) :
    Measurable (fun z => liftJointDiv D U (A z) (q z) (V z)) := by
  let C (d : LiftLabel H n) (z : Config G n × Config H n) :=
    liftJointDiv D U (Pi.single d 1) z.1 z.2
  have he : (fun z => liftJointDiv D U (A z) (q z) (V z)) =
      fun z => ∑ d, A z d * C d (q z, V z) :=
    funext fun z => jointDiv_columns hU _ _ _ _
  rw [he]
  have hC (d : LiftLabel H n) : Measurable (C d) :=
    (fixedScore_continuous hU hD d).measurable
  exact weighted_measurable A hA C hC (fun z => (q z, V z)) (hq.prodMk hV)

/-- The score of a single column at one lower level of the history. -/
@[expose] noncomputable def columnScore (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (hi : i ≤ J) (h : Fin i) (a : LiftLabel (X.Grp i) n)
    (q : X.LocHistory J n) : ℝ :=
  X.liftHistoryError D g b β (⟨h.val, by omega⟩ : Fin J)
    (fun z => X.pointLiftedArray D z (h.val+1) i (by omega) (Pi.single a 1)) q

/-- A column score is measurable, from smoothness of the reverse density and finite lifts. -/
theorem column_measurable (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    (Cgrid : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (hi : i ≤ J) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular Cgrid ∧ 0 < b k)
    (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel X k))
    (h : Fin i) (a : LiftLabel (X.Grp i) n) :
    Measurable (columnScore D g b β hi h a) := by
  unfold columnScore
  let k : Fin J := ⟨h.val, by omega⟩
  let v := LiftProductError.column (J := J) D a (h.val+1)
  have hv : Measurable v := (LiftProductError.column_future D a hs (by omega)).1
  have hEq (q : X.LocHistory J n) :
      X.pointLiftedArray D q (h.val+1) i (by omega) (Pi.single a 1) = v q := by
    simp [v, LiftProductError.column, TorusChain.pointLiftedArray, show h.val+1 ≤ i by omega]
  have hD := LiftMomentDerivativeAux.reverse_smooth hn X g Cgrid b β h.val
    (fun l hl => hr l (by omega))
  simp only [TorusChain.liftHistoryError, TorusChain.liftError, hEq]
  exact variableScore_measurable (hs h h.isLt) hD v hv
    (fun q => q k.castSucc) (fun q => q k.succ)
    (measurable_pi_apply _) (measurable_pi_apply _)

private theorem sum_eLpNorm {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    (μ : Measure Ω) (p : ℝ≥0∞) (hp : 1 ≤ p) (f : K → Ω → ℝ) :
    eLpNorm (fun q => ∑ k, f k q) p μ ≤ ∑ k, eLpNorm (f k) p μ := by
  have he : (∑ k, f k) = fun q => ∑ k, f k q := by
    funext q
    exact Finset.sum_apply q _ _
  rw [← he]
  exact eLpNorm_sum_le hp

/-- A finite array of column errors, with deterministic sitewise amplitude bounds,
gives an Lᵖ bound on the accumulated score. -/
theorem score_moments (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    (Cgrid : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (hi : i ≤ J) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular Cgrid ∧ 0 < b k)
    (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel X k))
    (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ) (hA : Measurable A)
    (u : X.Grp i → ℝ) (hu : ∀ q a, ‖A q a‖ ≤ u a.1)
    (p : ℝ) (hp : 1 ≤ p) (μ : Measure (X.LocHistory J n))
    (c : Fin i → ℝ) (hc : ∀ h, 0 ≤ c h)
    (hcol : ∀ (h : Fin i) (a : LiftLabel (X.Grp i) n),
      MemLp (columnScore D g b β hi h a) (ENNReal.ofReal p) μ ∧
      eLpNorm (columnScore D g b β hi h a) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (c h)) :
    let E := X.pointLiftErrors g b β D i hi A
    Measurable E ∧ MemLp E (ENNReal.ofReal p) μ ∧
      eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
        ((Fintype.card (RotPlane n) : ℝ) * (∑ y, |u y|) * ∑ h, c h) := by
  let f := columnScore (X := X) D g b β hi
  let v := fun h a q => A q a * f h a q
  let E := X.pointLiftErrors g b β D i hi A
  have he : E = fun q => ∑ h, ∑ a, v h a q :=
    funext (errors_columns D g b β hi A hs)
  have hm (h : Fin i) (a : LiftLabel (X.Grp i) n) : Measurable (v h a) :=
    ((measurable_pi_apply a).comp hA).mul (column_measurable D g Cgrid b β hi hn hr hs h a)
  have hb (h : Fin i) (a : LiftLabel (X.Grp i) n) (q : X.LocHistory J n) :
      ‖v h a q‖ ≤ |u a.1| * ‖f h a q‖ := by
    rw [show v h a q = _ from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hu q a).trans (le_abs_self _)) (norm_nonneg _)
  have hLp (h : Fin i) (a : LiftLabel (X.Grp i) n) :
      MemLp (v h a) (ENNReal.ofReal p) μ :=
    (hcol h a).1.of_le_mul (hm h a).aestronglyMeasurable (.of_forall (hb h a))
  have hnorm (h : Fin i) (a : LiftLabel (X.Grp i) n) :
      eLpNorm (v h a) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (|u a.1| * c h) := by
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm h a).aestronglyMeasurable
      (.of_forall (hb h a)) _).trans (mul_le_mul_right (hcol h a).2 _)
  intro E'
  change Measurable E ∧ MemLp E _ μ ∧ eLpNorm E _ μ ≤ _
  rw [he]
  refine ⟨Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun a _ => hm h a,
    memLp_finsetSum _ fun h _ => memLp_finsetSum _ fun a _ => hLp h a, ?_⟩
  calc
    _ ≤ ∑ h, eLpNorm (fun q => ∑ a, v h a q) (ENNReal.ofReal p) μ :=
      sum_eLpNorm μ _ (ENNReal.one_le_ofReal.mpr hp) _
    _ ≤ ∑ h : Fin i, ∑ a : LiftLabel (X.Grp i) n, ENNReal.ofReal (|u a.1| * c h) := by
      apply Finset.sum_le_sum
      intro h _
      exact (sum_eLpNorm μ _ (ENNReal.one_le_ofReal.mpr hp) (v h)).trans
        (Finset.sum_le_sum fun a _ => hnorm h a)
    _ = _ := by
      have hs (h : Fin i) :
          (∑ a : LiftLabel (X.Grp i) n, |u a.1| * c h) =
            (Fintype.card (RotPlane n) : ℝ) * (∑ y, |u y|) * c h := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (hc _))]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _) (hc h))]
      congr 1
      simp_rw [hs, ← Finset.mul_sum]

end SigmaModel.PointReturn
