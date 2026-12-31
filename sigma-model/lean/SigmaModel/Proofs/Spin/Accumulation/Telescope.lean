module

public import SigmaModel.Proofs.Spin.Accumulation.Array
public import SigmaModel.Proofs.Spin.Accumulation.VarianceIdentity
public import SigmaModel.Proofs.Spin.SameAncestor.SumCovariance
public import SigmaModel.Proofs.Spin.SameAncestor.LinearMoments
public import SigmaModel.Proofs.Spin.Prediction.PeriodTests
public import SigmaModel.Proofs.Spin.Means.MomentCalculus

/-! The conditional variance telescope for `SpinVarianceAccumulation`, L3747–L3755. -/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory ProbabilityTheory SpinPredictionBounds SpinSameAncestor
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {n m : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}
  {X : TorusChain} {D : SpinPredictionData n 1 g b 0}

/-- The degree-one weighted prediction test at each level. -/
@[expose] def predSum (D : SpinPredictionData n 1 g b 0) (X : TorusChain)
    (u : Lattice →₀ ℝ) (s : ℝ) (i : ℕ) : Config (X.Grp (0+i)) n → Tensor n 1 :=
  fun q => ∑ x ∈ u.support, (u x * (D.amplitude i x/s)) • D.eval (X.per (0+i)) i x q

theorem predSum_bounded {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    (ht : SpinPredictionTests C B m A d D) (_hA : 0 ≤ A) {i : ℕ} (hi : i ≤ m)
    (u : Lattice →₀ ℝ) (s W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ x ∈ u.support, |D.amplitude i x/s| ≤ W) :
    StronglyMeasurable (predSum D X u s i) ∧
      ∀ q, ‖predSum D X u s i q‖ ≤ mass u * W * A := by
  have hf (x : Lattice) :
      StronglyMeasurable (D.eval (X.per (0+i)) i x) :=
    eval_measurable _ _ _ (ht i (by omega) x).2.2.2.1
  refine ⟨?_, fun q => ?_⟩
  · have h := Finset.stronglyMeasurable_sum u.support
      (fun x _ => (hf x).const_smul (u x * (D.amplitude i x/s)))
    convert h using 1
    funext q
    simp [predSum,Finset.sum_apply,Pi.smul_apply]
  · calc
      _ ≤ ∑ x ∈ u.support, |u x| * W * A := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_mul,mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hw x hx) ((ht i (by omega) x).2.2.2.2.2.2.2 _).1
            (norm_nonneg _) hW) (abs_nonneg _)
      _ = _ := by rw [mass,Finsupp.sum,Finset.sum_mul,Finset.sum_mul]

/-- Finite linearity of a fibre average with a different scalar at the next level. -/
theorem sum_defect_integral {S I E : Type} [MeasurableSpace S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure S) [IsProbabilityMeasure μ]
    (U : Finset I) (w a : I → ℝ) (f : I → S → E) (v : I → E)
    (hf : ∀ x ∈ U, Integrable (f x) μ) :
    (∫ q, ∑ x ∈ U, w x • f x q ∂μ) - ∑ x ∈ U, (w x*a x) • v x =
      ∑ x ∈ U, w x • ∫ q, (f x q-a x • v x) ∂μ := by
  rw [integral_finsetSum U (f := fun x q => w x • f x q) (fun x hx => (hf x hx).smul _)]
  simp only [integral_smul,← Finset.sum_sub_distrib,← smul_smul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_sub (hf x hx) (integrable_const _), integral_const,probReal_univ,one_smul,
    smul_sub]

private theorem predSum_defect_eq {i : ℕ} (u : Lattice →₀ ℝ) (s : ℝ)
    (V : Config (X.Grp (0+i+1)) n)
    (hπ : IsProbabilityMeasure (X.locBelow g b β (0+i) V))
    (hF : ∀ x ∈ u.support, Integrable (D.eval (X.per (0+i)) i x)
      (X.locBelow g b β (0+i) V)) :
    (∫ q, predSum D X u s i q ∂X.locBelow g b β (0+i) V) -
        predSum D X u s (i+1) V =
    ∑ x ∈ u.support, (u x*(D.amplitude i x/s)) •
      ∫ q, D.defect X i x q V ∂X.locBelow g b β (0+i) V := by
  let := hπ
  have h := sum_defect_integral (X.locBelow g b β (0+i) V) u.support
    (fun x => u x*(D.amplitude i x/s)) (D.factor i)
    (D.eval (X.per (0+i)) i) (fun x => D.eval (X.per (0+i+1)) (i+1) x V) hF
  unfold SpinPredictionData.defect
  rw [← h]
  unfold predSum
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  rw [SpinPredictionData.amplitude,Finset.prod_range_succ]
  rw [SpinPredictionData.amplitude]
  ring

/-- The Bayes mean of the weighted sum differs from the next weighted sum
by the signed sum of the one-step defects. -/
theorem predSum_mean_error {C : ℕ → Lattice → Lattice → ℝ} {A M : ℝ} {d : ℕ}
    (ht : SpinPredictionTests C B m A d D)
    (hmom : SpinPredictionMoments C B m β 2 M A X D)
    {U : ℕ → ℝ} {i : ℕ} (hi : i < m) (u : Lattice →₀ ℝ) (s : ℝ) (hA : 0 ≤ A)
    (hb : 0 ≤ b (0+i)) (hw : ∀ x ∈ u.support, |D.amplitude i x/s| ≤ U i)
    (hπ : ∀ V : Config (X.Grp (0+i+1)) n, IsProbabilityMeasure (X.locBelow g b β (0+i) V)) :
    SpinLpLe (X.locMarginal g b β (0+i+1)) 2
      (fun V => (∫ q, predSum D X u s i q ∂X.locBelow g b β (0+i) V) -
        predSum D X u s (i+1) V) (mass u * U i * A * (b (0+i))^(-M)) := by
  have hF (x : Lattice) (V : Config (X.Grp (0+i+1)) n) :
      Integrable (D.eval (X.per (0+i)) i x) (X.locBelow g b β (0+i) V) := by
    let := hπ V
    refine Integrable.of_bound
      (eval_measurable _ _ _ (ht i (by omega) x).2.2.2.1).aestronglyMeasurable
      A (ae_of_all _ fun q => ?_)
    exact ((ht i (by omega) x).2.2.2.2.2.2.2 _).1
  have hstep (x : Lattice) := (hmom i (by omega) x).2.2.2.1 (by omega)
  have h := spinLpLe_sum (X.locMarginal g b β (0+i+1)) (p := 2) (by norm_num)
    u.support (fun x => u x*(D.amplitude i x/s))
    (fun x V => ∫ q, D.defect X i x q V ∂X.locBelow g b β (0+i) V)
    (fun _ => A*(b (0+i))^(-M)) (fun _ _ => mul_nonneg hA (Real.rpow_nonneg hb _))
      (fun x _ => hstep x)
  have he (V : Config (X.Grp (0+i+1)) n) :=
    predSum_defect_eq (D := D) u s V (hπ V) (fun x _ => hF x V)
  simp_rw [he]
  refine ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc
    _ ≤ ∑ x ∈ u.support, |u x| * U i*(A*(b (0+i))^(-M)) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x hx)
        (abs_nonneg _)) (mul_nonneg hA (Real.rpow_nonneg hb _))
    _ = _ := by
      rw [mass,Finsupp.sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- An approximation at each conditional step gives a scalar telescope. -/
theorem sum_telescope (f e d : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, |f i - f (i+1) - e i| ≤ d i) :
    |f 0 - f m - ∑ i ∈ Finset.range m, e i| ≤ ∑ i ∈ Finset.range m, d i := by
  have he : f 0 - f m = ∑ i ∈ Finset.range m, (f i-f (i+1)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,← ih (fun i hi => h i (by omega))]; ring
  rw [he,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i
    (Finset.mem_range.mp hi))

end

end SigmaModel.SpinAccumulation


