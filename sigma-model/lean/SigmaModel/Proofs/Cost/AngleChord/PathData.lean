module

public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Cost.AngleChord.MomentLift
public import SigmaModel.Proofs.Cost.AngleChord.Amplitude
public import SigmaModel.Proofs.Tools.Place.Stencil

/-! The degree-one prediction on the history at L5005–L5018. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CostAngleChord

/-- Inputs to the short prediction path, with the scalar estimates already specialized
to its final stiffness. -/
structure PathData (n J l h : ℕ) (X : TorusChain) (g : ℕ → StepGrid)
    (β : ℝ) (b : ℕ → ℝ) (Ag : ℕ → ℝ) (p : ℝ≥0) (x : Lattice) where
  D : SpinPredictionData n 1 g b l
  hn : 3 ≤ n
  hk : l + h ≤ J
  compat : X.IsCompatible g J
  regular : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i
  lawful : ∀ i < J, (g i).IsLawful
  hp : 2 ≤ (p : ℝ)
  r : ℝ
  hr : 0 < r
  A : ℝ
  hA : 0 ≤ A
  C : ℝ
  hC : 0 ≤ C
  Cpar : ℝ
  hCpar : 0 ≤ Cpar
  Cz : ℝ
  hCz : 0 ≤ Cz
  zBound : ∀ m ≤ h, |D.amplitude m x| ≤ 1 + A
  zDiff : ∀ m < h, |D.amplitude m x - D.amplitude (m + 1) x| ≤ Cz * r
  evalBound : ∀ m ≤ h, ∀ v : Config (X.Grp (l + m)) n,
    ‖D.eval (X.per (l + m)) m x v‖ ≤ A
  initial : ∀ v : Config (X.Grp l) n,
    D.eval (X.per l) 0 x v = harmonic 1 (v ((X.per l).proj x))
  close : ∀ m ≤ h,
    SpinLpLe (X.locMarginal g b β (l + m)) p
      (D.eval (X.per (l + m)) m x -
        fun v => harmonic 1 (v ((X.per (l + m)).proj (ancestor g l x m)))) (C * r)
  bias : ∀ m < h,
    SpinLpLe (X.locMarginal g b β (l + m + 1)) p
      (fun v => ∫ u, D.defect X m x u v ∂X.locBelow g b β (l + m) v) (C * r ^ 2)
  parent : ∀ (m : ℕ) (hm : m < h),
    let i : Fin J := ⟨l + m, by omega⟩
    eLpNorm (fun v : X.LocHistory J n =>
      (v i.castSucc ((X.per i).proj (ancestor g l x m)) : Amb n) -
      v i.succ ((X.per i).blockOf (g i) (X.per (i + 1))
        ((X.per i).proj (ancestor g l x m)))) (p : ℝ≥0∞)
      (X.locHistoryLaw g b β J) ≤ ENNReal.ofReal (Cpar * r)

namespace PathData

variable {n J l h : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {β : ℝ}
  {b : ℕ → ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {x : Lattice}
  (R : PathData n J l h X g β b Ag p x)

@[expose] noncomputable def μ (_R : PathData n J l h X g β b Ag p x) :
    Measure (X.LocHistory J n) := X.locHistoryLaw g b β J

instance : IsProbabilityMeasure R.μ :=
  (LocHistoryMarginals.proof n R.hn g Ag b β J X R.compat R.regular).1

/-- The central harmonic at relative depth m. -/
@[expose] noncomputable def centre (_R : PathData n J l h X g β b Ag p x)
    (m : ℕ) (v : Config (X.Grp (l + m)) n) : Tensor n 1 :=
  harmonic 1 (v ((X.per (l + m)).proj (ancestor g l x m)))

theorem centre_measurable (m : ℕ) : Measurable (R.centre m) :=
  (measurable_harmonic 1).comp (continuous_subtype_val.measurable.comp (measurable_pi_apply _))

theorem centre_norm (m : ℕ) (v : Config (X.Grp (l + m)) n) : ‖R.centre m v‖ = 1 := by
  rw [centre, harmonic_one_eq, LinearIsometryEquiv.norm_map]
  simp

theorem eval_measurable (m : ℕ) (hm : m ≤ h) : Measurable (R.D.eval (X.per (l + m)) m x) := by
  have H := (R.close m hm).1.measurable.add (R.centre_measurable m)
  change Measurable (R.D.eval (X.per (l + m)) m x - R.centre m + R.centre m) at H
  rwa [sub_add_cancel] at H

/-- Weighted tests, extended by zero off the path interval. -/
@[expose] noncomputable def test (i : Fin (J + 1)) (v : Config (X.Grp i) n) : Tensor n 1 :=
  if l ≤ i.val ∧ i.val ≤ l + h then
    R.D.amplitude (i.val - l) x • R.D.eval (X.per i) (i.val - l) x v else 0

theorem test_at (m : ℕ) (hm : m ≤ h) (v : Config (X.Grp (l + m)) n) :
    R.test ⟨l + m, by have := R.hk; omega⟩ v =
      R.D.amplitude m x • R.D.eval (X.per (l + m)) m x v := by
  simp only [test, Fin.val_mk, Nat.add_sub_cancel_left, ite_eq_left (show l ≤ l + m ∧
    l + m ≤ l + h from ⟨by omega, by omega⟩)]

theorem test_measurable (i : Fin (J + 1)) : Measurable (R.test i) := by
  rcases i with ⟨i, hi⟩
  by_cases hmem : l ≤ i ∧ i ≤ l + h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hmem.1
    have hm : m ≤ h := by omega
    have he : R.test ⟨l + m, hi⟩ = R.D.amplitude m x •
        R.D.eval (X.per (l + m)) m x := funext (R.test_at m hm)
    rw [he]
    exact (R.eval_measurable m hm).const_smul (R.D.amplitude m x)
  · have he : R.test ⟨i, hi⟩ = fun _ => 0 := by
      funext v
      simp only [test, Fin.val_mk, ite_eq_right hmem]
    rw [he]
    exact measurable_const

theorem test_bound (i : Fin (J + 1)) (v : Config (X.Grp i) n) :
    ‖R.test i v‖ ≤ (1 + R.A) * R.A := by
  rcases i with ⟨i, hi⟩
  by_cases hmem : l ≤ i ∧ i ≤ l + h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hmem.1
    have hm : m ≤ h := by omega
    rw [R.test_at m hm, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (R.zBound m hm) (R.evalBound m hm v) (norm_nonneg _)
      (by linarith [R.hA])
  · simp only [test, Fin.val_mk, ite_eq_right hmem, norm_zero]
    exact mul_nonneg (by linarith [R.hA]) R.hA

/-- The Bayes mean of a weighted adjacent defect. -/
@[expose] noncomputable def mean (i : Fin J) (v : Config (X.Grp (i + 1)) n) : Tensor n 1 :=
  ∫ u, R.test i.castSucc u - R.test i.succ v ∂X.locBelow g b β i v

theorem mean_at (m : ℕ) (hm : m < h) (v : Config (X.Grp (l + m + 1)) n) :
    R.mean ⟨l + m, by have := R.hk; omega⟩ v =
      R.D.amplitude m x •
        ∫ u, R.D.defect X m x u v ∂X.locBelow g b β (l + m) v := by
  rw [← integral_smul]
  unfold mean
  congr 1
  funext u
  change R.test ⟨l + m, by have := R.hk; omega⟩ u -
    R.test ⟨l + (m + 1), by have := R.hk; omega⟩ v =
    R.D.amplitude m x • R.D.defect X m x u v
  rw [R.test_at m hm.le, R.test_at (m + 1) hm]
  have hz : R.D.amplitude (m + 1) x = R.D.amplitude m x * R.D.factor m x := by
    simp only [SpinPredictionData.amplitude, Finset.prod_range_succ]
  rw [hz, SpinPredictionData.defect, smul_sub, mul_smul]
  rfl

end PathData

end SigmaModel.CostAngleChord
