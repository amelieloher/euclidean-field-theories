module

public import KPZ.Statements.Sec05.Comparison
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Restricting a test to an ordered subset of positions

The star norm estimate justifying the permutations and constant extensions
in Step 3 of the proof of Proposition 5.15.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Interval

private noncomputable def select {n m : ℕ} (e : Fin n ↪ Fin m) :
    (Fin m → Plane) →L[ℝ] (Fin n → Plane) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

private theorem select_apply {n m : ℕ} (e : Fin n ↪ Fin m) (X : Fin m → Plane) (i : Fin n) :
    select e X i = X (e i) := rfl

private theorem select_single {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) :
    (select e).comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => Plane) (e i)) =
      ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i := by
  apply ContinuousLinearMap.ext
  intro x
  funext j
  change Pi.single (M := fun _ : Fin m => Plane) (e i) x (e j) =
    Pi.single (M := fun _ : Fin n => Plane) i x j
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (show e j ≠ e i from fun he => h (e.injective he)),
      Pi.single_eq_of_ne h]

private theorem select_single_other {n m : ℕ} (e : Fin n ↪ Fin m) (j : Fin m)
    (hj : j ∉ Set.range e) :
    (select e).comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => Plane) j) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  change Pi.single (M := fun _ : Fin m => Plane) j x (e i) = 0
  exact Pi.single_eq_of_ne (fun he => hj ⟨i, he⟩) _

/-- Keeping an ordered subset of coordinates can only decrease the star norm. -/
public theorem starNorm_select {l : ℝ≥0∞} {n m : ℕ} (e : Fin n ↪ Fin m)
    {g : (Fin n → Plane) → ℝ} (hg : ContDiff ℝ 1 g) :
    starNorm l (fun X => g (fun i => X (e i))) ≤ starNorm l g := by
  classical
  have he (X : Fin m → Plane) : (fun i => X (e i)) = select e X := rfl
  simp only [he]
  have hd (X : Fin m → Plane) : fderiv ℝ (fun X => g (select e X)) X =
      (fderiv ℝ g (select e X)).comp (select e) :=
    ((hg.differentiable (by norm_num) (select e X)).hasFDerivAt.comp X
      (select e).hasFDerivAt).fderiv
  unfold starNorm
  apply add_le_add
  · exact iSup_le fun X => le_iSup (fun Y => ‖g Y‖ₑ) (select e X)
  · apply iSup_le
    intro X
    rw [hd]
    let F (i : Fin m) :=
      ‖((fderiv ℝ g (select e X)).comp (select e)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin m => Plane) i)‖ ^ 2
    have hsum : ∑ i, F i = ∑ i : Fin n,
        ‖(fderiv ℝ g (select e X)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)‖ ^ 2 := by
      calc
        _ = ∑ i ∈ Finset.univ.map e, F i := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hr : j ∉ Set.range e := by
            rintro ⟨i, rfl⟩
            exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          simp only [F, ContinuousLinearMap.comp_assoc, select_single_other e j hr,
            ContinuousLinearMap.comp_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        _ = _ := by
          rw [Finset.sum_map]
          simp only [F, ContinuousLinearMap.comp_assoc, select_single]
    have ht : (∑ i, torusNorm l (select e X i)) ≤ ∑ j, torusNorm l (X j) := by
      simp only [select_apply]
      rw [← Finset.sum_map (f := fun j => torusNorm l (X j))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        Metric.infDist_nonneg
    change ENNReal.ofReal (Real.sqrt (∑ i, F i)) /
      ENNReal.ofReal (1 + ∑ i, torusNorm l (X i)) ≤ _
    rw [hsum]
    refine le_trans ?_ (le_iSup _ (select e X))
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (add_le_add_right ht 1)) _

public theorem contDiff_select {n m : ℕ} (e : Fin n ↪ Fin m)
    {g : (Fin n → Plane) → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun X : Fin m → Plane => g (fun i => X (e i))) :=
  hg.comp (select e).contDiff

public theorem periodic_select {l : ℝ≥0∞} {n m : ℕ} (e : Fin n ↪ Fin m)
    {g : (Fin n → Plane) → ℝ} (hg : IsPeriodicTest l g) :
    IsPeriodicTest l (fun X : Fin m → Plane => g (fun i => X (e i))) := by
  intro β hβ X
  exact hg (fun i => β (e i)) (fun i => hβ (e i)) (fun i => X (e i))

/-- The star norm scales by the absolute value of a scalar. -/
public theorem starNorm_const_mul {l : ℝ≥0∞} {n : ℕ} (a : ℝ)
    {g : (Fin n → Plane) → ℝ} (hg : ContDiff ℝ 1 g) :
    starNorm l (fun X => a * g X) = ENNReal.ofReal |a| * starNorm l g := by
  classical
  unfold starNorm
  rw [mul_add, ENNReal.mul_iSup, ENNReal.mul_iSup]
  congr 1
  · apply congrArg iSup
    funext X
    rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
      ← Real.enorm_eq_ofReal_abs (g X)]
  · apply congrArg iSup
    funext X
    have hr : fderiv ℝ (fun X => a * g X) X = a • fderiv ℝ g X :=
      fderiv_const_mul (hg.differentiable (by norm_num) X) a
    rw [hr]
    simp only [ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs, mul_pow,
      ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv, mul_assoc]

/-- Put a specified ordered pair of distinct positions into slots zero and one. -/
public theorem pair_permutation {n : ℕ} {a b : Fin (n+2)} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin (n+2)), σ 0 = a ∧ σ 1 = b := by
  classical
  let e := Equiv.swap 0 a
  let c := e b
  have hc : (0 : Fin (n+2)) ≠ c := by
    intro h
    apply hab
    exact e.injective (by simpa [e, c] using h)
  have h01 : (0 : Fin (n+2)) ≠ 1 := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  refine ⟨(Equiv.swap 1 c).trans e, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne h01 hc, e]
  · simp [e, c]

end KPZ.Interval
