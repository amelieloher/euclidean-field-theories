module

public import Phi44.Proofs.S1011.Cov.SliceCoordinates
public import Phi44.Proofs.S1011.Cov.SliceSampling
public import Phi44.Proofs.S1011.Cov.SpectralSymmetry

/-! The coordinate charts for the axis and diagonal directions chosen in
paper lines 3128–3133 and 3213–3217. -/

namespace Phi44.Proofs

open Filter MeasureTheory Finset

/-- Index zero denotes the first axis; each other index denotes the sum of
the first axis and that coordinate axis. -/
@[expose] public noncomputable def covariance_direction (j : Fin 4) : Fin 4 → ℝ :=
  if j = 0 then momentumUnit 0 else momentumUnit 0 + momentumUnit j

/-- The slice parameter in the direction selected by an index. -/
@[expose] public noncomputable def covariance_directionParameter (j : Fin 4) (p : Fin 4 → ℝ) : ℝ :=
  if j = 0 then p 0 else (p 0 + p j) / 2

/-- The integer Fourier frequency along a chosen slice. -/
@[expose] public def covariance_directionFrequency (j : Fin 4) (x : Site) : ℤ :=
  if j = 0 then x 0 else x 0 + x j

@[expose] public noncomputable def covariance_permuteMomentum (e : Equiv.Perm (Fin 4)) : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  (show (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) from
    { toFun := fun p i => p (e i)
      invFun := fun p i => p (e.symm i)
      left_inv := fun p => funext fun i => by simp only [e.apply_symm_apply]
      right_inv := fun p => funext fun i => by simp only [e.symm_apply_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

/-- The real momentum chart corresponding to a chosen axis or diagonal. -/
@[expose] public noncomputable def covariance_directionCoordinates (j : Fin 4) :
    ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  if j = 0 then covariance_axisCoordinates
  else covariance_diagCoordinates.trans (covariance_permuteMomentum (Equiv.swap 1 j))

private theorem swap_zero {j : Fin 4} (hj : j ≠ 0) : Equiv.swap (1 : Fin 4) j 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj)

private theorem axis_point_change (q : Fin 3 → ℝ) (t : ℝ) :
    axisSlicePoint q t = axisSlicePoint q 0 + t • momentumUnit 0 := by
  funext i
  fin_cases i <;> simp [axisSlicePoint, momentumUnit]

private theorem diag_point_change (q : Fin 3 → ℝ) (t : ℝ) :
    diagSlicePoint q t = diagSlicePoint q 0 + t • (momentumUnit 0 + momentumUnit 1) := by
  funext i
  fin_cases i <;> simp [diagSlicePoint, momentumUnit]

private theorem permute_unit (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    covariance_permuteMomentum e (momentumUnit i) = momentumUnit (e.symm i) := by
  funext j
  change momentumUnit i (e j) = momentumUnit (e.symm i) j
  simp only [momentumUnit, Pi.single_apply]
  by_cases h : j = e.symm i
  · rw [ite_eq_left h, h, e.apply_symm_apply]
    exact ite_eq_left rfl
  · have hh : e j ≠ i := fun hi => h (e.eq_symm_apply.mpr hi)
    rw [ite_eq_right h, ite_eq_right hh]

/-- Recover the slice parameter from a momentum in the chart. -/
public theorem covariance_direction_parameter_apply (j : Fin 4) (q : Fin 3 → ℝ) (t : ℝ) :
    covariance_directionParameter j (covariance_directionCoordinates j (q, t)) = t := by
  by_cases hj : j = 0
  · subst j
    rfl
  · simp only [covariance_directionParameter, covariance_directionCoordinates, ite_eq_right hj,
      ContinuousLinearEquiv.trans_apply, covariance_diagCoordinates_apply]
    change (diagSlicePoint q t (Equiv.swap 1 j 0) + diagSlicePoint q t (Equiv.swap 1 j j)) / 2 = t
    rw [swap_zero hj, Equiv.swap_apply_right]
    change (q 0 + t + (-q 0 + t)) / 2 = t
    ring

/-- Changing the line parameter moves in exactly its prescribed direction. -/
public theorem covariance_direction_chart_add (j : Fin 4) (q : Fin 3 → ℝ) (t u : ℝ) :
    covariance_directionCoordinates j (q, t + u) =
      covariance_directionCoordinates j (q, t) + u • covariance_direction j := by
  let E := covariance_directionCoordinates j
  have he : E (0, u) = u • covariance_direction j := by
    change covariance_directionCoordinates j (0, u) = _
    by_cases hj : j = 0
    · subst j
      simp only [covariance_directionCoordinates, covariance_direction, ite_true,
        covariance_axisCoordinates_apply]
      rw [axis_point_change]
      have hzero : axisSlicePoint 0 0 = 0 := by
        funext i
        fin_cases i <;> simp [axisSlicePoint]
      rw [hzero, zero_add]
    · simp only [covariance_directionCoordinates, covariance_direction, ite_eq_right hj,
        ContinuousLinearEquiv.trans_apply, covariance_diagCoordinates_apply]
      rw [diag_point_change]
      simp only [map_add, map_smul, permute_unit, Equiv.symm_swap, swap_zero hj,
        Equiv.swap_apply_left]
      have hzero : diagSlicePoint 0 0 = 0 := by
        funext i
        fin_cases i <;> simp [diagSlicePoint]
      rw [hzero, map_zero, zero_add]
  have hh : (q, t + u) = (q, t) + (0, u) := Prod.ext (add_zero q).symm rfl
  change E (q, t + u) = _
  rw [hh, map_add, he]

private theorem momentumDot_direction (x : Site) (p : Fin 4 → ℝ) (t : ℝ) (j : Fin 4) :
    momentumDot (p + t • covariance_direction j) x =
      momentumDot p x + (covariance_directionFrequency j x : ℝ) * t := by
  have hu (j : Fin 4) : ∑ i, (momentumUnit j i) * (x i : ℝ) = x j := by
    rw [sum_eq_single j]
    · simp only [momentumUnit, Pi.single_eq_same, one_mul]
    · intro i _ hi
      simp only [momentumUnit, Pi.single_eq_of_ne hi, zero_mul]
    · simp only [mem_univ, not_true_eq_false, false_implies]
  unfold momentumDot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  congr 1
  unfold covariance_direction covariance_directionFrequency
  split_ifs
  · rw [hu, mul_comm]
  · rw [Int.cast_add, mul_comm t]
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hu]

public theorem covariance_direction_phase (x : Site) (j : Fin 4) (q : Fin 3 → ℝ) (t : ℝ) :
    momentumDot (covariance_directionCoordinates j (q, t)) x =
      momentumDot (covariance_directionCoordinates j (q, 0)) x +
        (covariance_directionFrequency j x : ℝ) * t := by
  simpa only [zero_add] using
    (congrArg (fun p => momentumDot p x) (covariance_direction_chart_add j q 0 t)).trans
      (momentumDot_direction x _ t j)

/-- If x has largest and nonnegative first coordinate, each of the chosen
directions has a Fourier frequency of at least |x|/2. -/
public theorem covariance_directionFrequency_lower (x : Site) (j : Fin 4)
    (hx : ∀ i, 0 ≤ x i) (hx₀ : siteNorm x ≤ 2 * (x 0 : ℝ)) :
    siteNorm x / 2 ≤ (covariance_directionFrequency j x : ℝ) := by
  unfold covariance_directionFrequency
  split_ifs
  · linarith only [hx₀]
  · push_cast
    have hh : (0 : ℝ) ≤ x j := by exact_mod_cast hx j
    linarith only [hx₀, hh]

private theorem latticeSymbol_perm (e : Equiv.Perm (Fin 4)) (p : Fin 4 → ℝ) :
    latticeSymbol (covariance_permuteMomentum e p) = latticeSymbol p := by
  unfold latticeSymbol
  congr 1
  exact Equiv.sum_comp e (fun j => 1 - Real.cos (p j))

private theorem axis_symbol (q : Fin 3 → ℝ) (t : ℝ) :
    latticeSymbol (axisSlicePoint q t) =
      2 * ((1 - Real.cos t) + (1 - Real.cos (q 0)) + (1 - Real.cos (q 1)) + (1 - Real.cos (q 2))) := by
  rw [latticeSymbol, Fin.sum_univ_four]
  rfl

private theorem diag_symbol (q : Fin 3 → ℝ) (t : ℝ) :
    latticeSymbol (diagSlicePoint q t) =
      2 * ((1 - Real.cos (q 0 + t)) + (1 - Real.cos (-q 0 + t)) +
        (1 - Real.cos (q 1)) + (1 - Real.cos (q 2))) := by
  rw [latticeSymbol, Fin.sum_univ_four]
  rfl

/-- The dispersion on a line is affine in the one-dimensional dispersion,
with slope bounded by two. -/
public theorem covariance_direction_dispersion (j : Fin 4) (q : Fin 3 → ℝ) :
    ∃ B : ℝ, |B| ≤ 2 ∧ ∀ t u : ℝ,
      latticeSymbol (covariance_directionCoordinates j (q, t)) =
        latticeSymbol (covariance_directionCoordinates j (q, u)) +
          B * (covariance_realSliceOmega t - covariance_realSliceOmega u) := by
  by_cases hj : j = 0
  · subst j
    refine ⟨1, by norm_num, fun t u => ?_⟩
    simp only [covariance_directionCoordinates, ite_true, covariance_axisCoordinates_apply]
    simp only [axis_symbol, covariance_realSliceOmega]
    ring
  · refine ⟨2 * Real.cos (q 0), ?_, fun t u => ?_⟩
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    · simp only [covariance_directionCoordinates, ite_eq_right hj, ContinuousLinearEquiv.trans_apply,
        covariance_diagCoordinates_apply, latticeSymbol_perm]
      simp only [diag_symbol, covariance_realSliceOmega, Real.cos_add, Real.cos_neg, Real.sin_neg]
      ring

/-- The Poisson representation applies in all the directions chosen in line
3215, by permuting a spectral version in the diagonal charts. -/
public theorem covariance_direction_poisson {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G)
    (hS : ∀ G : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g G →
      (∀ᵐ q : Fin 3 → ℝ, IsPoissonSlice (fun t => G (axisSlicePoint q t)) True) ∧
      (∀ᵐ q : Fin 3 → ℝ, IsPoissonSlice (fun t => G (diagSlicePoint q t)) False))
    (hs : ∀ e s (x : Site), twoPoint g (covariance_signedPerm e s x) = twoPoint g x) (j : Fin 4) :
    ∀ᵐ q : Fin 3 → ℝ, IsPoissonSlice (fun t => G (covariance_directionCoordinates j (q, t))) (j = 0) := by
  by_cases hj : j = 0
  · subst j
    simpa only [covariance_directionCoordinates, ite_true, covariance_axisCoordinates_apply,
      eq_self_iff_true] using (hS G hG).1
  · have hG' := covariance_spectral_signedPerm hG (Equiv.swap 1 j) (fun _ => false)
      (hs (Equiv.swap 1 j) (fun _ => false))
    have h := (hS _ hG').2
    have hre (p : Fin 4 → ℝ) : covariance_signedPerm (Equiv.swap 1 j) (fun _ => false) p =
        covariance_permuteMomentum (Equiv.swap 1 j) p := rfl
    simpa only [covariance_directionCoordinates, ite_eq_right hj, ContinuousLinearEquiv.trans_apply,
      covariance_diagCoordinates_apply, hj, ite_false, hre] using h

end Phi44.Proofs
