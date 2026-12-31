module

public import SigmaModel.Proofs.Step.FormalBounds.ModuleCurve
public import SigmaModel.Proofs.Step.FormalBounds.WickDifference

/-!
# Polynomial dependence of Wick expectation on the covariance (L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open MvPolynomial

variable {X X' : Type}

private theorem heat_cov_add (n : ℕ) (C D : X → X → ℝ) (p : WickPolynomial X X') :
    gramHeat n (fun x y => C x y + D x y) p = gramHeat n C p + gramHeat n D p := by
  have h := heat_cov_sub n (fun x y => C x y + D x y) C p
  simp only [add_sub_cancel_left] at h
  exact eq_add_of_sub_eq' h

private theorem legCov_scale (C : X → X → ℝ) (t : ℝ) (a b : Leg X X') :
    legCov (fun x y => t * C x y) a b = t * legCov C a b := by
  cases a <;> cases b <;> simp only [legCov, mul_zero]
  ring

private theorem trace_scale (n : ℕ) (C : X → X → ℝ) (t : ℝ) (s : Sym2 (Leg X X')) :
    letterTrace n (fun x y => t * C x y) s = t * letterTrace n C s := by
  induction s using Sym2.ind with
  | _ a b =>
    change (n : ℝ) * legCov (fun x y => t * C x y) a b = t * (n * legCov C a b)
    rw [legCov_scale]
    ring

private theorem join_scale (C : X → X → ℝ) (t : ℝ) (s u : Sym2 (Leg X X')) :
    letterJoin (fun x y => t * C x y) s u = t • letterJoin C s u := by
  induction s using Sym2.ind with
  | _ a b =>
    induction u using Sym2.ind with
    | _ c d =>
      simp only [letterJoin, Sym2.lift₂_mk, legCov_scale, mul_smul, smul_add]

private theorem heat_cov_scale (n : ℕ) (C : X → X → ℝ) (t : ℝ) (p : WickPolynomial X X') :
    gramHeat n (fun x y => t * C x y) p = t • gramHeat n C p := by
  unfold gramHeat
  simp only [trace_scale, join_scale, mul_smul, smul_add, Finset.smul_sum, smul_mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  exact smul_comm _ _ _

private noncomputable def heatLinear (n : ℕ) (C : X → X → ℝ) :
    WickPolynomial X X' →ₗ[ℝ] WickPolynomial X X' where
  toFun := gramHeat n C
  map_add' := heat_add n C
  map_smul' := heat_smul n C

private theorem heat_curve {D : ℕ} {f : ℝ → WickPolynomial X X'} (hf : ModuleCurve D f)
    (n : ℕ) (C E : X → X → ℝ) :
    ModuleCurve (D + 1) (fun t => gramHeat n (fun x y => C x y + t * E x y) (f t)) := by
  have h₁ := moduleCurve_mono (moduleCurve_map hf (heatLinear n C)) (Nat.le_succ D)
  have h₂ := moduleCurve_parameter (moduleCurve_map hf (heatLinear n E))
  have h := moduleCurve_add h₁ h₂
  simpa only [heat_cov_add, heat_cov_scale, heatLinear, LinearMap.coe_mk,
    AddHom.coe_mk] using h

private theorem heat_iterate_curve (n : ℕ) (C E : X → X → ℝ)
    (p : WickPolynomial X X') (k : ℕ) :
    ModuleCurve k (fun t => (gramHeat n (fun x y => C x y + t * E x y))^[k] p) := by
  induction k with
  | zero => exact moduleCurve_const p
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using heat_curve ih n C E

theorem polyMean_curve (n : ℕ) (C E : X → X → ℝ) (p : WickPolynomial X X') (D : ℕ)
    (hp : p.totalDegree ≤ D) :
    ModuleCurve D (fun t => polyMean n (fun x y => C x y + t * E x y) p) := by
  classical
  have h := moduleCurve_sum (Finset.range (D + 1)) (fun k hk =>
    moduleCurve_scale (moduleCurve_mono (heat_iterate_curve n C E p k)
      (by simpa using hk)) ((k.factorial : ℝ)⁻¹))
  have he := moduleCurve_map h
    (aeval (fun s : Sym2 (Leg X X') => if IsOuter s then MvPolynomial.X s else 0) :
      WickPolynomial X X' →ₐ[ℝ] WickPolynomial X X').toLinearMap
  simpa only [AlgHom.toLinearMap_apply, polyMean_fixed n _ p D hp] using he

/-- Each coefficient of an averaged monomial is polynomial in an affine covariance. -/
theorem polyMean_coeff_curve (n : ℕ) (C E : X → X → ℝ) (p : WickPolynomial X X') (D : ℕ)
    (hp : p.totalDegree ≤ D) (m : Monomial X X') :
    ParameterCurve D (fun t => MvPowerSeries.coeff m
      (polyMean n (fun x y => C x y + t * E x y) p : Gram X X')) := by
  let A : WickPolynomial X X' →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.coeff m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => by simp }
  have h := moduleCurve_scalar (moduleCurve_map (polyMean_curve n C E p D hp) A)
  simp only [MvPolynomial.coeff_coe]
  exact h

end SigmaModel.FormalBoundsEstimates
