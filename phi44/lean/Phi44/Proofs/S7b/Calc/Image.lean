module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The calcQuadraticratic decomposition of the renormalisation step and its derivatives
(paper lines 284 and 1421–1424). -/

open MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

section Quadratic

variable {J : Type} [Fintype J]

@[expose] public noncomputable def calcQuadratic (x : J → ℝ) : ℝ := 1 / 2 * ∑ j, (x j)^2

private theorem quad_smooth : ContDiff ℝ ∞ (calcQuadratic (J := J)) := by
  unfold calcQuadratic
  fun_prop

private theorem quad_fderiv (x v : J → ℝ) :
    fderiv ℝ calcQuadratic x v = ∑ j, x j * v j := by
  have hd (j : J) := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).hasFDerivAt
    (x := x)).pow 2
  have hs := (HasFDerivAt.sum (u := (univ : Finset J)) (fun j _ => hd j)).const_mul (1 / 2 : ℝ)
  have eq : (fun x : J → ℝ => (1 / 2 : ℝ) * (∑ j, (ContinuousLinearMap.proj (R := ℝ) j x)^2)) = calcQuadratic := rfl
  have hsum : (fun y : J → ℝ => (1 / 2 : ℝ) * (∑ j, fun x =>
      (ContinuousLinearMap.proj (R := ℝ) j x)^2) y) = calcQuadratic := by
    rw [← eq]
    funext y
    simp only [Finset.sum_apply]
  rw [← hsum, hs.fderiv]
  simp only [smul_apply, _root_.sum_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Nat.reduceSubDiff, pow_one]
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

private theorem quad_second (x : J → ℝ) (m : Fin 2 → J → ℝ) :
    iteratedFDeriv ℝ 2 calcQuadratic x m = ∑ j, m 0 j * m 1 j := by
  have hd := quad_smooth.differentiable_iteratedFDeriv (m := 1) (by simp) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp_rw [iteratedFDeriv_one_apply, Fin.tail, quad_fderiv]
  change (fderiv ℝ (fun y => ∑ j, y j * m 1 j) x) (m 0) = _
  have hs := HasFDerivAt.sum (u := (univ : Finset J)) (fun j _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).hasFDerivAt
      (x := x)).mul_const (m 1 j))
  rw [show (fun y => ∑ j, y j * m 1 j) = (∑ j, fun y =>
    (ContinuousLinearMap.proj (R := ℝ) j) y * m 1 j) by funext y; simp [Finset.sum_apply], hs.fderiv]
  simp [mul_comm]

private theorem quad_high (n : ℕ) :
    iteratedFDeriv ℝ (n + 3) (calcQuadratic (J := J)) = 0 := by
  induction n with
  | zero =>
    have h : iteratedFDeriv ℝ 2 (calcQuadratic (J := J)) = fun _ => iteratedFDeriv ℝ 2 calcQuadratic 0 := by
      funext x
      ext m
      rw [quad_second, quad_second]
    rw [show 0 + 3 = 2 + 1 by rfl, iteratedFDeriv_succ_eq_comp_left, h]
    ext x m
    simp
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, iteratedFDeriv_succ_eq_comp_left, ih]
    ext x m
    simp

private theorem quad_entry [DecidableEq J] (n : ℕ) (hn : 2 ≤ n) (x : J → ℝ) (js : Fin n → J) :
    iteratedFDeriv ℝ n calcQuadratic x (fun i => Pi.single (js i) 1) =
      if n = 2 ∧ ∀ i j, js i = js j then 1 else 0 := by
  by_cases he : n = 2
  · subst n
    rw [quad_second]
    have hiff : (∀ i j, js i = js j) ↔ js 0 = js 1 := by
      refine ⟨fun h => h 0 1, fun h i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h]
    simp only [true_and, hiff]
    by_cases h : js 0 = js 1
    · simp [Pi.single_apply, h, ← ite_and]
    · have hzero (j : J) : (Pi.single (js 0) 1 : J → ℝ) j * (Pi.single (js 1) 1 : J → ℝ) j = 0 := by
        by_cases hj : j = js 0
        · subst j
          simp [h]
        · simp [Pi.single_apply, hj]
      simp [h, hzero]
  · have hn' : n - 3 + 3 = n := by omega
    have hz := quad_high (J := J) (n - 3)
    rw [hn'] at hz
    simp [hz, he]

end Quadratic

section Conditional

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- The block average at one coarse site, as a continuous linear map. -/
@[expose] public noncomputable def calcBlockCoordinate (b N : ℕ) [NeZero b] [NeZero N] (y : TorusSite N) :
    TorusField (b * N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap

public theorem calcBlockCoordinate_apply (y : TorusSite N) (x : TorusField (b * N)) :
    calcBlockCoordinate b N y x = (blockAvg b N *ᵥ x) y := rfl

public theorem calcPotential_smooth (V : TorusField (b * N) → ℝ) (hV : HasBoundedHigherDerivs V) (z : TorusField N) :
    ContDiff ℝ 2 (conditionalPotential b V z) := by
  unfold conditionalPotential
  simp_rw [← calcBlockCoordinate_apply]
  have hv : ContDiff ℝ 2 V := hV.contDiff.of_le (by simp)
  fun_prop

public theorem calcConditional_expand (V : TorusField (b * N) → ℝ) (z : TorusField N) (x : TorusField (b * N)) :
    conditionalPotential b V z x =
      conditionalPotential b V (0 : TorusField N) x -
        (∑ j, z j * calcBlockCoordinate b N j x) + calcQuadratic z := by
  simp only [conditionalPotential, calcQuadratic, ← calcBlockCoordinate_apply, Pi.zero_apply, sub_zero]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, add_sub_assoc, add_assoc]
  congr 1
  exact sum_congr rfl fun j _ => by ring

public theorem calcTilt_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Integrable (fun x => Real.exp (f x)) μ) [NeZero μ] (a : ℝ) :
    μ.tilted (fun x => f x + a) = μ.tilted f := by
  have := isProbabilityMeasure_tilted hf
  have ht := tilted_tilted hf (fun _ => a)
  have he : f + (fun _ => a) = (fun x => f x + a) := funext fun _ => Pi.add_apply _ _ _
  rw [he, tilted_const] at ht
  exact ht.symm

public theorem calcConditional_tilt (V : TorusField (b * N) → ℝ) (z : TorusField N)
    (hD : ∀ w : TorusField N, HasGibbsDensity (conditionalPotential b V w)) :
    (conditionalLaw b V (0 : TorusField N)).tilted (fun x => ∑ j, z j * calcBlockCoordinate b N j x) =
      conditionalLaw b V z := by
  rw [conditionalLaw, gibbsLaw, tilted_tilted (hD 0).1, conditionalLaw, gibbsLaw]
  rw [show (fun x => -conditionalPotential b V 0 x) +
        (fun x => ∑ j, z j * calcBlockCoordinate b N j x) =
      (fun x => -conditionalPotential b V z x + calcQuadratic z) by
        funext x; rw [Pi.add_apply, calcConditional_expand V z x]; ring]
  exact calcTilt_add_const volume (hD z).1 _

private theorem linear_sum_bound {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    (Y : J → E →L[ℝ] ℝ) (x : E) :
    (∑ j, |Y j x|) ≤ (∑ j, ‖Y j‖) * ‖x‖ := by
  rw [sum_mul]
  exact sum_le_sum fun j _ => by
    rw [← Real.norm_eq_abs]
    exact (Y j).le_opNorm x

/-- Smoothness and all coordinate derivatives of the image. -/
public theorem stepImageDerivatives_of (h1 : Phi44.LogLaplace.cumulant.Stmt)
    (h2 : Phi44.GibbsLaw.ExpMoments.Stmt) : Phi44.StepImage.Derivatives.Stmt := by
  intro b _ N _ V c hc hV hH
  let Y := calcBlockCoordinate b N
  let μ := conditionalLaw b V (0 : TorusField N)
  have he (z : TorusField N) :=
    h2 (TorusSite (b * N)) (conditionalPotential b V z) c hc (calcPotential_smooth V hV z) (hH z)
  have hD (z : TorusField N) := (he z).1
  have : IsProbabilityMeasure μ := (he 0).2.1
  have hY (a : ℝ) :
      Integrable (fun x => Real.exp (a * ∑ j, |Y j x|)) μ := by
    refine (((he 0).2.2 (max a 0 * ∑ j, ‖Y j‖))).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left a 0) (sum_nonneg fun _ _ => abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (linear_sum_bound Y x) (le_max_right a 0))
  let K := fun z : TorusField N => Real.log (∫ x, Real.exp (∑ j, z j * Y j x) ∂μ)
  obtain ⟨hpos, hK, hDeriv⟩ := h1 _ _ μ (fun j x => Y j x) (NeZero.ne _)
    (fun j => (Y j).continuous.measurable) hY
  let C : TorusField N → ℝ := fun _ => Real.log (∫ x, Real.exp (-conditionalPotential b V 0 x))
  have hC : ContDiff ℝ ∞ C := contDiff_const
  have hKD : ContDiff ℝ ∞ (K + C) := hK.add hC
  have hdomain : StepDomain b N V := (stepDomain_iff_hasGibbsDensity b V).2 hD
  have hstep : rgStep b N V = calcQuadratic - (K + C) := by
    funext z
    have hInt : (∫ x, Real.exp (-conditionalPotential b V z x)) =
        Real.exp (-calcQuadratic z) * ((∫ x, Real.exp (∑ j, z j * Y j x) ∂μ) *
          (∫ x, Real.exp (-conditionalPotential b V 0 x))) := by
      have ht := integral_exp_tilted (μ := volume) (fun x => -conditionalPotential b V 0 x)
        (fun x => ∑ j, z j * Y j x)
      change (∫ x, Real.exp (∑ j, z j * Y j x) ∂μ) = _ at ht
      rw [ht, div_mul_cancel₀ _ (hD 0).2.ne', ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← Real.exp_add, Pi.add_apply]
      congr 1
      rw [calcConditional_expand V z x]
      dsimp only [Y]
      ring
    rw [rgStep_eq b V hdomain z, hInt,
      Real.log_mul (Real.exp_pos _).ne' (mul_pos (hpos z).2 (hD 0).2).ne',
      Real.log_mul (hpos z).2.ne' (hD 0).2.ne', Real.log_exp]
    dsimp only [K, C, Pi.sub_apply, Pi.add_apply]
    ring
  have hSmooth : ContDiff ℝ ∞ (rgStep b N V) := hstep ▸ quad_smooth.sub hKD
  refine ⟨hdomain, hSmooth, ?_, ?_⟩
  · intro z y
    have hk := (hDeriv 1 z (fun _ => y) (by decide)).2
    rw [iteratedFDeriv_one_apply, calcConditional_tilt V z hD, jointCumulant_fin_one] at hk
    change fderiv ℝ K z (Pi.single y 1) = _ at hk
    rw [sitePartial, hstep, fderiv_sub (quad_smooth.differentiable (by simp) z)
      (hKD.differentiable (by simp) z),
      fderiv_add (hK.differentiable (by simp) z) (hC.differentiable (by simp) z)]
    have hcz : fderiv ℝ C z = 0 := by exact congrFun (fderiv_const _) z
    rw [hcz, add_zero, sub_apply, quad_fderiv]
    change (∑ j, z j * (Pi.single y 1 : TorusField N) j) - fderiv ℝ K z (Pi.single y 1) = _
    rw [hk]
    simp [Pi.single_apply, mul_ite, calcBlockCoordinate_apply, Y]
  · intro n hn z js
    have hk := hDeriv n z js (by omega)
    rw [calcConditional_tilt V z hD] at hk
    refine ⟨hk.1, ?_⟩
    unfold derivEntry
    have hQn : ContDiff ℝ n (calcQuadratic (J := TorusSite N)) := quad_smooth.of_le (by simp)
    have hKn : ContDiff ℝ n K := hK.of_le (by simp)
    have hKDn : ContDiff ℝ n (K + C) := hKD.of_le (by simp)
    rw [hstep, iteratedFDeriv_sub_apply hQn.contDiffAt hKDn.contDiffAt,
      iteratedFDeriv_add_apply hKn.contDiffAt (show ContDiffAt ℝ n C z from contDiffAt_const),
      show iteratedFDeriv ℝ n C = 0 from iteratedFDeriv_const_of_ne (by omega) _,
      Pi.zero_apply, add_zero]
    simp only [sub_apply, quad_entry n hn]
    exact congrArg (_ - ·) hk.2

end Conditional

end Phi44.Proofs
