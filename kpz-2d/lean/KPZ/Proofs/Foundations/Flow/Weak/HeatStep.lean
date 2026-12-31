module

public import KPZ.Defs.Flow
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import KPZ.Proofs.Foundations.Flow.Weak.HeatTaylor
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import KPZ.Proofs.Common.Laplacian

/-!
# Deterministic part of the one-step expansion

The Gaussian average of the exponential of the initial height, divided by its value
at the terminal point, is the free term in Section 8.2. Its logarithm has
first time derivative `(Δh + ‖Dh‖²)/2`.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Laplacian
open scoped ENNReal InnerProductSpace ContDiff

namespace KPZ.Foundations

/-- A bound on the oscillation is a bound on every increment of a periodic height. -/
public theorem flowWeak_height_increment {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) {a : ℝ} (ha : osc h ≤ a) (x y : Plane) :
    |h y - h x| ≤ a := by
  obtain ⟨C, hC⟩ := Tools.bounded_of_periodic hl hlt hp
  have ha₁ : BddAbove (Set.range h) := ⟨C, fun _ ⟨z, hz⟩ => hz ▸ (le_abs_self _).trans (hC z)⟩
  have ha₂ : BddBelow (Set.range h) := ⟨-C, fun _ ⟨z, hz⟩ => hz ▸ (abs_le.mp (hC z)).1⟩
  have hb (z : Plane) : sInf (Set.range h) ≤ h z ∧ h z ≤ sSup (Set.range h) :=
    ⟨csInf_le ha₂ ⟨z, rfl⟩, le_csSup ha₁ ⟨z, rfl⟩⟩
  rw [show osc h = sSup (Set.range h) - sInf (Set.range h) from rfl] at ha
  exact abs_le.mpr ⟨by linarith only [(hb x).2, (hb y).1, ha],
    by linarith only [(hb y).2, (hb x).1, ha]⟩

private theorem sum_sq_clm (L : Plane →L[ℝ] ℝ) (e : OrthonormalBasis (Fin 2) ℝ Plane) :
    ∑ i, (L (e i)) ^ 2 = ‖L‖ ^ 2 := by
  let z := (toDual ℝ Plane).symm L
  have he (i : Fin 2) : L (e i) = ⟪z, e i⟫_ℝ := (toDual_symm_apply (x := e i) (y := L)).symm
  simp only [he]
  have h := e.sum_sq_norm_inner_left z
  simpa only [Real.norm_eq_abs, sq_abs, z, LinearIsometryEquiv.norm_map] using h

private theorem normalized_exp_hessian {h : Plane → ℝ} (hh : ContDiff ℝ 2 h) (x e : Plane) :
    iteratedFDeriv ℝ 2 (fun y => Real.exp (h y - h x)) x ![e, e] =
      iteratedFDeriv ℝ 2 h x ![e, e] + (fderiv ℝ h x e) ^ 2 := by
  let g (y : Plane) := h y - h x
  have hg : ContDiff ℝ 2 g := hh.sub contDiff_const
  have hdg := hg.differentiable (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero
  have heq : (fun y => fderiv ℝ (fun z => Real.exp (g z)) y e) =
      fun y => Real.exp (g y) * fderiv ℝ h y e := by
    funext y
    rw [fderiv_exp (hdg y), smul_apply, smul_eq_mul, fderiv_sub_const]
  have happ (y : Plane) : DifferentiableAt ℝ (fun y => fderiv ℝ h y e) y :=
    (ContinuousLinearMap.apply ℝ ℝ e).differentiableAt.comp y (hdf y)
  have hder : fderiv ℝ (fun y => fderiv ℝ h y e) x e =
      iteratedFDeriv ℝ 2 h x ![e, e] := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x (hdf x).hasFDerivAt
    have hc' : HasFDerivAt (fun y => fderiv ℝ h y e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ h) x)) x := hc
    rw [hc'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      iteratedFDeriv_two_apply]
    rfl
  change iteratedFDeriv ℝ 2 (fun y => Real.exp (g y)) x ![e, e] = _
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc : fderiv ℝ (fun y => fderiv ℝ (fun z => Real.exp (g z)) y e) x e =
      (fderiv ℝ (fderiv ℝ (fun z => Real.exp (g z))) x e) e := by
    have hdiff : Differentiable ℝ (fderiv ℝ (fun z => Real.exp (g z))) :=
      (hg.exp.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero
    have hd' : HasFDerivAt (fun y => fderiv ℝ (fun z => Real.exp (g z)) y e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp
          (fderiv ℝ (fderiv ℝ (fun z => Real.exp (g z))) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x (hdiff x).hasFDerivAt
    rw [hd'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [← hc, heq, fderiv_fun_mul (hdg x).exp (happ x), fderiv_exp (hdg x),
    fderiv_sub_const]
  simp only [g, sub_self, Real.exp_zero, add_apply,
    smul_apply, smul_eq_mul, one_mul, hder]
  ring

private theorem normalized_exp_laplacian {h : Plane → ℝ} (hh : ContDiff ℝ 2 h) (x : Plane) :
    Δ (fun y => Real.exp (h y - h x)) x = Δ h x + ‖fderiv ℝ h x‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis h e]
  simp only [normalized_exp_hessian hh, Finset.sum_add_distrib, sum_sq_clm]

private theorem log_remainder {a z : ℝ} (hz : Real.exp (-a) ≤ z) :
    |Real.log z - (z - 1)| ≤ Real.exp a * (z - 1) ^ 2 := by
  have hp := (Real.exp_pos _).trans_le hz
  have hi : z⁻¹ ≤ Real.exp a := by simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hz
  have hu := Real.log_le_sub_one_of_pos hp
  have hd := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hd
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  calc
    _ ≤ (z - 1) ^ 2 * z⁻¹ := by
      have he : (z - 1) ^ 2 * z⁻¹ = (z - 1) + (z⁻¹ - 1) := by
        field_simp [hp.ne']
        ring
      rw [he]
      linarith only [hd]
    _ ≤ _ := by
      rw [mul_comm (Real.exp a)]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

/-- The normalized deterministic free term, with both a drift expansion and a size bound. -/
public theorem flowWeak_heat_step :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ≥0∞), 0 < l → l < ⊤ →
    ∀ (a b : ℝ) (h : Height), IsPeriodic l h → ContDiff ℝ 3 h → osc h ≤ a →
      (∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ b) →
    ∀ (τ : ℝ), 0 < τ → τ ≤ 1 → ∀ x : Plane,
      let A := ∫ z, Real.exp (h (x + Real.sqrt τ • z) - h x) ∂stdGaussian Plane
      (|Real.log A - τ / 2 * (Δ (h : Plane → ℝ) x + ‖fderiv ℝ h x‖ ^ 2)| ≤
        C * Real.exp (3 * a) * (1 + b) ^ 6 * τ ^ (3 / 2 : ℝ)) ∧
      |Real.log A| ≤ C * Real.exp (2 * a) * (1 + b) ^ 3 * τ := by
  let m := ∫ z : Plane, ‖z‖ ^ 3 ∂stdGaussian Plane
  let c := 1 + 3 * m
  have hm : 0 ≤ m := integral_nonneg (fun _ => by positivity)
  have hc : 1 ≤ c := by dsimp only [c]; linarith only [hm]
  refine ⟨c + c ^ 2, by positivity, fun l hl hlt a b h hp hh ha hb τ hτ hτ₁ x => ?_⟩
  dsimp only
  let A := ∫ z, Real.exp (h (x + Real.sqrt τ • z) - h x) ∂stdGaussian Plane
  let f (y : Plane) := Real.exp (h y - h x)
  let G := Δ (h : Plane → ℝ) x + ‖fderiv ℝ h x‖ ^ 2
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (flowWeak_height_increment hl hlt hp ha x x)
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb 1 (by decide) (by decide) x)
  have h_exp (y : Plane) : Real.exp (-a) ≤ f y ∧ f y ≤ Real.exp a := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (flowWeak_height_increment hl hlt hp ha x y)
    exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩
  have hshift : Continuous (fun z : Plane => x + Real.sqrt τ • z) :=
    continuous_const.add (continuous_id.const_smul (Real.sqrt τ))
  have hAi : Integrable (fun z => f (x + Real.sqrt τ • z)) (stdGaussian Plane) :=
    Integrable.of_bound (Real.continuous_exp.comp ((h.continuous.comp hshift).sub continuous_const)).aestronglyMeasurable
      (Real.exp a) (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (h_exp _).2)
  have hA : Real.exp (-a) ≤ A := by
    have he := integral_mono (integrable_const (Real.exp (-a))) hAi (fun z => (h_exp _).1)
    simpa only [integral_const, probReal_univ, one_smul] using he
  have hg : ContDiff ℝ 3 (fun y => h y - h x) := hh.sub contDiff_const
  have hf : ContDiff ℝ 3 f := hg.exp
  have hf3 (y : Plane) : ‖iteratedFDeriv ℝ 3 f y‖ ≤ 6 * Real.exp a * (1 + b) ^ 3 := by
    have hcomp := norm_iteratedFDeriv_comp_le (g := Real.exp) Real.contDiff_exp hg
      (n := 3) (N := 3) (by norm_num) y (C := Real.exp a) (D := 1 + b)
    have h1 (i : ℕ) (_ : i ≤ 3) : ‖iteratedFDeriv ℝ i Real.exp (h y - h x)‖ ≤ Real.exp a := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (h_exp y).2
    have h2 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
        ‖iteratedFDeriv ℝ i (fun z => h z - h x) y‖ ≤ (1 + b) ^ i := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      rw [← norm_iteratedFDeriv_fderiv]
      have he : fderiv ℝ (fun z => h z - h x) = fderiv ℝ h := funext fun _ => fderiv_sub_const _
      rw [he, norm_iteratedFDeriv_fderiv]
      have hh' : 1 + b ≤ (1 + b) ^ (j + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hb₀] : 1 ≤ 1 + b)
          (show 1 ≤ j + 1 by omega)
      exact (hb (j + 1) hi hi' y).trans ((le_add_of_nonneg_left zero_le_one).trans hh')
    change ‖iteratedFDeriv ℝ 3 (Real.exp ∘ fun z => h z - h x) y‖ ≤ _
    convert hcomp h1 h2 using 1
    norm_num
  have hpow : Real.sqrt τ ^ 3 = τ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le]
    congr 1
    norm_num
  have hrem := flowWeak_heat_taylor hf (fun y => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
    (h_exp y).2) hf3 x (Real.sqrt_pos.mpr hτ)
  have hrem' : |A - 1 - τ / 2 * G| ≤ 3 * m * Real.exp a * (1 + b) ^ 3 * τ ^ (3 / 2 : ℝ) := by
    dsimp only at hrem
    rw [Real.sq_sqrt hτ.le, hpow, normalized_exp_laplacian (hh.of_le (by norm_num)),
      show f x = 1 by simp only [f, sub_self, Real.exp_zero], Real.norm_eq_abs] at hrem
    convert hrem using 1
    ring
  have hb1 : ‖fderiv ℝ h x‖ ≤ b := by
    rw [← norm_iteratedFDeriv_one]
    exact hb 1 (by decide) (by decide) x
  have hG : |G| ≤ 2 * (1 + b) ^ 3 := by
    change |Δ (h : Plane → ℝ) x + ‖fderiv ℝ h x‖ ^ 2| ≤ _
    have hΔ := KPZ.norm_laplacian_le x (hb 2 (by decide) (by decide) x)
    refine (abs_add_le _ _).trans ?_
    rw [← Real.norm_eq_abs (Δ (h : Plane → ℝ) x), abs_of_nonneg (sq_nonneg _)]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb1 2
    nlinarith only [hΔ, hs, hb₀, mul_nonneg hb₀ (sq_nonneg b)]
  have hpow₁ : τ ^ (3 / 2 : ℝ) ≤ τ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hτ hτ₁
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hpow₂ : τ ^ (2 : ℕ) ≤ τ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast τ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by norm_num)
  let D := Real.exp a * (1 + b) ^ 3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hD₁ : (1 + b) ^ 3 ≤ D := by
    simpa only [one_mul, D] using mul_le_mul_of_nonneg_right (Real.one_le_exp ha₀)
      (by positivity : 0 ≤ (1 + b) ^ 3)
  have hA1 : |A - 1| ≤ c * D * τ := by
    calc
      _ ≤ |A - 1 - τ / 2 * G| + |τ / 2 * G| := by
        convert abs_add_le (A - 1 - τ / 2 * G) (τ / 2 * G) using 2; ring
      _ ≤ 3 * m * D * τ + D * τ := by
        apply add_le_add
        · refine hrem'.trans ?_
          change 3 * m * Real.exp a * (1 + b) ^ 3 * τ ^ (3 / 2 : ℝ) ≤
            3 * m * (Real.exp a * (1 + b) ^ 3) * τ
          rw [← mul_assoc (3 * m)]
          exact mul_le_mul_of_nonneg_left hpow₁ (by positivity)
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ / 2)]
          have h := mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left hD₁ (by norm_num)))
            (by positivity : 0 ≤ τ / 2)
          convert h using 1; ring
      _ = _ := by dsimp only [c]; ring
  change |Real.log A - τ / 2 * G| ≤ _ ∧ |Real.log A| ≤ _
  constructor
  · have he := log_remainder hA
    have hs : (A - 1) ^ 2 ≤ (c * D * τ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA1 2
    have hr : Real.exp a * (A - 1) ^ 2 ≤
        c ^ 2 * Real.exp (3 * a) * (1 + b) ^ 6 * τ ^ (3 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_
      dsimp only [D]
      rw [show Real.exp (3 * a) = Real.exp a ^ 3 by
        rw [← Real.exp_nat_mul]; norm_num]
      calc
        _ = c ^ 2 * Real.exp a ^ 3 * (1 + b) ^ 6 * τ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have hr' : |A - 1 - τ / 2 * G| ≤
        c * Real.exp (3 * a) * (1 + b) ^ 6 * τ ^ (3 / 2 : ℝ) := by
      refine hrem'.trans ?_
      have hc' : 3 * m ≤ c := le_add_of_nonneg_left zero_le_one
      have hb' : (1 + b) ^ 3 ≤ (1 + b) ^ 6 := by
        exact pow_le_pow_right₀ (by linarith only [hb₀]) (by decide)
      have hex : Real.exp a ≤ Real.exp (3 * a) := Real.exp_le_exp.mpr (by linarith only [ha₀])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hc' hex (Real.exp_pos _).le (by positivity)) hb'
          (by positivity) (by positivity)) (by positivity)
    calc
      _ ≤ |Real.log A - (A - 1)| + |A - 1 - τ / 2 * G| := by
        convert abs_add_le (Real.log A - (A - 1)) (A - 1 - τ / 2 * G) using 2; ring
      _ ≤ _ := by
        have h := add_le_add (he.trans hr) hr'
        convert h using 1; ring
  · have hpos := (Real.exp_pos _).trans_le hA
    have hleft := Real.log_le_sub_one_of_pos hpos
    have hright := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv, show A⁻¹ - 1 = (1 - A) * A⁻¹ by field_simp [hpos.ne']] at hright
    have hinv : A⁻¹ ≤ Real.exp a := by
      simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hA
    have hlog : |Real.log A| ≤ Real.exp a * |A - 1| := by
      rw [abs_le]
      have hA' : 1 - A ≤ |A - 1| := by linarith only [neg_abs_le (A - 1)]
      have hlow := (mul_le_mul_of_nonneg_right hA' (inv_nonneg.mpr hpos.le)).trans
        (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
      have hmul : |A - 1| ≤ Real.exp a * |A - 1| := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Real.one_le_exp ha₀) (abs_nonneg (A - 1))
      have hhigh := (le_abs_self (A - 1)).trans hmul
      exact ⟨by linarith only [hright, hlow], hleft.trans hhigh⟩
    refine hlog.trans ((mul_le_mul_of_nonneg_left hA1 (Real.exp_pos _).le).trans ?_)
    dsimp only [D]
    rw [show Real.exp (2 * a) = Real.exp a * Real.exp a by rw [two_mul, Real.exp_add]]
    calc
      _ = c * (Real.exp a * Real.exp a) * (1 + b) ^ 3 * τ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg c)

end KPZ.Foundations
