module

public import Phi44Eps.Proofs.S20.Response.Inputs
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Response.Cubic
import Phi44Eps.Proofs.S20.Response.Moments
import Phi44Eps.Proofs.S20.Response.Pathwise
import Phi44Eps.Proofs.S20.Response.Response
import Phi44Eps.Proofs.S20.Response.Time

/-!
# The fluctuations of the cubic function (Lemma 20.13)

Paper `paper/phi44eps.tex`, `l.lower.fluct` (line 9195) and its proof (line 9203). At one level `t` the martingale of `Φ = ∑ₓ a(x) σ_t u_t(x)³` has a quadratic variation that grows at the rate of `gradient_le`, and `Inputs.fourth` (in place of the
inequality of Burkholder, Davis and Gundy) bounds its fourth moment (`fourth_moment_le`). The integral over `t` is bounded with the weight `e^{-αt/2} + ε`, whose integral over `[0,K-1]` is at most `4` (`fluctuation_le`). The target is
`lowerFluctuation_of`.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs

namespace ResponseSquare

variable {B : LowerBlock} {E : ℝ}

/-! ### Integrals over the levels -/

private theorem integral_exp_le' {a t : ℝ} (ha : 1 / 2 ≤ a) : ∫ s in (0 : ℝ)..t, Real.exp (-(a * s)) ≤ 2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun x => Real.exp (-(a * x))) t
  rw [sub_self, sub_zero] at h
  exact h.symm.trans_le (integral_exp_le ha)

/-- "The first integral is at most `C(e^{-αt} + ε²)`" (line 9217). -/
private theorem integral_rate_le {a ε t : ℝ} (ha : 1 / 2 ≤ a) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, Real.exp (-(a * τ)) * (Real.exp (-(a * (t - τ))) + ε) ^ 2 ≤ 4 * (Real.exp (-(a / 2 * t)) + ε) ^ 2 := by
  have h1 (τ : ℝ) : Real.exp (-(a * τ)) * (Real.exp (-(a * (t - τ))) + ε) ^ 2 ≤ 2 * Real.exp (-(a * t)) * Real.exp (-(a * (t - τ))) + 2 * ε ^ 2 * Real.exp (-(a * τ)) := by
    have e : Real.exp (-(a * t)) = Real.exp (-(a * τ)) * Real.exp (-(a * (t - τ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h2 := mul_nonneg (Real.exp_pos (-(a * τ))).le (sq_nonneg (Real.exp (-(a * (t - τ))) - ε))
    linarith
  have c1 : Continuous fun τ => Real.exp (-(a * (t - τ))) := by fun_prop
  have c2 : Continuous fun τ => Real.exp (-(a * τ)) := by fun_prop
  have h3 : ∫ τ in (0 : ℝ)..t, Real.exp (-(a * τ)) * (Real.exp (-(a * (t - τ))) + ε) ^ 2 ≤
      ∫ τ in (0 : ℝ)..t, (2 * Real.exp (-(a * t)) * Real.exp (-(a * (t - τ))) + 2 * ε ^ 2 * Real.exp (-(a * τ))) :=
    intervalIntegral.integral_mono_on ht ((c2.mul ((c1.add continuous_const).pow 2)).intervalIntegrable _ _) (((c1.const_mul _).add (c2.const_mul _)).intervalIntegrable _ _) fun τ _ => h1 τ
  rw [intervalIntegral.integral_add ((c1.const_mul _).intervalIntegrable _ _) ((c2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left (integral_exp_le (t := t) ha) (mul_nonneg zero_le_two (Real.exp_pos (-(a * t))).le)
  have h5 := mul_le_mul_of_nonneg_left (integral_exp_le' (t := t) ha) (mul_nonneg zero_le_two (sq_nonneg ε))
  have e : Real.exp (-(a * t)) = Real.exp (-(a / 2 * t)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h6 := mul_nonneg (Real.exp_pos (-(a / 2 * t))).le hε
  rw [e] at h3 h4
  nlinarith

/-- `ε (K-1) ≤ 2` (line 8917). -/
private theorem eps_mul_last_le (h : Inputs B E) : B.ε * B.last ≤ 2 := by
  have h0 := h.ε_pos
  have h1 := h.ε_le
  have hp : 0 ≤ B.ε ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg h0.le _
  have h2 : B.last ≤ B.ε ^ (-(1 / 2) : ℝ) := by
    have := (Nat.ceil_lt_add_one hp).le
    rw [LowerBlock.last, LowerBlock.K]
    linarith
  have h3 : B.ε * B.ε ^ (-(1 / 2) : ℝ) ≤ 1 := by
    nth_rewrite 1 [← Real.rpow_one B.ε]
    rw [← Real.rpow_add h0]
    exact Real.rpow_le_one h0.le (by linarith) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h2 h0.le]

variable {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-! ### One level -/

/-- The constant of the rate of the quadratic variation. -/
private noncomputable def rateConst (B : LowerBlock) (E : ℝ) (a k : B.Fld) : ℝ := 1152 * E ^ 10 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20

private theorem weight_sum_nonneg (h : Inputs B E) (a : B.Fld) (t : ℝ) (k : B.Fld) : 0 ≤ ∑ x, a x ^ 2 * B.ρ t k x ^ 20 :=
  sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho h t k x)) _)

private theorem rateConst_nonneg (h : Inputs B E) (a k : B.Fld) : 0 ≤ rateConst B E a k := by
  have h1 := weight_sum_nonneg h a 0 k
  have h2 := zero_le_one.trans h.one_le
  have h3 := h.r_pos
  unfold rateConst
  positivity

/-- **The fluctuation at one level** (line 9213). -/
private theorem fourth_moment_le (h : Inputs B E) (hch : B.IsChainFrom 0 k φ H P) (a : B.Fld) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) :
    Integrable (fun ω => (cubic B a t (B.path H ω t) - ∫ k', cubic B a t k' ∂B.stepLaw 0 t k) ^ 4) P ∧
      ∫ ω, (cubic B a t (B.path H ω t) - ∫ k', cubic B a t k' ∂B.stepLaw 0 t k) ^ 4 ∂P ≤ E * (4 * rateConst B E a k) ^ 2 * (Real.exp (-(B.α / 2 * t)) + B.ε) ^ 4 := by
  have hP := hch.isProbabilityMeasure
  have hE : 0 ≤ E := zero_le_one.trans h.one_le
  have hε := h.ε_pos.le
  have hα := LowerKernel.alpha_bounds h.ε_pos h.ε_le
  have hr := Real.rpow_nonneg h.r_pos.le B.α
  obtain ⟨h1, h2, h3⟩ := h.fourth 0 t ht.1 k (cubic B a t) (isTrialFunction_cubic a t) Ω P φ H hch
  refine ⟨h2, ?_⟩
  set S := ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20 with hS
  have hS0 : 0 ≤ S := weight_sum_nonneg h a 0 k
  have hG0 := rateConst_nonneg h a k
  set G := rateConst B E a k with hG
  set g : ℝ → ℝ := fun τ => Real.exp (-(B.α * τ)) * (Real.exp (-(B.α * (t - τ))) + B.ε) ^ 2 with hg
  have hg0 (τ : ℝ) : 0 ≤ g τ := by positivity
  have hgc : Continuous g := by fun_prop
  have h4 := h3 (fun τ => G * g τ) ((hgc.const_mul G).intervalIntegrable _ _) fun τ hτ => ⟨mul_nonneg hG0 (hg0 τ), ?_⟩
  · refine h4.trans ?_
    rw [intervalIntegral.integral_const_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE
    have h5 : ∫ τ in (0 : ℝ)..t, g τ ≤ 4 * (Real.exp (-(B.α / 2 * t)) + B.ε) ^ 2 := integral_rate_le (by linarith) hε ht.1
    have h6 : 0 ≤ ∫ τ in (0 : ℝ)..t, g τ := intervalIntegral.integral_nonneg ht.1 fun τ _ => hg0 τ
    calc _ ≤ (G * (4 * (Real.exp (-(B.α / 2 * t)) + B.ε) ^ 2)) ^ 2 := pow_le_pow_left₀ (mul_nonneg hG0 h6) (mul_le_mul_of_nonneg_left h5 hG0) 2
      _ = _ := by ring
  -- the rate at the level `τ`
  set c := 18 * (E * B.r₀ ^ B.α) * (8 * E ^ 4 * B.ε) ^ 2 * g τ with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (hg0 τ)
  have hρ (x : TorusSite B.N) : 0 < B.ρ 0 k x := zero_lt_one.trans_le (one_le_rho h 0 k x)
  have hm (x : TorusSite B.N) := moment40 h hch le_rfl hτ.1 (hτ.2.trans ht.2) x
  have hi : Integrable (fun ω => c ^ 2 * (S * ∑ x, a x ^ 2 / B.ρ 0 k x ^ 20 * B.ρ τ (B.path H ω τ) x ^ 40)) P :=
    ((integrable_finsetSum _ fun x _ => (hm x).1.const_mul _).const_mul S).const_mul _
  refine (integral_mono (h1 τ hτ).2 hi fun ω => ?_).trans ?_
  · have h5 := gradient_le h hτ.1 hτ.2 ht.2 a (B.path H ω τ)
    set Sτ := ∑ x, a x ^ 2 * B.ρ τ (B.path H ω τ) x ^ 20 with hSτ
    have hSτ0 : 0 ≤ Sτ := weight_sum_nonneg h a τ _
    have h6 : B.α * (B.d τ)⁻¹ ≤ 2 * (E * B.r₀ ^ B.α * Real.exp (-(B.α * τ))) :=
      mul_le_mul (by linarith) (h.mass τ) (inv_pos.2 (LowerKernel.d_pos h.ε_pos h.ε_le h.r_pos τ)).le zero_le_two
    have h7 : 9 * (B.α * (B.d τ)⁻¹) * (8 * E ^ 4 * B.ε * (Real.exp (-(B.α * (t - τ))) + B.ε)) ^ 2 * Sτ ≤ c * Sτ := by
      refine mul_le_mul_of_nonneg_right ?_ hSτ0
      calc _ ≤ 9 * (2 * (E * B.r₀ ^ B.α * Real.exp (-(B.α * τ)))) * (8 * E ^ 4 * B.ε * (Real.exp (-(B.α * (t - τ))) + B.ε)) ^ 2 := by gcongr
        _ = c := by rw [hc, hg]; ring
    have h8 : Sτ ^ 2 ≤ S * ∑ x, a x ^ 2 / B.ρ 0 k x ^ 20 * B.ρ τ (B.path H ω τ) x ^ 40 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hρ x).le _))
        (fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (hρ x).le _)) (pow_nonneg (zero_le_one.trans (one_le_rho h τ _ x)) _)) fun x _ => by
          have := (hρ x).ne'
          refine le_of_eq ?_
          field_simp
    calc _ ≤ (c * Sτ) ^ 2 := pow_le_pow_left₀ (sqNorm_nonneg _) (h5.trans h7) 2
      _ = c ^ 2 * Sτ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (sq_nonneg c)
  · rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun x _ => (hm x).1.const_mul _]
    have h5 : ∑ x, ∫ ω, a x ^ 2 / B.ρ 0 k x ^ 20 * B.ρ τ (B.path H ω τ) x ^ 40 ∂P ≤ E * S := by
      rw [hS, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hm x).2 (div_nonneg (sq_nonneg _) (pow_nonneg (hρ x).le _))).trans_eq ?_
      have := (hρ x).ne'
      field_simp
    calc _ ≤ c ^ 2 * (S * (E * S)) := by gcongr
      _ ≤ c ^ 2 * (S * (E ^ 2 * S)) := by
        have := le_self_pow₀ h.one_le two_ne_zero
        gcongr
      _ = (G * g τ) ^ 2 := by rw [hc, hG, rateConst, ← hS]; ring

/-! ### The integral over the levels -/

/-- `∑ₓ a(x) (ψ(x) - ψ̄(x))` as an integral over the levels. -/
private theorem sum_psi_eq (h : Inputs B E) (hch : B.IsChainFrom 0 k φ H P) (a : B.Fld) {ω : Ω} (hω : ContinuousOn (B.path H ω) (Set.Ici 0)) :
    ∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x) = -(1 / 3) * ∫ t in (0 : ℝ)..B.last, (cubic B a t (B.path H ω t) - ∫ k', cubic B a t k' ∂B.stepLaw 0 t k) := by
  have hl := LowerIdentity.last_nonneg (B := B) h.ε_pos
  have hii {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 B.last)) : IntervalIntegrable f volume 0 B.last := ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hl])
  have h1 (x : TorusSite B.N) := hii (continuousOn_cube h (hω.mono Set.Icc_subset_Ici_self) x)
  have h2 (x : TorusSite B.N) := hii (continuousOn_mean h hch x)
  have h3 : ∫ t in (0 : ℝ)..B.last, (cubic B a t (B.path H ω t) - ∫ k', cubic B a t k' ∂B.stepLaw 0 t k) =
      ∑ x, a x * ((∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (B.path H ω t) x ^ 3) - ∫ t in (0 : ℝ)..B.last, ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k) := by
    have e (t : ℝ) : cubic B a t (B.path H ω t) - ∫ k', cubic B a t k' ∂B.stepLaw 0 t k =
        ∑ x, a x * (B.σ t * B.u t (B.path H ω t) x ^ 3 - ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k) := by
      rw [integral_cubic h, cubic, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => (mul_sub _ _ _).symm
    simp only [e]
    refine (intervalIntegral.integral_finsetSum fun x _ => ((h1 x).sub (h2 x)).const_mul (a x)).trans (sum_congr rfl fun x _ => ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (h1 x) (h2 x)]
  rw [h3, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [LowerBlock.psi, LowerBlock.psiBar]
  simp only [integral_const_mul]
  ring

/-- **Lemma 20.13** with the constants of `Inputs`. -/
theorem fluctuation_le (h : Inputs B E) (hch : B.IsChainFrom 0 k φ H P) (a : B.Fld) :
    Integrable (fun ω => (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4) P ∧
      (∫ ω, (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4 ∂P) ^ (1 / 2 : ℝ) ≤ 2 ^ 17 * E ^ 11 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20 := by
  have hP := hch.isProbabilityMeasure
  have hE : 0 ≤ E := zero_le_one.trans h.one_le
  have hε := h.ε_pos
  have hα := LowerKernel.alpha_bounds h.ε_pos h.ε_le
  have hl := LowerIdentity.last_nonneg (B := B) h.ε_pos
  have hG0 := rateConst_nonneg h a k
  set w : ℝ → ℝ := fun t => Real.exp (-(B.α / 2 * t)) + B.ε with hw
  have hw0 (t : ℝ) : 0 < w t := add_pos (Real.exp_pos _) hε
  have hwc : Continuous w := by fun_prop
  have hwK : ∫ t in (0 : ℝ)..B.last, w t ≤ 4 := by
    have h1 : ∫ t in (0 : ℝ)..B.last, w t = (∫ t in (0 : ℝ)..B.last, Real.exp (-(B.α / 2 * t))) + ∫ _t in (0 : ℝ)..B.last, B.ε :=
      intervalIntegral.integral_add ((by fun_prop : Continuous fun t => Real.exp (-(B.α / 2 * t))).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm B.last]
    linarith [integral_exp_le' (a := B.α / 2) (t := B.last) (by linarith), eps_mul_last_le h]
  set Z : ℝ → Ω → ℝ := fun t ω => cubic B a t (B.path H ω t) - ∫ k', cubic B a t k' ∂B.stepLaw 0 t k with hZ
  have hZc {ω : Ω} (hω : ContinuousOn (B.path H ω) (Set.Ici 0)) : ContinuousOn (fun t => Z t ω) (Set.Icc 0 B.last) := by
    have e (t : ℝ) : Z t ω = ∑ x, a x * (B.σ t * B.u t (B.path H ω t) x ^ 3) - ∑ x, a x * ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k := by
      rw [← integral_cubic h]
      rfl
    simp only [e]
    exact (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (continuousOn_cube h (hω.mono Set.Icc_subset_Ici_self) x)).sub
      (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (continuousOn_mean h hch x))
  have hc := ae_continuousOn_path h hch
  have hmin {t : ℝ} (ht : 0 ≤ t) : min t B.last ∈ Set.Icc 0 B.last := ⟨le_min ht hl, min_le_right _ _⟩
  obtain ⟨h1, h2⟩ := LowerFree.moment_integral_le (P := P) (f := fun t ω => |Z (min t B.last) ω| / w (min t B.last)) (κ := w) (K := 4) (M := E * (4 * rateConst B E a k) ^ 2)
    hl hwc (fun t => (hw0 t).le) four_pos hwK
    (hc.mono fun ω hω => (((hZc hω).comp (by fun_prop) fun t ht => hmin ht).abs).div (hwc.comp (by fun_prop)).continuousOn fun t _ => (hw0 _).ne')
    (fun t ht => by
      have h3 : Measurable (cubic B a (min t B.last)) := by
        unfold cubic
        exact Finset.measurable_fun_sum _ fun x _ => (isTame_cube _ x).continuous.measurable.const_mul _
      exact (((h3.comp (map_path h hch (hmin ht).1).1).sub_const _).norm).div_const _)
    (fun t ω => div_nonneg (abs_nonneg _) (hw0 _).le) 3 fun t ht => by
      obtain ⟨g1, g2⟩ := fourth_moment_le h hch a ht
      have e (ω : Ω) : (|Z (min t B.last) ω| / w (min t B.last)) ^ (3 + 1) = Z t ω ^ 4 * (w t ^ 4)⁻¹ := by
        rw [min_eq_left ht.2, div_pow, div_eq_mul_inv, (by decide : Even (3 + 1)).pow_abs]
      simp only [e]
      refine ⟨g1.mul_const _, ?_⟩
      rw [integral_mul_const, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (hw0 t) 4)]
      exact g2
  have hle : ∀ᵐ ω ∂P, (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4 ≤ (∫ t in (0 : ℝ)..B.last, w t * (|Z (min t B.last) ω| / w (min t B.last))) ^ (3 + 1) := by
    filter_upwards [hc] with ω hω
    have e : ∫ t in (0 : ℝ)..B.last, w t * (|Z (min t B.last) ω| / w (min t B.last)) = ∫ t in (0 : ℝ)..B.last, |Z t ω| := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hl] at ht
      simp only [min_eq_left ht.2]
      exact mul_div_cancel₀ _ (hw0 t).ne'
    rw [e, sum_psi_eq h hch a hω, ← (by decide : Even 4).pow_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    have h3 : |∫ t in (0 : ℝ)..B.last, Z t ω| ≤ ∫ t in (0 : ℝ)..B.last, |Z t ω| := intervalIntegral.abs_integral_le_integral_abs hl
    rw [abs_mul, show |(-(1 / 3) : ℝ)| = 1 / 3 by norm_num [abs_of_nonneg]]
    have h4 := abs_nonneg (∫ t in (0 : ℝ)..B.last, Z t ω)
    exact le_trans (by linarith) h3
  have hm : AEStronglyMeasurable (fun ω => (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4) P :=
    (Finset.aestronglyMeasurable_fun_sum _ fun x _ => ((aestronglyMeasurable_psi h hch x).sub aestronglyMeasurable_const).const_mul (a x)).pow 4
  have h0 (ω : Ω) : 0 ≤ (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4 := (by decide : Even 4).pow_nonneg _
  have hi : Integrable (fun ω => (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4) P :=
    h1.mono' hm (hle.mono fun ω hω => by rw [Real.norm_of_nonneg (h0 ω)]; exact hω)
  refine ⟨hi, ?_⟩
  have hS := weight_sum_nonneg h a 0 k
  have hr := Real.rpow_nonneg h.r_pos.le B.α
  have h5 : ∫ ω, (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4 ∂P ≤ (64 * E * rateConst B E a k) ^ 2 := by
    refine (integral_mono_ae hi h1 hle).trans (h2.trans ?_)
    calc _ = 4096 * E * rateConst B E a k ^ 2 := by ring
      _ ≤ 4096 * E ^ 2 * rateConst B E a k ^ 2 := by
        have := le_self_pow₀ h.one_le two_ne_zero
        gcongr
      _ = _ := by ring
  rw [← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_iff.2 ⟨by positivity, h5⟩).trans ?_
  calc _ = 73728 * (E ^ 11 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20) := by rw [rateConst]; ring
    _ ≤ 2 ^ 17 * (E ^ 11 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- The constants are absorbed by the exponent of `Ξ ≥ 2`. -/
private theorem absorb {Ξ : ℝ} (hΞ : 2 ≤ Ξ) (C : ℝ) : 2 ^ 17 * (Ξ ^ C) ^ 11 ≤ Ξ ^ (17 + 11 * C) := by
  have hΞ0 : 0 < Ξ := two_pos.trans_le hΞ
  have e1 : Ξ ^ (17 : ℝ) = Ξ ^ 17 := Real.rpow_ofNat Ξ 17
  have e2 : Ξ ^ (11 * C) = (Ξ ^ C) ^ 11 := by rw [mul_comm, Real.rpow_mul hΞ0.le, Real.rpow_ofNat]
  rw [Real.rpow_add hΞ0, e1, e2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hΞ 17) (pow_nonneg (Real.rpow_nonneg hΞ0.le _) _)

end ResponseSquare

open ResponseSquare

/-- **Lemma 20.13, Fluctuations of the cubic function** (`Phi44Eps.LowerFluctuation.Stmt`, line 9195), from the size of the square (e.lower.usize). -/
theorem lowerFluctuation_of (h : Phi44Eps.LowerSquareSize.Stmt) : Phi44Eps.LowerFluctuation.Stmt := by
  refine (eventually_inputs h).mono fun Cw hCw G => (hCw G).mono fun S _ ⟨C, hC, hI⟩ => ⟨17 + 11 * C, by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e, he, hI⟩ := hI cΞ hcΞ
  refine ⟨e, he, fun B R hBc hB k a Ω _ P φ H hch => ?_⟩
  obtain ⟨hΞ, hB⟩ := hI B R hBc hB
  obtain ⟨h1, h2⟩ := fluctuation_le hB hch a
  refine ⟨h1, h2.trans ?_⟩
  have hr := Real.rpow_nonneg hB.r_pos.le B.α
  have hS := weight_sum_nonneg hB a 0 k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (absorb hΞ C) (sq_nonneg _)) hr) hS

end Phi44Eps.Proofs
