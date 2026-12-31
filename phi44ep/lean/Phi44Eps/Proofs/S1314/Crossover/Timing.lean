module

public import Phi44Eps.Proofs.S1314.Crossover.Growth
import Phi44Eps.Proofs.S8.CouplingSize.Size
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exit timing from response growth

Paper lines 5017–5025. The crossover factor is bounded by the length
ratio, which gives an integrable power bound in the length integral.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Crossover

theorem ell_le_self {ε : ℝ} {g : ℝ≥0∞} {v : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hv : 1 ≤ v) : crossoverFactor ε g v ≤ v := by
  let f := fun x => x - crossoverFactor ε g x
  have hd (x : ℝ) (hx : x ∈ Icc 1 v) :
      HasDerivAt f (1 - (min g 1).toReal * x ^ (ε-1)) x := by
    have hx0 : 0 < x := zero_lt_one.trans_le hx.1
    have hh := (hasDerivAt_id x).sub
      (((Real.hasDerivAt_rpow_const (p := ε) (Or.inl hx0.ne')).sub_const 1).const_mul ((min g 1).toReal / ε) |>.const_add 1)
    convert hh using 1
    · rfl
    · field_simp
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 v)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx1 := (interior_subset hx).1
      rw [(hd x (interior_subset hx)).deriv]
      have h := Real.rpow_le_rpow_of_exponent_le hx1 (show ε-1 ≤ 0 by linarith)
      rw [Real.rpow_zero] at h
      have hm := mul_le_mul (CouplingSize.min_toReal_le_one g) h (Real.rpow_nonneg (by linarith) _) zero_le_one
      linarith)
  have := hm (left_mem_Icc.2 hv) (right_mem_Icc.2 hv) hv
  dsimp [f] at this
  rw [crossoverFactor_one] at this
  linarith

private theorem abs_integral_bounds {f : ℝ → ℝ} {t a b : ℝ}
    (ha : 0 ≤ a) (hf : IntervalIntegrable f volume 0 t)
    (h : ∀ s ∈ uIcc 0 t, a ≤ f s ∧ f s ≤ b) :
    a * |t| ≤ |∫ s in (0:ℝ)..t, f s| ∧ |∫ s in (0:ℝ)..t, f s| ≤ b * |t| := by
  have h1 {x y : ℝ} (hxy : x ≤ y) (hi : IntervalIntegrable f volume x y)
      (hs : Icc x y ⊆ uIcc 0 t) :
      a * (y-x) ≤ |∫ s in x..y, f s| ∧ |∫ s in x..y, f s| ≤ b * (y-x) := by
    have hlow := intervalIntegral.integral_mono_on hxy intervalIntegrable_const hi (fun s hs' => (h s (hs hs')).1)
    have hupp := intervalIntegral.integral_mono_on hxy hi intervalIntegrable_const (fun s hs' => (h s (hs hs')).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hupp
    rw [abs_of_nonneg ((mul_nonneg ha (sub_nonneg.2 hxy)).trans hlow)]
    exact ⟨hlow, hupp⟩
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht, sub_zero] using h1 ht hf (by rw [uIcc_of_le ht])
  · rw [intervalIntegral.integral_symm t 0] at *
    simpa only [abs_of_nonpos ht, zero_sub, abs_neg] using h1 ht hf.symm (by rw [uIcc_comm, uIcc_of_le ht])

private theorem length_integral {K R ε A B : ℝ} {g : ℝ≥0∞} {θ : ℝ → ℝ}
    (hK : 0 < K) (hR : K ≤ R) (he : 0 < ε) (he1 : ε ≤ 1)
    (hA : 0 ≤ A) (hsmall : A*ε ≤ 1/3)
    (hint : IntervalIntegrable (fun r => θ r / r) volume K R)
    (hθ : ∀ r ∈ Icc K R, θ r ≤ Real.exp B * (R/r)^alphaExp ε *
      (crossoverFactor ε g (R/K) / crossoverFactor ε g (r/K))^ (-(1/3 : ℝ)+A*ε)) :
    (∫ r in K..R, θ r/r) ≤ Real.exp B * (R/K)^alphaExp ε *
      crossoverFactor ε g (R/K)^ (-(1/3 : ℝ)+A*ε) := by
  let V := Real.exp B * (R/K)^alphaExp ε *
      crossoverFactor ε g (R/K)^ (-(1/3 : ℝ)+A*ε)
  let p := 1/3 - A*ε
  have hR0 := hK.trans_le hR
  have hρ : 1 ≤ R/K := (le_div_iff₀ hK).2 (by simpa using hR)
  have hL : 0 < crossoverFactor ε g (R/K) := one_pos.trans_le (ell_one_le he hρ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hp : 0 ≤ p := sub_nonneg.2 hsmall
  have hp' : p ≤ 1/3 := by dsimp [p]; linarith [mul_nonneg hA he.le]
  have hpoint (r : ℝ) (hr : r ∈ Icc K R) : θ r/r ≤ V*K*r^(-2:ℝ) := by
    have hr0 := hK.trans_le hr.1
    have hv : 1 ≤ r/K := (le_div_iff₀ hK).2 (by simpa using hr.1)
    have hl := ell_one_le (g := g) he hv
    have hl0 : 0 < crossoverFactor ε g (r/K) := one_pos.trans_le hl
    have hratio : R/r = (R/K)/(r/K) := by field_simp
    have hpow : (crossoverFactor ε g (r/K)) ^ p / (r/K)^alphaExp ε ≤ (r/K)⁻¹ := by
      calc _ ≤ (r/K)^p / (r/K)^alphaExp ε :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hl0.le (ell_le_self he he1 hv) hp) (by positivity)
        _ = (r/K)^(p-alphaExp ε) := (Real.rpow_sub (by positivity) _ _).symm
        _ ≤ (r/K)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hv (by unfold alphaExp; linarith)
        _ = _ := Real.rpow_neg_one _
    have hc : Real.exp B * (R/r)^alphaExp ε *
      (crossoverFactor ε g (R/K) / crossoverFactor ε g (r/K))^ (-(1/3 : ℝ)+A*ε) =
      V * (crossoverFactor ε g (r/K)^p / (r/K)^alphaExp ε) := by
      rw [hratio, Real.div_rpow (by positivity : 0 ≤ R/K) (by positivity : 0 ≤ r/K),
        Real.div_rpow hL.le hl0.le]
      have heq : -(1/3 : ℝ)+A*ε = -p := by dsimp [p]; ring
      rw [heq, Real.rpow_neg hl0.le]
      dsimp [V]
      rw [heq]
      have hh := Real.rpow_pos_of_pos (div_pos hr0 hK) (alphaExp ε)
      field_simp
    have hθ' := (hθ r hr).trans (hc ▸ mul_le_mul_of_nonneg_left hpow hV)
    calc θ r/r ≤ (V * (r/K)⁻¹)/r := div_le_div_of_nonneg_right hθ' hr0.le
      _ = V*K*r^(-2:ℝ) := by rw [Real.rpow_neg hr0.le, Real.rpow_two]; field_simp
  have hcont : ContinuousOn (fun r : ℝ => V*K*r^(-2:ℝ)) (uIcc K R) := by
    intro x hx
    rw [uIcc_of_le hR] at hx
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (hK.trans_le hx.1).ne'))).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on hR hint hcont.intervalIntegrable hpoint
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (r := -2) (Or.inr ⟨by norm_num, by
    rw [uIcc_of_le hR]; exact fun hx => hK.not_ge hx.1⟩)]
  norm_num
  have hh : 0 ≤ V * K * R⁻¹ := by positivity
  have hEq : V*K*(K⁻¹ - R⁻¹) = V - V*K*R⁻¹ := by field_simp
  change V*K*((R^(-1:ℝ)-K^(-1:ℝ)) / (-1)) ≤ V
  rw [Real.rpow_neg_one, Real.rpow_neg_one]
  linarith

/-- Timing at an exit, expressed with its crossover factor. -/
theorem timing_log {K R ε A B c C t : ℝ} {g : ℝ≥0∞} {θ : ℝ → ℝ → ℝ}
    (hK : 0 < K) (hR : K ≤ R) (ht : t ≠ 0) (he : 0 < ε) (he1 : ε ≤ 1)
    (hA : 0 ≤ A) (hsmall : A*ε ≤ 1/3)
    (hc : 0 < c)
    (hi : IntervalIntegrable (fun s => θ s K) volume 0 t)
    (hj : ∀ s ∈ uIcc 0 t, IntervalIntegrable (fun r => θ s r/r) volume K R)
    (hk : IntervalIntegrable (fun s => ∫ r in K..R, θ s r/r) volume 0 t)
    (hupper : |∫ s in (0:ℝ)..t, θ s K| ≤ C)
    (hlower : c ≤ |∫ s in (0:ℝ)..t, (θ s K + ∫ r in K..R, θ s r/r)|)
    (hθ : ∀ s ∈ uIcc 0 t, ∀ r ∈ Icc K R,
      let L := crossoverFactor ε g (R/K) / crossoverFactor ε g (r/K)
      Real.exp (-B) * (R/r)^alphaExp ε * L^ (-(1/3 : ℝ)-A*ε) ≤ θ s r ∧
        θ s r ≤ Real.exp B * (R/r)^alphaExp ε * L^ (-(1/3 : ℝ)+A*ε)) :
    |alphaExp ε * Real.log (R/K) + Real.log |t| -
      (1/3:ℝ)*Real.log (crossoverFactor ε g (R/K))| ≤
      B + |Real.log C| + |Real.log (c/2)| + A*ε*Real.log (crossoverFactor ε g (R/K)) := by
  let L := crossoverFactor ε g (R/K)
  let X := (R/K)^alphaExp ε
  let lo := Real.exp (-B) * X * L^ (-(1/3 : ℝ)-A*ε)
  let up := Real.exp B * X * L^ (-(1/3 : ℝ)+A*ε)
  have hR0 := hK.trans_le hR
  have hρ := div_pos hR0 hK
  have hL : 0 < L := one_pos.trans_le (ell_one_le he ((le_div_iff₀ hK).2 (by simpa using hR)))
  have hlo : 0 < lo := by dsimp [lo, X]; positivity
  have hup : 0 < up := by dsimp [up, X]; positivity
  have hs (s : ℝ) (hs : s ∈ uIcc 0 t) : lo ≤ θ s K ∧ θ s K ≤ up := by
    have hh := hθ s hs K ⟨le_rfl, hR⟩
    rw [div_self hK.ne', crossoverFactor_one, div_one] at hh
    exact hh
  have hpos (s : ℝ) (hs : s ∈ uIcc 0 t) (r : ℝ) (hr : r ∈ Icc K R) : 0 ≤ θ s r := by
    have h1 : 0 < R/r := div_pos hR0 (hK.trans_le hr.1)
    have h2 : 0 < crossoverFactor ε g (r/K) := one_pos.trans_le (ell_one_le he ((le_div_iff₀ hK).2 (by simpa using hr.1)))
    exact le_trans (by positivity) (hθ s hs r hr).1
  have hle : lo * |t| ≤ C := (abs_integral_bounds hlo.le hi hs).1.trans hupper
  have hge : c ≤ (2*up) * |t| := hlower.trans (abs_integral_bounds (a := 0) (b := 2*up) le_rfl (hi.add hk)
    (fun s hs' => by
      have hh := length_integral (g := g) hK hR he he1 hA hsmall (hj s hs') (fun r hr => (hθ s hs' r hr).2)
      have hnon := intervalIntegral.integral_nonneg (μ := volume) hR (fun r hr => div_nonneg (hpos s hs' r hr) (hK.trans_le hr.1).le)
      exact ⟨by linarith [(hs s hs').1], by linarith [(hs s hs').2, show _ ≤ up from hh]⟩)).2
  have H1 := Real.log_le_log (mul_pos hlo (abs_pos.2 ht)) hle
  have H2 := Real.log_le_log (show 0 < c/2 by positivity)
    (show c/2 ≤ up*|t| by linarith)
  dsimp [lo, X] at H1
  dsimp [up, X] at H2
  rw [Real.log_mul (by positivity : 0 < Real.exp (-B) * (R/K)^alphaExp ε * L^ (-(1/3 : ℝ)-A*ε)).ne' (abs_pos.2 ht).ne',
    Real.log_mul (by positivity : 0 < Real.exp (-B) * (R/K)^alphaExp ε).ne' (Real.rpow_pos_of_pos hL _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hρ _).ne', Real.log_exp,
    Real.log_rpow hρ, Real.log_rpow hL] at H1
  rw [Real.log_mul (by positivity : 0 < Real.exp B * (R/K)^alphaExp ε * L^ (-(1/3 : ℝ)+A*ε)).ne' (abs_pos.2 ht).ne',
    Real.log_mul (by positivity : 0 < Real.exp B * (R/K)^alphaExp ε).ne' (Real.rpow_pos_of_pos hL _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hρ _).ne', Real.log_exp,
    Real.log_rpow hρ, Real.log_rpow hL] at H2
  exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log (c/2)), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log (c/2))]⟩

end Phi44Eps.Proofs.Crossover
