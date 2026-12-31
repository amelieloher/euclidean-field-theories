module

public import Phi44Eps.Proofs.S20.Response.Inputs
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Response.Moments
import Phi44Eps.Proofs.S20.Response.Pathwise
import Phi44Eps.Proofs.S20.Tangent.Push

/-!
# The response of the square (Lemma 20.7)

Paper `paper/phi44eps.tex`, `l.lower.response` (line 8925) and its proof (line 8933). Let `W_τ = ∑ₓ a(x)² (ρ_t(x)^{20} + ρ_τ(x)^{20})`. By e.lower.usize the function `b(x) = |a(x)| σ_t u_t(x)²` satisfies `∑ₓ b(x)² ρ_τ(x)^{16} ≤ (E ε)² W_τ`, and
by e.lower.size the mean of `W_τ` is at most `2E ∑ₓ a(x)² ρ_s(x)^{20}`. The response along one path (`sum_abs_flow_le`), Jensen's inequality and Fubini's theorem (`LowerFree.moment_integral_le`) give the bound (`response_le`). The target is
`lowerResponse_of`.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs

namespace ResponseSquare

variable {B : LowerBlock} {E : ℝ}

/-- `x⁴ y¹⁶ ≤ x²⁰ + y²⁰`. -/
private theorem pow_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 4 * y ^ 16 ≤ x ^ 20 + y ^ 20 := by
  rcases le_total x y with h | h
  · calc x ^ 4 * y ^ 16 ≤ y ^ 4 * y ^ 16 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 4) (pow_nonneg hy _)
      _ = y ^ 20 := by ring
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hx _)
  · calc x ^ 4 * y ^ 16 ≤ x ^ 4 * x ^ 16 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 16) (pow_nonneg hx _)
      _ = x ^ 20 := by ring
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hy _)

/-- `∫₀ᵗ e^{-a(t-s)} ds ≤ 2` for `a ≥ 1/2`. -/
theorem integral_exp_le {a t : ℝ} (ha : 1 / 2 ≤ a) : ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) ≤ 2 := by
  have ha0 : 0 < a := by linarith
  have h (s : ℝ) : HasDerivAt (fun s => Real.exp (-(a * (t - s))) / a) (Real.exp (-(a * (t - s)))) s := by
    have h1 : HasDerivAt (fun s => -(a * (t - s))) a s := (((hasDerivAt_id s).const_sub t).const_mul a).neg.congr_deriv (by ring)
    exact (h1.exp.div_const a).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s) ((by fun_prop : Continuous fun s => Real.exp (-(a * (t - s)))).intervalIntegrable 0 t), sub_self, mul_zero, neg_zero,
    Real.exp_zero]
  have h2 : 1 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
  linarith [div_nonneg (Real.exp_pos (-(a * (t - 0)))).le ha0.le]

/-- The weights of the level `τ` along a path: `W_τ = ∑ₓ a(x)² (ρ_t(x)^{20} + ρ_τ(x)^{20})`. -/
private noncomputable def weights (B : LowerBlock) (a : B.Fld) (t : ℝ) (p : ℝ → B.Fld) (τ : ℝ) : ℝ := ∑ x, a x ^ 2 * (B.ρ t (p t) x ^ 20 + B.ρ τ (p τ) x ^ 20)

private theorem weights_nonneg (h : Inputs B E) (a : B.Fld) (t : ℝ) (p : ℝ → B.Fld) (τ : ℝ) : 0 ≤ weights B a t p τ :=
  sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (add_nonneg (pow_nonneg (zero_le_one.trans (one_le_rho h t _ x)) _) (pow_nonneg (zero_le_one.trans (one_le_rho h τ _ x)) _))

/-- (e.lower.usize) for `b(x) = |a(x)| σ_t u_t(x)²`. -/
private theorem rate_le (h : Inputs B E) (a : B.Fld) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) (p : ℝ → B.Fld) (τ : ℝ) :
    √(∑ x, (|a x| * (B.σ t * B.u t (p t) x ^ 2)) ^ 2 * B.ρ τ (p τ) x ^ 16) ≤ E * B.ε * √(weights B a t p τ) := by
  have hE : 0 ≤ E * B.ε := mul_nonneg (zero_le_one.trans h.one_le) h.ε_pos.le
  rw [← Real.sqrt_sq hE, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [weights, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h1 := one_le_rho h t (p t) x
  have h2 := one_le_rho h τ (p τ) x
  obtain ⟨h3, h4⟩ := h.square t ht
  have h5 : (B.σ t * B.u t (p t) x ^ 2) ^ 2 ≤ (E * B.ε * B.ρ t (p t) x ^ 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg h3 (sq_nonneg _)) (h4 (p t) x) 2
  rw [mul_pow, sq_abs]
  calc _ ≤ a x ^ 2 * (E * B.ε * B.ρ t (p t) x ^ 2) ^ 2 * B.ρ τ (p τ) x ^ 16 := by gcongr
    _ = (E * B.ε) ^ 2 * (a x ^ 2 * (B.ρ t (p t) x ^ 4 * B.ρ τ (p τ) x ^ 16)) := by ring
    _ ≤ _ := by
      have := pow_mul_pow_le (zero_le_one.trans h1) (zero_le_one.trans h2)
      gcongr

/-- **Lemma 20.7** with the constants of `Inputs`. -/
theorem response_le (h : Inputs B E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (k a v : B.Fld) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld}
    {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom s k φ H P) {T : Ω → ℝ → B.Mat} (hT : ∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) s (T ω)) :
    Integrable (fun ω => ∑ x, |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ v) x|) P ∧
      ∫ ω, ∑ x, |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ v) x| ∂P ≤
        8 * E ^ 4 * B.ε * (Real.exp (-(B.α * (t - s))) + B.ε) * √(∑ x, a x ^ 2 * B.ρ s k x ^ 20) * √(sqNorm v) := by
  have hP := hch.isProbabilityMeasure
  have hE1 := h.one_le
  have hE : 0 ≤ E := zero_le_one.trans hE1
  have hε := h.ε_pos.le
  have hα := LowerKernel.alpha_bounds h.ε_pos h.ε_le
  have ht0 : t ∈ Set.Icc 0 B.last := ⟨hs.trans hst, ht⟩
  obtain ⟨hσ, -⟩ := h.square t ht0
  have hds : B.d s ≠ 0 := (LowerKernel.d_pos h.ε_pos h.ε_le h.r_pos s).ne'
  have hY : Integrable (fun ω => ∑ x, |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ v) x|) P := by
    refine integrable_finsetSum _ fun x _ => ?_
    have h1 := (pushFormula B h.ε_pos h.ε_le h.param h.r_pos s t hst k Ω P φ H hch T hT x (B.d s • v)).2.1
    simp only [smul_smul, inv_mul_cancel₀ hds, one_smul] at h1
    refine (h1.abs.const_mul |a x|).congr (.of_forall fun ω => ?_)
    simp only
    rw [abs_mul, abs_of_nonneg (mul_nonneg hσ (sq_nonneg _)), ← mul_assoc]
  refine ⟨hY, ?_⟩
  set S := ∑ x, a x ^ 2 * B.ρ s k x ^ 20 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho h s k x)) _)
  set D := 2 * E * √S with hD
  have hD0 : 0 ≤ D := by positivity
  -- the mean of the weights
  have hW (τ : ℝ) (hτ : τ ∈ Set.Icc s t) : Integrable (fun ω => weights B a t (B.path H ω) τ) P ∧ ∫ ω, weights B a t (B.path H ω) τ ∂P ≤ D ^ 2 := by
    have h1 (x : TorusSite B.N) := moment20 h hch hs hst ht x
    have h2 (x : TorusSite B.N) := moment20 h hch hs hτ.1 (hτ.2.trans ht) x
    have h3 (x : TorusSite B.N) : Integrable (fun ω => a x ^ 2 * (B.ρ t (B.path H ω t) x ^ 20 + B.ρ τ (B.path H ω τ) x ^ 20)) P := ((h1 x).1.add (h2 x).1).const_mul (a x ^ 2)
    refine ⟨integrable_finsetSum _ fun x _ => h3 x, ?_⟩
    unfold weights
    rw [integral_finsetSum _ fun x _ => h3 x]
    calc _ ≤ ∑ x, 2 * E * (a x ^ 2 * B.ρ s k x ^ 20) := by
          refine sum_le_sum fun x _ => ?_
          rw [integral_const_mul, integral_add (h1 x).1 (h2 x).1]
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h1 x).2 (h2 x).2) (sq_nonneg (a x))]
      _ = 2 * E * S := by rw [← mul_sum]
      _ ≤ (2 * E) ^ 2 * S := mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) hS0
      _ = D ^ 2 := by rw [hD, mul_pow (2 * E) (√S), Real.sq_sqrt hS0]
  -- the two terms
  obtain ⟨hi1, hb1⟩ := mean_le_of_sq (f := fun ω => √(weights B a t (B.path H ω) t)) (fun ω => Real.sqrt_nonneg _) hD0
    (by simpa only [Real.sq_sqrt (weights_nonneg h a t _ t)] using (hW t ⟨hst, le_rfl⟩).1) (by simpa only [Real.sq_sqrt (weights_nonneg h a t _ t)] using (hW t ⟨hst, le_rfl⟩).2)
  have hc := ae_continuousOn_path h hch
  have hrate {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici s)) : ContinuousOn (fun τ => √(weights B a t p τ)) (Set.Ici s) :=
    (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (continuousOn_const.add ((LowerFree.continuousOn_rho h.r_pos hp x).pow 20))).sqrt
  set Z : Ω → ℝ := fun ω => ∫ τ in (0 : ℝ)..(t - s), Real.exp (-(B.α * (t - s - τ))) * √(weights B a t (B.path H ω) (s + τ)) with hZ
  have hmem {τ : ℝ} (hτ : 0 ≤ τ) : s ≤ s + τ := le_add_of_nonneg_right hτ
  obtain ⟨hi2, hb2⟩ := LowerFree.moment_integral_le (P := P) (f := fun τ ω => √(weights B a t (B.path H ω) (s + τ))) (κ := fun τ => Real.exp (-(B.α * (t - s - τ)))) (K := 2) (M := D ^ 2)
    (sub_nonneg.2 hst) (by fun_prop) (fun τ => (Real.exp_pos _).le) two_pos (integral_exp_le (by linarith)) (hc.mono fun ω hω => (hrate hω).comp (by fun_prop) fun τ hτ => hmem hτ)
    (fun τ hτ => (Finset.measurable_fun_sum _ fun x _ => (((measurable_rho_path h hch hst x).pow_const 20).add ((measurable_rho_path h hch (hmem hτ) x).pow_const 20)).const_mul _).sqrt)
    (fun τ ω => Real.sqrt_nonneg _) 1 (fun τ hτ => by
      simpa only [one_add_one_eq_two, Real.sq_sqrt (weights_nonneg h a t _ _)] using hW (s + τ) ⟨hmem hτ.1, by linarith [hτ.2]⟩)
  have hZ0 (ω : Ω) : 0 ≤ Z ω := intervalIntegral.integral_nonneg (sub_nonneg.2 hst) fun τ _ => mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  obtain ⟨hi3, hb3⟩ := mean_le_of_sq hZ0 (D := 2 * D) (by positivity) hi2 (hb2.trans_eq (by ring))
  -- the bound along the paths
  set c := E * B.ε * √(sqNorm v) with hc'
  have hc0 : 0 ≤ c := by positivity
  have hle : ∀ᵐ ω ∂P, ∑ x, |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ v) x| ≤
      c * (E * Real.exp (-(B.α * (t - s)))) * √(weights B a t (B.path H ω) t) + c * (B.α * (E ^ 2 * B.ε)) * Z ω := by
    filter_upwards [hc, hT] with ω hω hTω
    set b : B.Fld := fun x => |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) with hb
    have hb0 (x : TorusSite B.N) : 0 ≤ b x := mul_nonneg (abs_nonneg _) (mul_nonneg hσ (sq_nonneg _))
    refine (sum_abs_flow_le h hs hst ht hω hTω hb0 v).trans ?_
    have h1 : √(sqNorm b) ≤ E * B.ε * √(weights B a t (B.path H ω) t) := by
      refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun x _ => ?_)) (rate_le h a ht0 (B.path H ω) t)
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_rho h t _ x))
    have h2 : ∫ τ in s..t, Real.exp (-(B.α * (t - τ))) * √(∑ x, b x ^ 2 * B.ρ τ (B.path H ω τ) x ^ 16) ≤ E * B.ε * Z ω := by
      have e : Z ω = ∫ τ in s..t, Real.exp (-(B.α * (t - τ))) * √(weights B a t (B.path H ω) τ) := by
        have := intervalIntegral.integral_comp_add_left (a := 0) (b := t - s) (fun τ => Real.exp (-(B.α * (t - τ))) * √(weights B a t (B.path H ω) τ)) s
        rw [add_zero, add_sub_cancel] at this
        rw [← this, hZ]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        simp only [sub_sub]
      have hii {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici s)) : IntervalIntegrable (fun τ => Real.exp (-(B.α * (t - τ))) * f τ) volume s t :=
        ((by fun_prop : Continuous fun τ => Real.exp (-(B.α * (t - τ)))).continuousOn.mul (hf.mono (by rw [Set.uIcc_of_le hst]; exact Set.Icc_subset_Ici_self))).intervalIntegrable
      rw [e, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hst (hii (continuousOn_rate h hω b 16)) ((hii (hrate hω)).const_mul _) fun τ _ => ?_
      exact (mul_le_mul_of_nonneg_left (rate_le h a ht0 (B.path H ω) τ) (Real.exp_pos _).le).trans_eq (by ring)
    have hαE : 0 ≤ B.α * (E ^ 2 * B.ε) := mul_nonneg (by linarith) (by positivity)
    calc _ ≤ (E * Real.exp (-(B.α * (t - s))) * (E * B.ε * √(weights B a t (B.path H ω) t)) + B.α * (E ^ 2 * B.ε) * (E * B.ε * Z ω)) * √(sqNorm v) := by gcongr
      _ = _ := by rw [hc']; ring
  have hαE : 0 ≤ c * (B.α * (E ^ 2 * B.ε)) := mul_nonneg hc0 (mul_nonneg (by linarith) (by positivity))
  have he := (Real.exp_pos (-(B.α * (t - s)))).le
  refine (integral_mono_ae hY ((hi1.const_mul _).add (hi3.const_mul _)) hle).trans ?_
  refine (integral_add (hi1.const_mul _) (hi3.const_mul _)).trans_le ?_
  rw [integral_const_mul, integral_const_mul]
  have h4 : E ≤ E ^ 2 := le_self_pow₀ hE1 two_ne_zero
  calc _ ≤ c * (E * Real.exp (-(B.α * (t - s)))) * D + c * (B.α * (E ^ 2 * B.ε)) * (2 * D) := by gcongr
    _ ≤ c * (4 * E ^ 2 * Real.exp (-(B.α * (t - s)))) * D + c * (2 * (E ^ 2 * B.ε)) * (2 * D) := by
        have h5 : E * Real.exp (-(B.α * (t - s))) ≤ 4 * E ^ 2 * Real.exp (-(B.α * (t - s))) := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg E]) he
        have h6 : B.α * (E ^ 2 * B.ε) ≤ 2 * (E ^ 2 * B.ε) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        gcongr
    _ = _ := by rw [hc', hD]; ring

end ResponseSquare

open ResponseSquare

/-- **Lemma 20.7, Response of the square** (`Phi44Eps.LowerResponse.Stmt`, line 8925), from the size of the square (e.lower.usize). -/
theorem lowerResponse_of (h : Phi44Eps.LowerSquareSize.Stmt) : Phi44Eps.LowerResponse.Stmt := by
  refine (eventually_inputs h).mono fun Cw hCw G => (hCw G).mono fun S _ ⟨C, hC, hI⟩ => ⟨3 + 4 * C, by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e, he, hI⟩ := hI cΞ hcΞ
  refine ⟨e, he, fun B R hBc hB s t hs hst ht k a v Ω _ P φ H hch T hT => ?_⟩
  obtain ⟨hΞ, hB⟩ := hI B R hBc hB
  obtain ⟨h1, h2⟩ := response_le hB hs hst ht k a v hch hT
  refine ⟨h1, h2.trans ?_⟩
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have h3 : 8 * (B.Ξ ^ C) ^ 4 ≤ B.Ξ ^ (3 + 4 * C) := by
    have e1 : B.Ξ ^ (3 + 4 * C) = B.Ξ ^ 3 * (B.Ξ ^ C) ^ 4 := by
      rw [Real.rpow_add hΞ0, mul_comm 4 C, Real.rpow_mul hΞ0.le]
      norm_cast
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ zero_le_two hΞ 3
  have := hB.ε_pos
  gcongr

end Phi44Eps.Proofs
