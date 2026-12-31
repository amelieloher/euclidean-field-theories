module

public import Phi44Eps.Proofs.S20.Step.Second
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Derivatives.Cut
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Step.Input
import Phi44Eps.Proofs.S20.Step.Regular
import Phi44Eps.Proofs.S20.Step.Split
import Phi44Eps.Proofs.S20.Step.Sums
import Phi44Eps.Proofs.S20.Step.Terms
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Step.Weight
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S20.Weights.Truncated
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The parts of `∂𝒲`

Paper `paper/phi44eps.tex`, Step 5 of the proof of Proposition 20.4 (lines 9313–9335). For a matrix `T(x',y)` that depends on the path the norms are `E[∑_{x',y} (1 + |x'-y|/r_t) T(x',y)²]`, with `t = 0` for the sums with a derivative in the coarse field and
with `t = K-1` for `∂w` and for the sum with `∂∂ψ`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerStep

open LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E 𝒩 : ℝ} {F : B.Fld → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} {Q : Ω → Pth B}

/-! ### The weights at two levels -/

theorem wt_last_le (hr : 0 < B.r₀) {t : ℝ} (ht : t ≤ B.last) (z : TorusSite B.N) : wt (B.len B.last) z ≤ Real.exp (B.last - t) * wt (B.len t) z := by
  have h := wt_le_mul (B.len_pos hr B.last) (len_anti hr ht) z
  have e : B.len t / B.len B.last = Real.exp (B.last - t) := by
    rw [div_eq_iff (B.len_pos hr _).ne', mul_comm]
    exact len_eq_mul B t B.last
  rwa [e] at h

theorem exp_mul_d (hF : Facts S G c C B R) (t : ℝ) : Real.exp (B.last - t) * B.d t = B.d B.last * Real.exp (-((B.α - 1) * (B.last - t))) := by
  rw [d_eq_mul hF.r_pos t B.last, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem exp_mul_d_le (hF : Facts S G c C B R) {t : ℝ} (ht : t ≤ B.last) : Real.exp (B.last - t) * B.d t ≤ B.d B.last := by
  rw [exp_mul_d hF]
  refine mul_le_of_le_one_right (hF.d_pos _).le (Real.exp_le_one_iff.2 ?_)
  have := (alpha_bounds hF.ε_pos hF.ε_le).1
  nlinarith

/-- A bound with the weight of the level `0` gives a bound with the weight of the level `K-1`. -/
theorem to_last (hF : Facts S G c C B R) {T : Ω → TorusSite B.N → TorusSite B.N → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ ω, ENNReal.ofReal (∑ x', ∑ y, wt B.r₀ (x' - y) * T ω x' y ^ 2) ∂P ≤ ENNReal.ofReal (A * B.d 0)) :
    ∫⁻ ω, ENNReal.ofReal (∑ x', ∑ y, wt (B.len B.last) (x' - y) * T ω x' y ^ 2) ∂P ≤ ENNReal.ofReal (A * B.d B.last) := by
  have hl := last_nonneg (B := B) hF.ε_pos
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans ((lintegral_ofReal_mul_le (Real.exp_pos (B.last - 0)).le h).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [mul_sum]
    refine sum_le_sum fun x' _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_assoc]
    have h1 := wt_last_le hF.r_pos hl (x' - y)
    rw [len_zero] at h1
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exp_mul_d_le hF hl) hA

/-! ### The gradient of `w` -/

theorem spread_w (hF : Facts S G c C B R) (hch : B.IsChain φ H P) (M : Model B P Q) {C₁ C₂ : ℝ} (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ x', ∑ y, wt (B.len B.last) (x' - y) * B.grad 0 (fun k => B.w F k x') (traj (Q ω) 0) y ^ 2) ∂P ≤ ENNReal.ofReal (Real.exp (-(B.last / 2)) * 𝒩 * B.d B.last) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hl := last_nonneg (B := B) hε
  have hT := hadm.trial
  have hN := hadm.pos
  have hW (z : TorusSite B.N) : 0 ≤ wt (B.len B.last) z := (wt_pos (B.len_pos hr _) z).le
  have hp (x' : TorusSite B.N) := CoarseDeriv.polyLipschitz_tilde hT (-1) x'
  have hm1 (x' y : TorusSite B.N) : Measurable fun k => B.grad (-1) (fun k' => B.tilde (-1) F k' x') k y := CoarseDeriv.measurable_grad (hp x') (-1) y
  have hm0 (x' y : TorusSite B.N) : Measurable fun k => B.grad 0 (fun k' => B.w F k' x') k y := CoarseDeriv.measurable_grad (isTame_w hε hε1 hr hT x').isTrialFunction.polyLipschitz 0 y
  have key (x' y : TorusSite B.N) : ∫⁻ k, ENNReal.ofReal (B.grad 0 (fun k => B.w F k x') k y ^ 2) ∂B.obsLaw 0 ≤ ∫⁻ k, ENNReal.ofReal (B.grad (-1) (fun k' => B.tilde (-1) F k' x') k y ^ 2) ∂B.obsLaw (-1) := by
    have h1 := lintegral_back_sq_le hF hch (s := -1) (t := 0) (by norm_num) (hm1 x' y) (v := fun _ => 1) measurable_const
    simp only [one_mul, lintegral_const] at h1
    have e1 (k : B.Fld) : B.grad 0 (fun k => B.w F k x') k y = B.back (-1) 0 (fun k' => B.grad (-1) (fun k' => B.tilde (-1) F k' x') k' y) k := CoarseDeriv.grad_back hε hε1 hr (by norm_num) (hp x') k y
    have e2 := lintegral_obs hF hch 0 ((hm0 x' y).pow_const 2).ennreal_ofReal
    rw [← e2]
    simp only [e1]
    refine h1.trans (lintegral_mono fun k => ?_)
    have := isProbabilityMeasure_stepLaw hF (-1) 0 k
    rw [measure_univ, mul_one]
  have hs1 (x' : TorusSite B.N) (k : B.Fld) : 0 ≤ ∑ y, wt (B.len B.last) (x' - y) * B.grad 0 (fun k => B.w F k x') k y ^ 2 := sum_nonneg fun y _ => mul_nonneg (hW _) (sq_nonneg _)
  have hms (x' y : TorusSite B.N) : Measurable fun k => wt (B.len B.last) (x' - y) * B.grad 0 (fun k => B.w F k x') k y ^ 2 := ((hm0 x' y).pow_const 2).const_mul _
  have hms1 (x' y : TorusSite B.N) : Measurable fun k => wt (B.len B.last) (x' - y) * B.grad (-1) (fun k' => B.tilde (-1) F k' x') k y ^ 2 := ((hm1 x' y).pow_const 2).const_mul _
  rw [M.level 0 ⟨by norm_num, hl⟩ (fun k => ENNReal.ofReal (∑ x', ∑ y, wt (B.len B.last) (x' - y) * B.grad 0 (fun k => B.w F k x') k y ^ 2))
    (Finset.measurable_fun_sum _ fun x' _ => Finset.measurable_fun_sum _ fun y _ => hms x' y).ennreal_ofReal]
  calc _ ≤ ∫⁻ k, ENNReal.ofReal (∑ x', ∑ y, wt (B.len B.last) (x' - y) * B.grad (-1) (fun k' => B.tilde (-1) F k' x') k y ^ 2) ∂B.obsLaw (-1) := by
        rw [lintegral_ofReal_sum _ (fun x' => Finset.measurable_fun_sum _ fun y _ => hms x' y) hs1,
          lintegral_ofReal_sum _ (fun x' => Finset.measurable_fun_sum _ fun y _ => hms1 x' y) fun x' k => sum_nonneg fun y _ => mul_nonneg (hW _) (sq_nonneg _)]
        refine sum_le_sum fun x' _ => ?_
        rw [lintegral_ofReal_sum _ (hms x') fun y k => mul_nonneg (hW _) (sq_nonneg _), lintegral_ofReal_sum _ (hms1 x') fun y k => mul_nonneg (hW _) (sq_nonneg _)]
        refine sum_le_sum fun y _ => ?_
        simp only [ENNReal.ofReal_mul (hW _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (key x' y) _
    _ ≤ ∫⁻ k, ENNReal.ofReal (Real.exp (B.last - -1) * ∑ x', ∑ y, wt (B.len (-1)) (x' - y) * B.grad (-1) (fun k' => B.tilde (-1) F k' x') k y ^ 2) ∂B.obsLaw (-1) := by
        refine lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_
        rw [mul_sum]
        refine sum_le_sum fun x' _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (wt_last_le hr (by linarith) _) (sq_nonneg _)
    _ ≤ ENNReal.ofReal (Real.exp (B.last - -1) * (B.d (-1) * 𝒩)) := lintegral_ofReal_mul_le (Real.exp_pos _).le (input_spread hF hadm)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc, exp_mul_d hF]
        have h2 : Real.exp (-((B.α - 1) * (B.last - -1))) ≤ Real.exp (-(B.last / 2)) := Real.exp_le_exp.2 (by nlinarith [(alpha_bounds hε hε1).1])
        have := hF.d_pos B.last
        calc _ ≤ B.d B.last * Real.exp (-(B.last / 2)) * 𝒩 := by gcongr
          _ = _ := by ring

/-! ### The sums with `∂ψ` -/

/-- `1 + |x'-y|/r ≤ (1 + |x-x'|/r)(1 + |x-y|/r)`. -/
private theorem wt_split {r : ℝ} (hr : 0 < r) (x x' y : TorusSite B.N) : wt r (x' - y) ≤ wt r (x - x') * wt r (x - y) := by
  rw [wt_sub_comm r x x']
  refine le_of_eq_of_le ?_ (wt_add_le hr (x' - x) (x - y))
  rw [sub_add_sub_cancel]

private theorem sum_first (hF : Facts S G c C B R) (hC : Coeff B E F 𝒩) (hE : 0 ≤ E) :
    ∑ y, ∑ x, ∫⁻ k, ENNReal.ofReal (E * (B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 21 * wt B.r₀ (x - y))) ∂B.obsLaw 0 ≤ ENNReal.ofReal (E * (E * B.d 0 * 𝒩)) := by
  have hr := hF.r_pos
  have hg (x y : TorusSite B.N) := measurable_grad_wbar hF.ε_pos hF.ε_le hr hC.trial x y
  have hm (y x : TorusSite B.N) : Measurable fun k => E * (B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 21 * wt B.r₀ (x - y)) :=
    ((((hg x y).pow_const 2).mul ((measurable_rho B 0 x).pow_const 21)).mul_const _).const_mul E
  have h0 (y x : TorusSite B.N) (k : B.Fld) : 0 ≤ E * (B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 21 * wt B.r₀ (x - y)) :=
    mul_nonneg hE (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _)) (wt_pos hr _).le)
  simp only [← fun y => lintegral_ofReal_sum (P := B.obsLaw 0) univ (hm y) (h0 y)]
  rw [← lintegral_ofReal_sum _ (fun y => Finset.measurable_fun_sum _ fun x _ => hm y x) fun y k => sum_nonneg fun x _ => h0 y x k]
  refine le_of_eq_of_le (lintegral_congr fun k => congrArg _ ?_) (lintegral_ofReal_mul_le hE hC.first)
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem spread_psi (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ y, ∑ x', wt B.r₀ (x' - y) * (∑ x, B.grad 0 (fun k => B.wbar F k x) (traj (Q ω) 0) y * B.gradPsi (traj (Q ω)) x x') ^ 2) ∂P ≤
      ENNReal.ofReal (E ^ 6 * (B.ε ^ 2 * (B.K : ℝ) ^ 2) * 𝒩 * B.d 0) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hd := hF.d_pos 0
  have hg (x y : TorusSite B.N) : Continuous fun k => B.grad 0 (fun k' => B.wbar F k' x) k y := (reg_grad (hC.smooth x) (isTame_wbar hε hε1 hr hC.trial x) y).1.continuous
  have key := time_conv M hF hD (ι := TorusSite B.N) (a := fun y k x => B.grad 0 (fun k' => B.wbar F k' x) k y) (fun y x => hg x y) (W := fun y _ x' => wt B.r₀ (x' - y))
    (fun _ x => measurable_const) (fun y q x' => (wt_pos hr _).le) (q := fun _ t => B.kKer t) (fun _ z => CoarseDeriv.continuous_kKer hε hε1 hr z)
    (v := fun t => wt (B.len t)) (fun t z => (wt_pos (B.len_pos hr t) z).le) (g := fun _ => 1) continuous_const (fun _ => one_pos)
    (fun _ t ht => ?_) (fun _ t ht => (hD.kernel t ht).1.trans_eq (mul_one E).symm) (D := E * (E * B.d 0 * 𝒩)) (by positivity)
    (m := fun y x => ∫⁻ k, ENNReal.ofReal (E * (B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 21 * wt B.r₀ (x - y))) ∂B.obsLaw 0) (sum_first hF hC (by linarith)) fun t ht y x x' => ?_
  · refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (sum_le_sum fun y _ => sum_le_sum fun x' _ => ?_)) (key.trans (ENNReal.ofReal_le_ofReal
      ((sq_const_integral_le hF (by positivity) (X := E ^ 6 * B.d 0 * 𝒩) (le_of_eq ?_)).trans_eq ?_)))
    · rw [sum_gradPsi_sq hF]
    · ring
    · ring
  · refine le_trans (sum_le_sum fun z _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt (B.len_pos hr t) z)) ((hD.kernel t ht).1.trans_eq (mul_one E).symm)
  · have hw := (wt_pos hr (x' - y)).le
    have h1 := two_le M hD hr (m := 4) (by norm_num) le_rfl ht.1 ht.2 (f := fun k => B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * wt B.r₀ (x' - y)) (((hg x y).measurable.pow_const 2).mul_const _)
      (fun k => mul_nonneg (sq_nonneg _) hw) x
    refine le_trans (le_of_eq (lintegral_congr fun ω => congrArg _ (by ring))) (h1.trans ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun k => ?_
    have hv := (wt_pos (B.len_pos hr t) (x - x')).le
    rw [← ENNReal.ofReal_mul hv]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp := rho_nonneg hr 0 k x
    have hv0 := (wt_pos hr (x - y)).le
    have h2 : wt B.r₀ (x' - y) ≤ wt (B.len t) (x - x') * wt B.r₀ (x - y) := by
      refine (wt_split hr x x' y).trans (mul_le_mul_of_nonneg_right ?_ hv0)
      have h3 := wt_anti (B.len_pos hr t) (len_anti hr ht.1) (x - x')
      rwa [len_zero] at h3
    have h3 := rho_pow_mono hr k x (show 4 ≤ 21 by norm_num)
    calc _ ≤ E * (B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * (wt (B.len t) (x - x') * wt B.r₀ (x - y)) * B.ρ 0 k x ^ 21) := by gcongr
      _ = _ := by ring

/-! ### The sums with `∂ψ̄` and `∂∂ψ̄` -/

theorem spread_bar (M : Model B P Q) (hF : Facts S G c C B R) (hr1 : 1 ≤ B.r₀) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ y, ∑ x', wt B.r₀ (x' - y) * (∑ x, B.grad 0 (fun k => B.wbar F k x) (traj (Q ω) 0) y * B.grad 0 (fun k => B.psiBar k x) (traj (Q ω) 0) x') ^ 2) ∂P ≤
      ENNReal.ofReal (2744 ^ 2 * E ^ 3 * (B.ε ^ 2 * (B.K : ℝ) ^ 2) * 𝒩 * B.d 0) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hl := last_nonneg (B := B) hε
  have hm : Measurable fun k => ∑ y, ∑ x', wt B.r₀ (x' - y) * (∑ x, B.grad 0 (fun k => B.wbar F k x) k y * B.grad 0 (fun k => B.psiBar k x) k x') ^ 2 :=
    Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun x' _ => ((Finset.measurable_fun_sum _ fun x _ => (measurable_grad_wbar hε hF.ε_le hr hC.trial x y).mul
      (measurable_grad_psiBar hε hF.ε_le hr hF.param x x')).pow_const 2).const_mul _
  rw [M.level 0 ⟨by norm_num, hl⟩ (fun k => ENNReal.ofReal (∑ y, ∑ x', wt B.r₀ (x' - y) * (∑ x, B.grad 0 (fun k => B.wbar F k x) k y * B.grad 0 (fun k => B.psiBar k x) k x') ^ 2)) hm.ennreal_ofReal]
  refine (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_).trans ((lintegral_ofReal_mul_le (show 0 ≤ 2744 ^ 2 * (E * B.ε * B.K) ^ 2 by positivity) hC.first).trans_eq (congrArg _ (by ring)))
  refine (sum_le_sum fun y _ => dpsi_sum hF hD hr1 k (fun x => B.grad 0 (fun k => B.wbar F k x) k y) (W := fun x' => wt B.r₀ (x' - y)) (V := fun x => wt B.r₀ (x - y)) (fun x' => (wt_pos hr _).le)
    fun x x' => (wt_split hr x x' y).trans_eq (mul_comm _ _)).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (by positivity)
  have h3 := rho_pow_mono hr k x (show 4 ≤ 21 by norm_num)
  have hv0 := (wt_pos hr (x - y)).le
  calc _ ≤ B.grad 0 (fun k => B.wbar F k x) k y ^ 2 * B.ρ 0 k x ^ 21 * wt B.r₀ (x - y) := by gcongr
    _ = _ := by ring

theorem spread_barTwo (M : Model B P Q) (hF : Facts S G c C B R) (hr1 : 1 ≤ B.r₀) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ x', ∑ y, wt B.r₀ (x' - y) * (∑ x, B.wbar F (traj (Q ω) 0) x * B.gradTwo (fun k => B.psiBar k x) (traj (Q ω) 0) y x') ^ 2) ∂P ≤
      ENNReal.ofReal (2744 ^ 3 * E ^ 4 * (B.ε ^ 2 * (B.K : ℝ) ^ 2) * 𝒩 * B.d 0) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hd := hF.d_pos 0
  have hl := last_nonneg (B := B) hε
  have hg2 (x y x' : TorusSite B.N) : Measurable fun k => B.gradTwo (fun k => B.psiBar k x) k y x' := by
    obtain ⟨-, C', m, -, h⟩ := reg_gradPsiBar hF hD x x'
    exact CoarseDeriv.measurable_grad ⟨C', m, h⟩ 0 y
  have hm : Measurable fun k => ∑ x', ∑ y, wt B.r₀ (x' - y) * (∑ x, B.wbar F k x * B.gradTwo (fun k => B.psiBar k x) k y x') ^ 2 :=
    Finset.measurable_fun_sum _ fun x' _ => Finset.measurable_fun_sum _ fun y _ => ((Finset.measurable_fun_sum _ fun x _ => (measurable_wbar hC.trial x).mul (hg2 x y x')).pow_const 2).const_mul _
  rw [M.level 0 ⟨by norm_num, hl⟩ (fun k => ENNReal.ofReal (∑ x', ∑ y, wt B.r₀ (x' - y) * (∑ x, B.wbar F k x * B.gradTwo (fun k => B.psiBar k x) k y x') ^ 2)) hm.ennreal_ofReal]
  refine (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_).trans ((lintegral_ofReal_mul_le (show 0 ≤ 2744 ^ 3 * E ^ 3 * B.ε ^ 2 * B.K ^ 2 * B.d 0 by positivity) hC.weight).trans_eq (congrArg _ (by ring)))
  refine (ddpsi_sum hF hD hr1 k (B.wbar F k)).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (rho_pow_mono hr k x (by norm_num)) (sq_nonneg _)

/-! ### The sum with `ψ - ψ̄` -/

theorem measurable_gradTwo_wbar (hF : Facts S G c C B R) (hC : Coeff B E F 𝒩) (x y x' : TorusSite B.N) : Measurable fun k => B.gradTwo (fun k => B.wbar F k x) k y x' := by
  obtain ⟨-, C', m, -, h⟩ := reg_grad (hC.smooth x) (isTame_wbar hF.ε_pos hF.ε_le hF.r_pos hC.trial x) x'
  exact CoarseDeriv.measurable_grad ⟨C', m, h⟩ 0 y

theorem spread_fluct (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ x', ∑ y, wt B.r₀ (x' - y) * (∑ x, B.gradTwo (fun k => B.wbar F k x) (traj (Q ω) 0) y x' * (B.psi (traj (Q ω)) x - B.psiBar (traj (Q ω) 0) x)) ^ 2) ∂P ≤
      ENNReal.ofReal (E ^ 4 * B.ε ^ 2 * 𝒩 * B.d 0) := by
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hd := hF.d_pos 0
  have hra := Real.rpow_nonneg hr.le B.α
  have hw (z : TorusSite B.N) := (wt_pos hr z).le
  have h := fluct_sum M hF hD (a := fun (p : TorusSite B.N × TorusSite B.N) k x => √(wt B.r₀ (p.1 - p.2)) * B.gradTwo (fun k => B.wbar F k x) k p.2 p.1) fun p x => (measurable_gradTwo_wbar hF hC x _ _).const_mul _
  have e1 (z : TorusSite B.N) (a b : B.Fld) : (∑ x, √(wt B.r₀ z) * a x * b x) ^ 2 = wt B.r₀ z * (∑ x, a x * b x) ^ 2 := by
    simp only [mul_assoc]
    rw [← mul_sum, mul_pow, Real.sq_sqrt (hw z)]
  have e2 (z : TorusSite B.N) (a : ℝ) : (√(wt B.r₀ z) * a) ^ 2 = wt B.r₀ z * a ^ 2 := by rw [mul_pow, Real.sq_sqrt (hw z)]
  simp only [e1, e2, Fintype.sum_prod_type] at h
  refine h.trans ((lintegral_mono fun k => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (?_ : _ ≤ ∑ x, ∑ y, ∑ y', B.ρ 0 k x ^ 21 * wt B.r₀ (y - y') * B.gradTwo (fun k' => B.wbar F k' x) k y y' ^ 2)
    (by positivity))).trans ((lintegral_ofReal_mul_le (by positivity) hC.second).trans (ENNReal.ofReal_le_ofReal ?_)))
  · rw [sum_congr rfl fun x' _ => sum_comm, sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun y _ => sum_le_sum fun x' _ => ?_
    rw [wt_sub_comm B.r₀ y x']
    have h3 := rho_pow_mono hr k x (show 20 ≤ 21 by norm_num)
    have := hw (x' - y)
    exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg this (sq_nonneg (B.gradTwo (fun k' => B.wbar F k' x) k y x')))).trans_eq (by ring)
  · have h1 := hD.mass 0
    rw [len_zero] at h1
    calc _ = E ^ 3 * B.ε ^ 2 * 𝒩 * B.d 0 * (B.d 0 * B.r₀ ^ B.α) := by ring
      _ ≤ E ^ 3 * B.ε ^ 2 * 𝒩 * B.d 0 * E := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

/-! ### The sum with `∂∂ψ` -/

private theorem second_level (hF : Facts S G c C B R) (hD : Data B E) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) (a k : B.Fld) :
    ∑ x', ∑ y, wt (B.len B.last) (x' - y) * (∑ x, 2 * a x * (B.σ t * B.u t k x) * B.kKer t (x - y) * B.kKer t (x - x')) ^ 2 ≤ 4 * E ^ 6 * B.ε ^ 2 * B.d B.last * ∑ x, a x ^ 2 * B.ρ t k x ^ 2 := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hd := hF.d_pos t
  have hdl := hF.d_pos B.last
  obtain ⟨k1, k2, -⟩ := hD.kernel t ht
  have hrt := B.len_pos hr t
  have hW (z : TorusSite B.N) : 0 ≤ wt (B.len t) z := (wt_pos hrt z).le
  have k0 : ∑ z, |B.kKer t z| ≤ E := (sum_le_sum fun z _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt hrt z)).trans k1
  have hrα : (B.len t ^ 3)⁻¹ * B.len t ^ (3 - B.α) ≤ E * B.d t := by
    have e1 : (B.len t ^ 3)⁻¹ * B.len t ^ (3 - B.α) = (B.len t ^ B.α)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hrt.le, ← Real.rpow_add hrt, ← Real.rpow_neg hrt.le]
      congr 1
      push_cast
      ring
    have h := hD.inv_mass t
    rw [e1, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hrt _)]
    rw [inv_le_iff_one_le_mul₀ hd] at h
    linarith
  have h1 (x' y : TorusSite B.N) : (∑ x, 2 * a x * (B.σ t * B.u t k x) * B.kKer t (x - y) * B.kKer t (x - x')) ^ 2 ≤
      4 * E ^ 4 * B.ε ^ 2 * B.d t * ∑ x, a x ^ 2 * B.ρ t k x ^ 2 * (|B.kKer t (x - y)| * |B.kKer t (x - x')|) := by
    refine (sq_sum_le univ (fun x => 2 * a x * (B.σ t * B.u t k x) * B.kKer t (x - y)) (fun x => |B.kKer t (x - x')|) _ (fun x _ => abs_nonneg _) fun x _ => (abs_mul _ _).le).trans ?_
    rw [sum_sub_right (fun z => |B.kKer t z|) x']
    have h2 (x : TorusSite B.N) : (2 * a x * (B.σ t * B.u t k x) * B.kKer t (x - y)) ^ 2 * |B.kKer t (x - x')| ≤ 4 * E ^ 3 * B.ε ^ 2 * B.d t * (a x ^ 2 * B.ρ t k x ^ 2 * (|B.kKer t (x - y)| * |B.kKer t (x - x')|)) := by
      have h3 := hD.linear t ht k x
      have h4 : B.kKer t (x - y) ^ 2 ≤ E * (B.len t ^ 3)⁻¹ * |B.kKer t (x - y)| := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (k2 _) (abs_nonneg _)
      have h5 := Real.rpow_nonneg hrt.le (3 - B.α)
      calc _ = 4 * a x ^ 2 * |B.kKer t (x - x')| * ((B.σ t * B.u t k x) ^ 2 * B.kKer t (x - y) ^ 2) := by ring
        _ ≤ 4 * a x ^ 2 * |B.kKer t (x - x')| * ((E * B.ε ^ 2 * B.len t ^ (3 - B.α) * B.ρ t k x ^ 2) * (E * (B.len t ^ 3)⁻¹ * |B.kKer t (x - y)|)) := by gcongr
        _ = 4 * a x ^ 2 * |B.kKer t (x - x')| * (E ^ 2 * B.ε ^ 2 * B.ρ t k x ^ 2 * |B.kKer t (x - y)|) * ((B.len t ^ 3)⁻¹ * B.len t ^ (3 - B.α)) := by ring
        _ ≤ 4 * a x ^ 2 * |B.kKer t (x - x')| * (E ^ 2 * B.ε ^ 2 * B.ρ t k x ^ 2 * |B.kKer t (x - y)|) * (E * B.d t) := by gcongr
        _ = _ := by ring
    calc _ ≤ E * ∑ x, 4 * E ^ 3 * B.ε ^ 2 * B.d t * (a x ^ 2 * B.ρ t k x ^ 2 * (|B.kKer t (x - y)| * |B.kKer t (x - x')|)) :=
          mul_le_mul k0 (sum_le_sum fun x _ => h2 x) (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by linarith)
      _ = _ := by
          rw [← mul_sum]
          ring
  have h3 (x : TorusSite B.N) : ∑ x', ∑ y, wt (B.len B.last) (x' - y) * (|B.kKer t (x - y)| * |B.kKer t (x - x')|) ≤ Real.exp (B.last - t) * E ^ 2 := by
    calc _ ≤ ∑ x', ∑ y, Real.exp (B.last - t) * ((|B.kKer t (x - x')| * wt (B.len t) (x - x')) * (|B.kKer t (x - y)| * wt (B.len t) (x - y))) := by
          refine sum_le_sum fun x' _ => sum_le_sum fun y _ => ?_
          have h4 : wt (B.len B.last) (x' - y) ≤ Real.exp (B.last - t) * (wt (B.len t) (x - x') * wt (B.len t) (x - y)) :=
            (wt_last_le hr ht.2 _).trans (mul_le_mul_of_nonneg_left (wt_split hrt x x' y) (Real.exp_pos _).le)
          refine (mul_le_mul_of_nonneg_right h4 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
          ring
      _ = Real.exp (B.last - t) * (∑ z, |B.kKer t z| * wt (B.len t) z) ^ 2 := by
          simp only [← mul_sum]
          rw [← sum_mul, sum_sub_left (fun z => |B.kKer t z| * wt (B.len t) z) x, sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (hW z)) k1 2) (Real.exp_pos _).le
  have hWl (z : TorusSite B.N) : 0 ≤ wt (B.len B.last) z := (wt_pos (B.len_pos hr _) z).le
  calc _ ≤ ∑ x', ∑ y, ∑ x, 4 * E ^ 4 * B.ε ^ 2 * B.d t * (a x ^ 2 * B.ρ t k x ^ 2) * (wt (B.len B.last) (x' - y) * (|B.kKer t (x - y)| * |B.kKer t (x - x')|)) := by
        refine sum_le_sum fun x' _ => sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (h1 x' y) (hWl _)).trans_eq ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = ∑ x, 4 * E ^ 4 * B.ε ^ 2 * B.d t * (a x ^ 2 * B.ρ t k x ^ 2) * ∑ x', ∑ y, wt (B.len B.last) (x' - y) * (|B.kKer t (x - y)| * |B.kKer t (x - x')|) := by
        rw [sum_congr rfl fun x' _ => sum_comm, sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ x, 4 * E ^ 4 * B.ε ^ 2 * B.d t * (a x ^ 2 * B.ρ t k x ^ 2) * (Real.exp (B.last - t) * E ^ 2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h3 x) (by positivity)
    _ = 4 * E ^ 6 * B.ε ^ 2 * (Real.exp (B.last - t) * B.d t) * ∑ x, a x ^ 2 * B.ρ t k x ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
        have h4 := exp_mul_d_le hF ht.2
        have : 0 ≤ ∑ x, a x ^ 2 * B.ρ t k x ^ 2 := sum_nonneg fun x _ => by positivity
        gcongr

private theorem sum_gradGradPsi_sq (hF : Facts S G c C B R) (q : Pth B) (a : B.Fld) (x' y : TorusSite B.N) :
    (∑ x, a x * gradGradPsi (traj q) x y x') ^ 2 = (∫ t in (0 : ℝ)..B.last, ∑ x, 2 * a x * (B.σ t * B.u t (traj q t) x) * B.kKer t (x - y) * B.kKer t (x - x')) ^ 2 := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hc (x : TorusSite B.N) : Continuous fun t => 2 * a x * (B.σ t * B.u t (traj q t) x) * B.kKer t (x - y) * B.kKer t (x - x') :=
    ((continuous_const.mul ((continuous_sigma hε hr).mul ((continuous_u hε hF.ε_le hr x).comp (continuous_id.prodMk (continuous_traj_time q))))).mul (CoarseDeriv.continuous_kKer hε hF.ε_le hr _)).mul
      (CoarseDeriv.continuous_kKer hε hF.ε_le hr _)
  rw [intervalIntegral.integral_finsetSum fun x _ => (hc x).intervalIntegrable _ _, ← neg_sq, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [gradGradPsi, mul_neg, neg_neg, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => by ring

theorem spread_psiTwo (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ x', ∑ y, wt (B.len B.last) (x' - y) * (∑ x, B.wbar F (traj (Q ω) 0) x * gradGradPsi (traj (Q ω)) x y x') ^ 2) ∂P ≤
      ENNReal.ofReal (4 * E ^ 8 * (B.ε ^ 2 * (B.K : ℝ) ^ 2) * 𝒩 * B.d B.last) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hd := hF.d_pos B.last
  have hP := M.prob
  have hwc (x : TorusSite B.N) : Continuous fun k => B.wbar F k x := (hC.smooth x).continuous
  have hck := CoarseDeriv.continuous_kKer (B := B) hε hε1 hr
  have hc (p : TorusSite B.N × TorusSite B.N) : Continuous (Function.uncurry fun (t : ℝ) (q : Pth B) => ∑ x, 2 * B.wbar F (traj q 0) x * (B.σ t * B.u t (traj q t) x) * B.kKer t (x - p.2) * B.kKer t (x - p.1)) := by
    refine continuous_finsetSum _ fun x _ => (((continuous_const.mul ((hwc x).comp ((continuous_traj_at 0).comp continuous_snd))).mul (((continuous_sigma hε hr).comp continuous_fst).mul ?_)).mul
      ((hck _).comp continuous_fst)).mul ((hck _).comp continuous_fst)
    exact (continuous_u hε hε1 hr x).comp (continuous_fst.prodMk continuous_traj)
  have key := minkowski (P := P) (Q := Q) M.meas (W := fun (p : TorusSite B.N × TorusSite B.N) _ => wt (B.len B.last) (p.1 - p.2)) (fun p => measurable_const) (fun p q => (wt_pos (B.len_pos hr _) _).le)
    (f := fun p t q => ∑ x, 2 * B.wbar F (traj q 0) x * (B.σ t * B.u t (traj q t) x) * B.kKer t (x - p.2) * B.kKer t (x - p.1)) hc (one_pos.trans_le (one_le_last (B := B) hε hε1))
    (κ := fun _ => 2 * E ^ 4 * B.ε * √(𝒩 * B.d B.last) * 1) continuous_const (fun _ => by have := Real.sqrt_pos.2 (mul_pos hN hd); positivity) fun t ht => ?_
  · simp only [Fintype.sum_prod_type] at key
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (sum_le_sum fun x' _ => sum_le_sum fun y _ => ?_)) (key.trans (ENNReal.ofReal_le_ofReal
      ((sq_const_integral_le hF (by positivity) (X := 4 * E ^ 8 * (𝒩 * B.d B.last)) (le_of_eq ?_)).trans_eq ?_)))
    · rw [sum_gradGradPsi_sq hF]
    · ring
    · ring
  · simp only [Fintype.sum_prod_type]
    have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
    have f1 : ∫⁻ ω, ENNReal.ofReal (∑ x, B.wbar F (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 2) ∂P ≤ ENNReal.ofReal (E * (E * 𝒩)) := by
      rw [lintegral_ofReal_sum _ (f := fun x ω => B.wbar F (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 2)
        (fun x => (((hwc x).measurable.comp (hmt 0)).pow_const 2).mul (((measurable_rho B t x).comp (hmt t)).pow_const 2)) fun x ω => mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _)]
      calc _ ≤ ∑ x, ∫⁻ k, ENNReal.ofReal (E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) ∂B.obsLaw 0 := by
            refine sum_le_sum fun x _ => (two_le M hD hr (m := 2) (by norm_num) le_rfl ht.1 ht.2 ((hwc x).measurable.pow_const 2) (fun k => sq_nonneg _) x).trans (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_)
            have := rho_pow_mono hr k x (show 2 ≤ 20 by norm_num)
            gcongr
        _ = ∫⁻ k, ENNReal.ofReal (E * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20) ∂B.obsLaw 0 := by
            rw [← lintegral_ofReal_sum _ (f := fun x k => E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) (fun x => (((hwc x).measurable.pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)).const_mul E)
              fun x k => mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _))]
            simp only [mul_sum]
        _ ≤ _ := lintegral_ofReal_mul_le (by linarith) hC.weight
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (second_level hF hD ht (B.wbar F (traj (Q ω) 0)) (traj (Q ω) t))).trans ((lintegral_ofReal_mul_le (by positivity) f1).trans_eq (congrArg _ ?_))
    have h1 := Real.sq_sqrt (mul_pos hN hd).le
    calc _ = 4 * E ^ 8 * B.ε ^ 2 * (𝒩 * B.d B.last) := by ring
      _ = 4 * E ^ 8 * B.ε ^ 2 * √(𝒩 * B.d B.last) ^ 2 := by rw [h1]
      _ = _ := by ring

end Phi44Eps.Proofs.LowerStep
