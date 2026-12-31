module

public import Phi44Eps.Statements.S20.BlockStatement
public import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Step.Input
import Phi44Eps.Proofs.S20.Step.Split
import Phi44Eps.Proofs.S20.Step.Sums
import Phi44Eps.Proofs.S20.Step.Terms
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proposition 20.4, the slow variation

Paper `paper/phi44eps.tex`, Step 4 of the proof (lines 9307–9312): `r_K ‖∇𝒲‖ ≤ Ξ^{C'} ε 𝒩^{1/2}`. The gradient of `𝒴` falls on the kernel `k_t` and gives the factor `1/r_t`; the gradients of `ℳ` and `ℛ` give the factor `1/r_0`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LowerStep

open LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E 𝒩 : ℝ} {F : B.Fld → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} {Q : Ω → Pth B}

/-- The unit vector of the direction `i`. -/
private abbrev unit (B : LowerBlock) (i : Fin 3) : TorusSite B.N := Pi.single i 1

private theorem diff_gradPsi_sq (hF : Facts S G c C B R) (q : Pth B) (a : B.Fld) (i : Fin 3) (y : TorusSite B.N) :
    torusDiff i (fun y => ∑ x, a x * B.gradPsi (traj q) x y) y ^ 2 =
      (∫ t in (0 : ℝ)..B.last, ∑ x, a x * (B.σ t * B.u t (traj q t) x ^ 2) * (B.kKer t (x - y - unit B i) - B.kKer t (x - y))) ^ 2 := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hc (x z : TorusSite B.N) : Continuous fun t => B.σ t * B.u t (traj q t) x ^ 2 * B.kKer t z :=
    ((continuous_sigma hε hr).mul (((continuous_u hε hF.ε_le hr x).comp (continuous_id.prodMk (continuous_traj_time q))).pow 2)).mul (CoarseDeriv.continuous_kKer hε hF.ε_le hr _)
  have e (t : ℝ) (x : TorusSite B.N) : a x * (B.σ t * B.u t (traj q t) x ^ 2) * (B.kKer t (x - y - unit B i) - B.kKer t (x - y)) =
      a x * (B.σ t * B.u t (traj q t) x ^ 2 * B.kKer t (x - (y + unit B i)) - B.σ t * B.u t (traj q t) x ^ 2 * B.kKer t (x - y)) := by
    rw [sub_add_eq_sub_sub]
    ring
  simp only [e]
  have h1 (x : TorusSite B.N) : Continuous fun t => a x * (B.σ t * B.u t (traj q t) x ^ 2 * B.kKer t (x - (y + unit B i)) - B.σ t * B.u t (traj q t) x ^ 2 * B.kKer t (x - y)) :=
    continuous_const.mul ((hc x _).sub (hc x _))
  rw [intervalIntegral.integral_finsetSum fun x _ => (h1 x).intervalIntegrable _ _, ← neg_sq, torusDiff, ← sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((hc x _).intervalIntegrable _ _) ((hc x _).intervalIntegrable _ _), LowerBlock.gradPsi, LowerBlock.gradPsi]
  ring

private theorem integral_inv_len_le (hF : Facts S G c C B R) {a : ℝ} (ha : 0 ≤ a) : (∫ t in (0 : ℝ)..B.last, a * (B.len t)⁻¹) ^ 2 ≤ a ^ 2 * ((B.len B.last)⁻¹) ^ 2 := by
  have hr := hF.r_pos
  have hl := last_nonneg (B := B) hF.ε_pos
  have e (t : ℝ) : (B.len t)⁻¹ = B.r₀⁻¹ * Real.exp t := by rw [LowerBlock.len, mul_inv, Real.exp_neg, inv_inv]
  have h1 : ∫ t in (0 : ℝ)..B.last, a * (B.len t)⁻¹ = a * (B.r₀⁻¹ * (Real.exp B.last - 1)) := by
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  have h2 := Real.one_le_exp hl
  rw [h1, ← mul_pow, e]
  refine pow_le_pow_left₀ (mul_nonneg ha (mul_nonneg (inv_nonneg.2 hr.le) (by linarith))) ?_ 2
  gcongr
  linarith

private theorem slow_Y (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (B.sqGrad (B.termY F (traj (Q ω)))) ∂P ≤ ENNReal.ofReal (3 * E ^ 6 * B.ε ^ 2 * 𝒩 * ((B.len B.last)⁻¹) ^ 2) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hw (x : TorusSite B.N) : Measurable fun k => B.wbar F k x := measurable_wbar hC.trial x
  have hq (i : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) : ∑ z, |B.kKer t (z - unit B i) - B.kKer t z| ≤ E * (B.len t)⁻¹ := by
    refine le_of_eq_of_le ?_ ((hD.kernel t ht).2.2 i)
    rw [← sum_sub_right (fun z => |torusDiff i (B.kKer t) z|) (unit B i)]
    refine sum_congr rfl fun z _ => ?_
    rw [torusDiff, sub_add_cancel, abs_sub_comm]
  have hck := CoarseDeriv.continuous_kKer (B := B) hε hF.ε_le hr
  have key := time_conv M hF hD (ι := Fin 3) (a := fun _ k => B.wbar F k) (fun _ x => (hC.smooth x).continuous) (W := fun _ _ _ => 1) (fun _ x => measurable_const) (fun _ q x => zero_le_one)
    (q := fun i t z => B.kKer t (z - unit B i) - B.kKer t z) (fun i z => (hck _).sub (hck _)) (v := fun _ _ => 1) (fun t z => zero_le_one) (g := fun t => (B.len t)⁻¹)
    ((continuous_len B).inv₀ fun t => (B.len_pos hr t).ne') (fun t => inv_pos.2 (B.len_pos hr t)) hq (fun i t ht => by simpa only [mul_one] using hq i t ht) (D := 3 * (E ^ 2 * 𝒩)) (by positivity)
    (m := fun _ x => ∫⁻ k, ENNReal.ofReal (E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) ∂B.obsLaw 0) ?_ fun t ht _ x x' => ?_
  · refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (sum_le_sum fun i _ => sum_le_sum fun y _ => ?_)) (key.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [one_mul]
      exact (diff_gradPsi_sq hF (Q ω) (B.wbar F (traj (Q ω) 0)) i y).le
    · refine (integral_inv_len_le hF (by positivity)).trans_eq ?_
      have h1 := Real.sq_sqrt (show 0 ≤ 3 * (E ^ 2 * 𝒩) by positivity)
      calc _ = E ^ 4 * B.ε ^ 2 * √(3 * (E ^ 2 * 𝒩)) ^ 2 * ((B.len B.last)⁻¹) ^ 2 := by ring
        _ = _ := by rw [h1]; ring
  · have h1 : ∑ x, ∫⁻ k, ENNReal.ofReal (E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) ∂B.obsLaw 0 ≤ ENNReal.ofReal (E ^ 2 * 𝒩) := by
      rw [← lintegral_ofReal_sum _ (f := fun x k => E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) (fun x => (((hw x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)).const_mul E)
        fun x k => mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr 0 k x) _))]
      simp only [← mul_sum]
      exact (lintegral_ofReal_mul_le (by linarith) hC.weight).trans_eq (congrArg _ (by ring))
    rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right h1 _
  · simp only [mul_one, ENNReal.ofReal_one, one_mul]
    refine (two_le M hD hr (m := 4) (by norm_num) le_rfl ht.1 ht.2 ((hw x).pow_const 2) (fun k => sq_nonneg _) x).trans (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_)
    have := rho_pow_mono hr k x (show 4 ≤ 20 by norm_num)
    gcongr

private theorem slow_R (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (B.sqGrad (B.termR F (traj (Q ω)))) ∂P ≤ ENNReal.ofReal (E ^ 4 * B.ε ^ 2 * 𝒩 * (B.r₀⁻¹) ^ 2) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hd := hF.d_pos 0
  have hra := Real.rpow_nonneg hr.le B.α
  have hgm (x y : TorusSite B.N) := measurable_grad_wbar hε hF.ε_le hr hC.trial x y
  have ha (p : Fin 3 × TorusSite B.N) (x : TorusSite B.N) : Measurable fun k => torusDiff p.1 (B.grad 0 (fun k' => B.wbar F k' x) k) p.2 := (hgm x _).sub (hgm x _)
  have h := fluct_sum M hF hD (a := fun (p : Fin 3 × TorusSite B.N) k x => torusDiff p.1 (B.grad 0 (fun k' => B.wbar F k' x) k) p.2) ha
  have hsq (v : B.Fld) : ∑ p : Fin 3 × TorusSite B.N, torusDiff p.1 v p.2 ^ 2 = B.sqGrad v := Fintype.sum_prod_type _
  have e1 (ω : Ω) (p : Fin 3 × TorusSite B.N) : ∑ x, torusDiff p.1 (B.grad 0 (fun k' => B.wbar F k' x) (traj (Q ω) 0)) p.2 * (B.psi (traj (Q ω)) x - B.psiBar (traj (Q ω) 0) x) =
      torusDiff p.1 (B.termR F (traj (Q ω))) p.2 := by
    simp only [torusDiff, LowerBlock.termR]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  simp only [e1, hsq] at h
  calc _ ≤ _ := h
    _ ≤ ∫⁻ k, ENNReal.ofReal (E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, B.ρ 0 k x ^ 21 * B.sqGrad (B.grad 0 (fun k' => B.wbar F k' x) k)) ∂B.obsLaw 0 := by
        refine lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_
        rw [sum_comm]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        rw [← sum_mul, hsq, mul_comm]
        exact mul_le_mul_of_nonneg_right (rho_pow_mono hr k x (by norm_num)) (LowerReduction.sqGrad_nonneg _)
    _ ≤ _ := by
        refine (lintegral_ofReal_mul_le (by positivity) hC.mixed).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := hD.mass 0
        rw [len_zero] at h1
        calc _ = E ^ 3 * B.ε ^ 2 * (B.r₀⁻¹) ^ 2 * 𝒩 * (B.d 0 * B.r₀ ^ B.α) := by ring
          _ ≤ E ^ 3 * B.ε ^ 2 * (B.r₀⁻¹) ^ 2 * 𝒩 * E := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring

private theorem sq_four (a b c d : ℝ) : (a + b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a - d), sq_nonneg (b + c), sq_nonneg (b - d), sq_nonneg (c + d)]

private theorem slow_le (hc : 0 < c) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) {C₁ C₂ : ℝ} (hΞ : B.Ξ ^ C₂ * B.ε ^ 2 ≤ 1) (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    B.len B.K ^ 2 * ∫ k, B.sqGrad (B.tilde B.last (B.next F) k) ∂B.obsLaw B.last ≤ 84 * E ^ 6 * B.ε ^ 2 * 𝒩 := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hT := hC.trial
  have hl := last_nonneg (B := B) hε
  have hlK := B.len_pos hr B.last
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hF.param (isChainBase_top B.N)
  replace hch : B.IsChain φ H P := hch
  obtain ⟨L, V, hd, M⟩ := exists_model hF hch
  have hNt : IsTrialFunction (B.next F) := (blockIdentity B hε hε1 hF.param hr F hT Ω P φ H hch).2.2.2.2.1
  set Q : Ω → Pth B := fun ω => L (H (B.len B.last) ω) + V ω
  have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
  have hsq (v : B.Fld) : ∑ p : Fin 3 × TorusSite B.N, torusDiff p.1 v p.2 ^ 2 = B.sqGrad v := Fintype.sum_prod_type _
  have e1 (v : B.Fld) (i : Fin 3) (x : TorusSite B.N) : ∑ y, ((Pi.single (x + unit B i) (1 : ℝ) : B.Fld) y - (Pi.single x (1 : ℝ) : B.Fld) y) * v y = torusDiff i v x := by
    simp [sub_mul, sum_sub_distrib, Pi.single_apply, torusDiff]
  have h1 := mean_sum M hε hε1 hr hF.param hT (ι := Fin 3 × TorusSite B.N) (fun p y => (Pi.single (p.2 + unit B p.1) (1 : ℝ) : B.Fld) y - (Pi.single p.2 (1 : ℝ) : B.Fld) y) (v := fun _ _ => 1)
    (fun x => measurable_const) (fun x k => zero_le_one) hNt
  simp only [e1, one_mul, hsq] at h1
  have hg {v : Ω → B.Fld} (hv : ∀ y, Measurable fun ω => v ω y) : Measurable fun ω => B.sqGrad (v ω) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun x _ => ((hv _).sub (hv _)).pow_const 2
  have hwm (y : TorusSite B.N) : Measurable fun k => B.w F k y := (isTame_w hε hε1 hr hT y).continuous.measurable
  have hw2 : Measurable fun k => B.sqGrad (B.w F k) := Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun x _ => ((hwm _).sub (hwm _)).pow_const 2
  have hMm (y : TorusSite B.N) := measurable_termM hε hε1 hr hF.param hT y
  have hM2 : Measurable fun k => B.sqGrad (B.termM F k) := Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun x _ => ((hMm _).sub (hMm _)).pow_const 2
  have h2 := split_le (P := P) (ι := Fin 4) (n := 4) (by norm_num) (f := fun ω => B.sqGrad (B.termW F (traj (Q ω))))
    (a := ![fun ω => B.sqGrad (B.w F (traj (Q ω) 0)), fun ω => B.sqGrad (B.termY F (traj (Q ω))), fun ω => B.sqGrad (B.termM F (traj (Q ω) 0)), fun ω => B.sqGrad (B.termR F (traj (Q ω)))])
    (A := ![(B.r₀⁻¹) ^ 2 * 𝒩, 3 * E ^ 6 * B.ε ^ 2 * 𝒩 * ((B.len B.last)⁻¹) ^ 2, E * B.ε ^ 2 * (B.r₀⁻¹) ^ 2 * (E * 𝒩), E ^ 4 * B.ε ^ 2 * 𝒩 * (B.r₀⁻¹) ^ 2]) ?_ ?_ ?_ ?_ ?_
  · have h3 := (integral_le_of_lintegral (fun k => LowerReduction.sqGrad_nonneg _)
      (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun x _ => ((measurable_tilde hNt _ _).sub (measurable_tilde hNt _ _)).pow_const 2).aestronglyMeasurable
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => by fin_cases i <;> simp <;> positivity)) (h1.trans h2)).2
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans ?_
    have k1 : B.len B.K ≤ B.len B.last := len_anti hr (by rw [LowerBlock.last]; linarith)
    have k0 := B.len_pos hr B.K
    have k2 : B.len B.K ^ 2 * ((B.len B.last)⁻¹) ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) ((mul_inv_le_iff₀ hlK).2 (by linarith))
    have k3 : B.len B.K ^ 2 * (B.r₀⁻¹) ^ 2 = Real.exp (-(2 * B.K)) := by
      rw [← mul_pow, LowerBlock.len, mul_right_comm, mul_inv_cancel₀ hr.ne', one_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have k4 : Real.exp (-(2 * B.K)) ≤ 16 * B.ε ^ 2 := by
      have h5 := Real.add_one_le_exp ((B.K : ℝ) / 2)
      have hK := one_le_K (B := B) hε
      have h6 : 1 ≤ B.ε * (B.K : ℝ) ^ 2 := by
        have h7 := pow_le_pow_left₀ (Real.rpow_nonneg hε.le _) (K_ge (B := B)) 2
        have h8 : (B.ε ^ (-(1 / 2) : ℝ)) ^ 2 = B.ε⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_neg_one]
          norm_num
        rw [h8, inv_le_iff_one_le_mul₀ hε] at h7
        linarith
      have h9 : (B.K : ℝ) ^ 4 / 16 ≤ Real.exp (2 * B.K) := by
        have h10 := pow_le_pow_left₀ (by positivity) ((by linarith : (B.K : ℝ) / 2 ≤ Real.exp ((B.K : ℝ) / 2))) 4
        rw [← Real.exp_nat_mul] at h10
        refine le_of_eq_of_le (by ring) (h10.trans_eq ?_)
        congr 1
        push_cast
        ring
      have h11 : 1 ≤ (B.ε * (B.K : ℝ) ^ 2) ^ 2 := one_le_pow₀ h6
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      calc _ ≤ 16 * B.ε ^ 2 * ((B.K : ℝ) ^ 4 / 16) := h11.trans_eq (by ring)
        _ ≤ _ := by gcongr
    have k5 : Real.exp (-(2 * B.K)) ≤ 1 := Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) B.K; linarith)
    have k7 : E ^ 2 ≤ E ^ 6 := pow_le_pow_right₀ hE (by norm_num)
    have k8 : E ^ 4 ≤ E ^ 6 := pow_le_pow_right₀ hE (by norm_num)
    have k9 : 1 ≤ E ^ 6 := one_le_pow₀ hE
    set T := E ^ 6 * B.ε ^ 2 * 𝒩 with hTd
    have hT0 : 0 ≤ T := by positivity
    have t1 : Real.exp (-(2 * B.K)) * 𝒩 ≤ 16 * T := by
      calc _ ≤ 16 * B.ε ^ 2 * 𝒩 := mul_le_mul_of_nonneg_right k4 hN.le
        _ ≤ 16 * B.ε ^ 2 * 𝒩 * E ^ 6 := le_mul_of_one_le_right (by positivity) k9
        _ = _ := by rw [hTd]; ring
    have t2 : B.len B.K ^ 2 * ((B.len B.last)⁻¹) ^ 2 * (3 * T) ≤ 1 * (3 * T) := mul_le_mul_of_nonneg_right k2 (by linarith)
    have t3 : Real.exp (-(2 * B.K)) * (E ^ 2 * B.ε ^ 2 * 𝒩) ≤ 1 * T := by
      refine mul_le_mul k5 ?_ (by positivity) zero_le_one
      rw [hTd]
      gcongr
    have t4 : Real.exp (-(2 * B.K)) * (E ^ 4 * B.ε ^ 2 * 𝒩) ≤ 1 * T := by
      refine mul_le_mul k5 ?_ (by positivity) zero_le_one
      rw [hTd]
      gcongr
    rw [← k3] at t1 t3 t4
    calc _ = 4 * (B.len B.K ^ 2 * (B.r₀⁻¹) ^ 2 * 𝒩 + B.len B.K ^ 2 * ((B.len B.last)⁻¹) ^ 2 * (3 * T) + B.len B.K ^ 2 * (B.r₀⁻¹) ^ 2 * (E ^ 2 * B.ε ^ 2 * 𝒩) +
          B.len B.K ^ 2 * (B.r₀⁻¹) ^ 2 * (E ^ 4 * B.ε ^ 2 * 𝒩)) := by rw [hTd]; ring
      _ ≤ 84 * T := by linarith
      _ = _ := by rw [hTd]; ring
  · intro i
    fin_cases i
    · exact hw2.comp (hmt 0)
    · exact hg fun y => measurable_termY hε hε1 hr hT (measurable_path M) y
    · exact hM2.comp (hmt 0)
    · exact hg fun y => measurable_termR hε hε1 hr hF.param hT (measurable_path M) y
  · intro i ω
    fin_cases i <;> exact LowerReduction.sqGrad_nonneg _
  · intro i
    fin_cases i <;> simp <;> positivity
  · intro ω
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [LowerBlock.sqGrad, sqNorm]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y _ => le_of_eq_of_le ?_ (sq_four _ _ _ _)
    simp only [torusDiff, LowerBlock.termW, Pi.add_apply, Pi.sub_apply]
    ring
  · intro i
    fin_cases i
    · change ∫⁻ ω, ENNReal.ofReal (B.sqGrad (B.w F (traj (Q ω) 0))) ∂P ≤ ENNReal.ofReal ((B.r₀⁻¹) ^ 2 * 𝒩)
      rw [M.level 0 ⟨by norm_num, hl⟩ (fun k => ENNReal.ofReal (B.sqGrad (B.w F k))) hw2.ennreal_ofReal]
      refine (input_slow hc hF hch hadm).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
      exact mul_le_of_le_one_left hN.le hΞ
    · exact slow_Y M hF hD hC
    · change ∫⁻ ω, ENNReal.ofReal (B.sqGrad (B.termM F (traj (Q ω) 0))) ∂P ≤ ENNReal.ofReal (E * B.ε ^ 2 * (B.r₀⁻¹) ^ 2 * (E * 𝒩))
      rw [M.level 0 ⟨by norm_num, hl⟩ (fun k => ENNReal.ofReal (B.sqGrad (B.termM F k))) hM2.ennreal_ofReal]
      exact (lintegral_mono fun k => ENNReal.ofReal_le_ofReal (hD.gradM F k)).trans (lintegral_ofReal_mul_le (by positivity) hC.weight)
    · exact slow_R M hF hD hC

end LowerStep

open LowerStep MovingWeights in
/-- **Proposition 20.4, the slow variation** (line 9307). -/
theorem lowerBlockStepSlow_of (h1 : Phi44Eps.LowerFluctuation.Stmt) (h2 : Phi44Eps.LowerResponse.Stmt) (_h3 : Phi44Eps.LowerGain.Stmt) (h4 : Phi44Eps.LowerDerivatives.partCubic.Stmt)
    (h5 : Phi44Eps.LowerDerivatives.partCoefficient.Stmt) (h6 : Phi44Eps.LowerTermNorms.Stmt) : Phi44Eps.LowerBlockStep.partSlow.Stmt := by
  filter_upwards [eventually_data h1 h2 h4 h5 h6] with Cw h G
  refine (h G).mono fun S _ h => ?_
  obtain ⟨c, C, hc0, -, h⟩ := h
  intro C₁
  obtain ⟨A, hA, h⟩ := h C₁
  refine ⟨84 + 3 * A, by positivity, fun cΞ hc => ?_⟩
  obtain ⟨e, he, h⟩ := h cΞ hc
  refine ⟨e, he, fun ε g R => ?_⟩
  obtain ⟨n₀, h⟩ := h ε g R
  refine ⟨n₀, fun B hBε hBg hBc hBn hB F 𝒩 hin => ?_⟩
  obtain ⟨hF, hD, hC⟩ := h B hBε hBg hBc hBn hB
  replace hC := hC F 𝒩 hin
  obtain ⟨C₂, h7, hadm⟩ := hin
  have hN := hC.pos
  refine (slow_le hc0 hF hD hC h7 hadm).trans ?_
  have h8 : 84 * (B.Ξ ^ A) ^ 6 ≤ B.Ξ ^ (2 * (84 + 3 * A)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (two_pos.trans_le hD.two_le).le]
    exact absorb hD.two_le (by norm_num) (by push_cast; linarith)
  gcongr

end Phi44Eps.Proofs
