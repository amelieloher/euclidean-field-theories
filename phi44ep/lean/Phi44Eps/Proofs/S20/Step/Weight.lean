module

public import Phi44Eps.Statements.S20.BlockStatement
public import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Step.Input
import Phi44Eps.Proofs.S20.Step.Split
import Phi44Eps.Proofs.S20.Step.Terms
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# Proposition 20.4, the weighted energy

Paper `paper/phi44eps.tex`, Step 3 of the proof (lines 9295–9305): `‖𝒲‖_*² ≤ C 𝒩` with `‖v‖_*² = E[∑_y ρ_{K-1}(y) v(y)²]` and a constant `C` that does not depend on `C₁`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LowerStep

open LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E 𝒩 : ℝ} {F : B.Fld → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} {Q : Ω → Pth B}

/-- `(∑ₓ a(x) ∂_yψ(x))²` as an integral over `t`. -/
theorem sum_gradPsi_sq (hF : Facts S G c C B R) (q : Pth B) (a : B.Fld) (y : TorusSite B.N) :
    (∑ x, a x * B.gradPsi (traj q) x y) ^ 2 = (∫ t in (0 : ℝ)..B.last, ∑ x, a x * (B.σ t * B.u t (traj q t) x ^ 2) * B.kKer t (x - y)) ^ 2 := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  rw [intervalIntegral.integral_finsetSum fun x _ => ?_]
  · rw [← neg_sq, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [LowerBlock.gradPsi, mul_neg, neg_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.mul ((continuous_sigma hε hr).mul (((continuous_u hε hF.ε_le hr x).comp (continuous_id.prodMk (continuous_traj_time q))).pow 2))).mul (CoarseDeriv.continuous_kKer hε hF.ε_le hr _)

theorem sq_const_integral_le (hF : Facts S G c C B R) {A D X : ℝ} (hD : 0 ≤ D) (hX : A ^ 2 * D ≤ X) :
    (∫ _t in (0 : ℝ)..B.last, A * B.ε * √D * 1) ^ 2 ≤ X * (B.ε ^ 2 * (B.K : ℝ) ^ 2) := by
  have hl := last_nonneg (B := B) hF.ε_pos
  have hK : B.last ≤ B.K := by rw [LowerBlock.last]; linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  calc _ = B.last ^ 2 * (A ^ 2 * √D ^ 2) * B.ε ^ 2 := by ring
    _ = B.last ^ 2 * (A ^ 2 * D) * B.ε ^ 2 := by rw [Real.sq_sqrt hD]
    _ ≤ (B.K : ℝ) ^ 2 * X * B.ε ^ 2 := by
        have := pow_le_pow_left₀ hl hK 2
        have : 0 ≤ A ^ 2 * D := by positivity
        gcongr
    _ = _ := by ring

private theorem weight_Y (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.termY F (traj (Q ω)) y ^ 2) ∂P ≤ ENNReal.ofReal (E ^ 6 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2)) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hw (x : TorusSite B.N) : Measurable fun k => B.wbar F k x := measurable_wbar hC.trial x
  have key := time_conv M hF hD (ι := Unit) (a := fun _ k => B.wbar F k) (fun _ x => (hC.smooth x).continuous) (W := fun _ q => B.ρ B.last (traj q B.last))
    (fun _ x => (measurable_rho B B.last x).comp (continuous_traj_at _).measurable) (fun _ q x => rho_nonneg hr _ _ _) (q := fun _ t => B.kKer t) (fun _ z => CoarseDeriv.continuous_kKer hε hF.ε_le hr z)
    (v := fun t => wt (B.len t)) (fun t z => (wt_pos (B.len_pos hr t) z).le) (g := fun _ => 1) continuous_const (fun _ => one_pos)
    (fun _ t ht => ?_) (fun _ t ht => (hD.kernel t ht).1.trans_eq (mul_one E).symm) (D := E ^ 2 * 𝒩) (by positivity)
    (m := fun _ x => ∫⁻ k, ENNReal.ofReal (E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) ∂B.obsLaw 0) ?_ fun t ht _ x x' => ?_
  · simp only [Finset.univ_unique, Finset.sum_singleton] at key
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (sum_le_sum fun y _ => ?_)) (key.trans (ENNReal.ofReal_le_ofReal (sq_const_integral_le hF (by positivity) (le_of_eq ?_))))
    · rw [LowerBlock.termY, sum_gradPsi_sq hF]
    · ring
  · refine le_trans (sum_le_sum fun z _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt (B.len_pos hr t) z)) ((hD.kernel t ht).1.trans_eq (mul_one E).symm)
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [← lintegral_ofReal_sum _ (f := fun x k => E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) (fun x => (((hw x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)).const_mul E)
      fun x k => mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr 0 k x) _))]
    simp only [← mul_sum]
    exact (lintegral_ofReal_mul_le (by linarith) hC.weight).trans_eq (congrArg _ (by ring))
  · refine (three_le M hD hr ht ((hw x).pow_const 2) (fun k => sq_nonneg _) x x').trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun k => ?_
    have hv := (wt_pos (B.len_pos hr t) (x - x')).le
    rw [← ENNReal.ofReal_mul hv]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp := rho_nonneg hr 0 k x
    calc _ ≤ E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 4 * (B.ρ 0 k x * wt (B.len t) (x - x'))) := by
          have := rho_move hr ht.1 k x x'
          gcongr
      _ = wt (B.len t) (x - x') * (E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 5)) := by ring
      _ ≤ _ := by
          have := rho_pow_mono hr k x (show 5 ≤ 20 by norm_num)
          gcongr

private theorem weight_M (M : Model B P Q) (hF : Facts S G c C B R) (hr1 : 1 ≤ B.r₀) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.termM F (traj (Q ω) 0) y ^ 2) ∂P ≤ ENNReal.ofReal (2744 ^ 2 * E ^ 4 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2)) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hl := last_nonneg (B := B) hε
  have hm (y : TorusSite B.N) := measurable_termM hε hF.ε_le hr hF.param hC.trial y
  have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
  rw [lintegral_ofReal_sum _ (f := fun y ω => B.ρ B.last (traj (Q ω) B.last) y * B.termM F (traj (Q ω) 0) y ^ 2) (fun y => ((measurable_rho B B.last y).comp (hmt _)).mul (((hm y).comp (hmt 0)).pow_const 2)) fun y ω => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _)]
  calc _ ≤ ∑ y, ∫⁻ k, ENNReal.ofReal (E * (B.termM F k y ^ 2 * B.ρ 0 k y ^ 1)) ∂B.obsLaw 0 := by
        refine sum_le_sum fun y _ => le_trans (le_of_eq ?_) (two_le M hD hr (m := 1) (by norm_num) le_rfl hl le_rfl ((hm y).pow_const 2) (fun k => sq_nonneg _) y)
        exact lintegral_congr fun ω => by rw [pow_one, mul_comm]
    _ = ∫⁻ k, ENNReal.ofReal (∑ y, E * (B.termM F k y ^ 2 * B.ρ 0 k y ^ 1)) ∂B.obsLaw 0 :=
        (lintegral_ofReal_sum _ (fun y => (((hm y).pow_const 2).mul ((measurable_rho B 0 y).pow_const 1)).const_mul E)
          fun y k => mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _))).symm
    _ ≤ ∫⁻ k, ENNReal.ofReal (E * (2744 ^ 2 * (E * B.ε * B.K) ^ 2) * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20) ∂B.obsLaw 0 := by
        refine lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_
        rw [← mul_sum, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h1 := dpsi_sum hF hD hr1 k (B.wbar F k) (W := B.ρ 0 k) (V := B.ρ 0 k) (fun x => rho_nonneg hr 0 k x) fun x x' => by
          have := rho_move hr le_rfl k x x'
          rwa [len_zero] at this
        refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)))
        · rw [pow_one, mul_comm, LowerBlock.termM]
        · rw [mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_left (rho_pow_mono hr k x (by norm_num)) (sq_nonneg _)
    _ ≤ _ := (lintegral_ofReal_mul_le (by positivity) hC.weight).trans_eq (congrArg _ (by ring))

/-- (e.lower.dw) and Lemma 20.13 with `a = ∂_y w̄`, summed over `y`. -/
private theorem weight_R (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.termR F (traj (Q ω)) y ^ 2) ∂P ≤ ENNReal.ofReal (E ^ 4 * 𝒩 * B.ε ^ 2) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hd := hF.d_pos 0
  have hra := Real.rpow_nonneg hr.le B.α
  have hm (y : TorusSite B.N) := measurable_termR hε hF.ε_le hr hF.param hC.trial (measurable_path M) y
  have hg (x y : TorusSite B.N) := measurable_grad_wbar hε hF.ε_le hr hC.trial x y
  have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
  rw [lintegral_ofReal_sum _ (f := fun y ω => B.ρ B.last (traj (Q ω) B.last) y * B.termR F (traj (Q ω)) y ^ 2) (fun y => ((measurable_rho B B.last y).comp (hmt _)).mul ((hm y).pow_const 2)) fun y ω => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _)]
  calc _ ≤ ∑ y, ∫⁻ k, ENNReal.ofReal (E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 20 * B.ρ 0 k y ^ 1) ∂B.obsLaw 0 := by
        refine sum_le_sum fun y _ => le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (fluct_le M hF hD (a := fun k x => B.grad 0 (fun k' => B.wbar F k' x) k y) (fun x => hg x y) le_rfl y)
        rw [pow_one, mul_comm, LowerBlock.termR]
        simp only [mul_comm]
    _ = ∫⁻ k, ENNReal.ofReal (∑ y, E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 20 * B.ρ 0 k y ^ 1) ∂B.obsLaw 0 := by
        refine (lintegral_ofReal_sum _ (fun y => (Finset.measurable_fun_sum _ fun x _ => ?_).const_mul _) fun y k => ?_).symm
        · exact (((hg x y).pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)).mul ((measurable_rho B 0 y).pow_const 1)
        · exact mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _)) (pow_nonneg (rho_nonneg hr _ _ _) _))
    _ ≤ ∫⁻ k, ENNReal.ofReal (E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, ∑ y, B.ρ 0 k x ^ 21 * wt B.r₀ (x - y) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2) ∂B.obsLaw 0 := by
        refine lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_
        rw [← mul_sum, sum_comm]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (by positivity)
        have h1 := rho_move hr le_rfl k x y
        rw [len_zero] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (B.grad 0 (fun k' => B.wbar F k' x) k y)) (pow_nonneg (rho_nonneg hr 0 k x) 20))
        rw [pow_one]
        exact h2.trans_eq (by ring)
    _ ≤ _ := by
        refine (lintegral_ofReal_mul_le (by positivity) hC.first).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := hD.mass 0
        rw [len_zero] at h1
        calc _ = E ^ 3 * B.ε ^ 2 * 𝒩 * (B.d 0 * B.r₀ ^ B.α) := by ring
          _ ≤ E ^ 3 * B.ε ^ 2 * 𝒩 * E := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring

/-- The mean of the weight given a finer observation. -/
private theorem lintegral_rho_le (hF : Facts S G c C B R) {Ca : ℝ} (hCa : ∀ t : ℝ, -1 ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
      ∀ s : ℝ, -1 ≤ s → s ≤ t → ∀ k : B.Fld, Integrable (fun k' => B.ρ t k' x ^ 1) (B.stepLaw s t k) ∧
        ∫ k', B.ρ t k' x ^ 1 ∂B.stepLaw s t k ≤ Ca * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x) ^ 1) {s t : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (k : B.Fld) (x : TorusSite B.N) :
    ∫⁻ k', ENNReal.ofReal (B.ρ t k' x) ∂B.stepLaw s t k ≤ ENNReal.ofReal (Ca * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x)) := by
  have h := hCa t (hs.trans hst) ht x s hs hst k
  simp only [pow_one] at h
  exact lintegral_le_of_integral (fun k' => rho_nonneg hF.r_pos _ _ _) h.1 h.2

private theorem weight_w (M : Model B P Q) (hc : 0 < c) (hF : Facts S G c C B R) (hch : B.IsChain φ H P) {Ca : ℝ} (hCa0 : 0 < Ca) (hCa : ∀ t : ℝ, -1 ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
      ∀ s : ℝ, -1 ≤ s → s ≤ t → ∀ k : B.Fld, Integrable (fun k' => B.ρ t k' x ^ 1) (B.stepLaw s t k) ∧
        ∫ k', B.ρ t k' x ^ 1 ∂B.stepLaw s t k ≤ Ca * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x) ^ 1) {C₁ C₂ : ℝ} (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.w F (traj (Q ω) 0) y ^ 2) ∂P ≤ ENNReal.ofReal (Ca * 𝒩 + Ca ^ 2 * (1 + |C₁|) * Real.exp (-(B.last / 2)) * 𝒩) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hN := hadm.pos
  have hl := last_nonneg (B := B) hε
  have hα := alpha_bounds hε hF.ε_le
  have hm (y : TorusSite B.N) : Measurable fun k => B.w F k y := (isTame_w hε hF.ε_le hr hadm.trial y).continuous.measurable
  have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
  have hmT (y : TorusSite B.N) := measurable_tilde hadm.trial (-1) y
  set ex := Real.exp (-(B.last / 2)) with hex
  have hex0 : 0 < ex := Real.exp_pos _
  -- the weight at the level `0`
  have a1 : ∫⁻ k, ENNReal.ofReal (∑ y, B.ρ 0 k y * B.w F k y ^ 2) ∂B.obsLaw 0 ≤ ENNReal.ofReal (Ca * ((1 + |C₁|) * 𝒩)) := by
    rw [lintegral_ofReal_sum _ (f := fun y k => B.ρ 0 k y * B.w F k y ^ 2) (fun y => (measurable_rho B 0 y).mul ((hm y).pow_const 2)) fun y k => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _)]
    calc _ ≤ ∑ y, ∫⁻ k, ENNReal.ofReal (Ca * (B.tilde (-1) F k y ^ 2 + B.ρ (-1) k y * B.tilde (-1) F k y ^ 2)) ∂B.obsLaw (-1) := by
          refine sum_le_sum fun y _ => ?_
          have h1 := lintegral_back_sq_le hF hch (s := -1) (t := 0) (by norm_num) (hmT y) (v := fun k => ENNReal.ofReal (B.ρ 0 k y)) (measurable_rho B 0 y).ennreal_ofReal
          rw [lintegral_obs hF hch 0 (u := fun k => ENNReal.ofReal (B.ρ 0 k y) * ENNReal.ofReal (B.back (-1) 0 (fun k' => B.tilde (-1) F k' y) k ^ 2))
            ((measurable_rho B 0 y).ennreal_ofReal.mul ((hm y).pow_const 2).ennreal_ofReal)] at h1
          simp only [← ENNReal.ofReal_mul (rho_nonneg hr _ _ _)] at h1
          refine h1.trans (lintegral_mono fun k => ?_)
          refine (mul_le_mul_right (lintegral_rho_le hF hCa le_rfl (by norm_num) hl k y) _).trans ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : Real.exp (-((3 - B.α) * (0 - -1) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hα.2])
          have h3 := mul_le_of_le_one_left (rho_nonneg hr (-1) k y) h2
          calc _ ≤ B.tilde (-1) F k y ^ 2 * (Ca * (1 + B.ρ (-1) k y)) := by gcongr
            _ = _ := by ring
      _ = ∫⁻ k, ENNReal.ofReal (Ca * (∑ y, B.tilde (-1) F k y ^ 2 + ∑ y, B.ρ (-1) k y * B.tilde (-1) F k y ^ 2)) ∂B.obsLaw (-1) := by
          rw [← lintegral_ofReal_sum _ (f := fun y k => Ca * (B.tilde (-1) F k y ^ 2 + B.ρ (-1) k y * B.tilde (-1) F k y ^ 2)) (fun y => (((hmT y).pow_const 2).add ((measurable_rho B (-1) y).mul ((hmT y).pow_const 2))).const_mul Ca)
            fun y k => mul_nonneg hCa0.le (add_nonneg (sq_nonneg _) (mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _)))]
          simp only [← mul_sum, sum_add_distrib]
      _ ≤ _ := by
          refine lintegral_ofReal_mul_le hCa0.le ?_
          have h0 (k : B.Fld) : 0 ≤ ∑ y, B.tilde (-1) F k y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
          have h0' (k : B.Fld) : 0 ≤ ∑ y, B.ρ (-1) k y * B.tilde (-1) F k y ^ 2 := sum_nonneg fun _ _ => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _)
          simp only [ENNReal.ofReal_add (h0 _) (h0' _)]
          rw [lintegral_add_left (Finset.measurable_fun_sum _ fun y _ => (hmT y).pow_const 2).ennreal_ofReal, one_add_mul, ENNReal.ofReal_add hN.le (by positivity)]
          exact add_le_add (input_energy hc hF hadm) ((input_weighted hc hF hadm).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hN.le)))
  rw [lintegral_ofReal_sum _ (f := fun y ω => B.ρ B.last (traj (Q ω) B.last) y * B.w F (traj (Q ω) 0) y ^ 2) (fun y => ((measurable_rho B B.last y).comp (hmt _)).mul (((hm y).comp (hmt 0)).pow_const 2)) fun y ω => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _)]
  calc _ ≤ ∑ y, ∫⁻ k, ENNReal.ofReal (Ca * (B.w F k y ^ 2 + ex * (B.ρ 0 k y * B.w F k y ^ 2))) ∂B.obsLaw 0 := by
        refine sum_le_sum fun y _ => ?_
        have h1 := M.two 0 B.last (by norm_num) hl le_rfl (fun k => ENNReal.ofReal (B.w F k y ^ 2)) (fun k => ENNReal.ofReal (B.ρ B.last k y)) ((hm y).pow_const 2).ennreal_ofReal
          (measurable_rho B B.last y).ennreal_ofReal
        simp only [← ENNReal.ofReal_mul (sq_nonneg _)] at h1
        simp only [mul_comm (B.ρ B.last _ _)]
        rw [h1]
        refine lintegral_mono fun k => ?_
        refine (mul_le_mul_right (lintegral_rho_le hF hCa (by norm_num) hl le_rfl k y) _).trans ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : Real.exp (-((3 - B.α) * (B.last - 0) / 2)) ≤ ex := Real.exp_le_exp.2 (by nlinarith [hα.2])
        have h3 := rho_nonneg hr 0 k y
        calc _ ≤ B.w F k y ^ 2 * (Ca * (1 + ex * B.ρ 0 k y)) := by gcongr
          _ = _ := by ring
    _ = ∫⁻ k, ENNReal.ofReal (Ca * (∑ y, B.w F k y ^ 2 + ex * ∑ y, B.ρ 0 k y * B.w F k y ^ 2)) ∂B.obsLaw 0 := by
        rw [← lintegral_ofReal_sum _ (f := fun y k => Ca * (B.w F k y ^ 2 + ex * (B.ρ 0 k y * B.w F k y ^ 2))) (fun y => (((hm y).pow_const 2).add (((measurable_rho B 0 y).mul ((hm y).pow_const 2)).const_mul ex)).const_mul Ca)
          fun y k => mul_nonneg hCa0.le (add_nonneg (sq_nonneg _) (mul_nonneg hex0.le (mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _))))]
        simp only [← mul_sum, sum_add_distrib]
    _ ≤ ENNReal.ofReal (Ca * (𝒩 + ex * (Ca * ((1 + |C₁|) * 𝒩)))) := by
        refine lintegral_ofReal_mul_le hCa0.le ?_
        have h0 (k : B.Fld) : 0 ≤ ∑ y, B.w F k y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have h0' (k : B.Fld) : 0 ≤ ex * ∑ y, B.ρ 0 k y * B.w F k y ^ 2 := mul_nonneg hex0.le (sum_nonneg fun _ _ => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _))
        simp only [ENNReal.ofReal_add (h0 _) (h0' _)]
        rw [lintegral_add_left (Finset.measurable_fun_sum _ fun y _ => (hm y).pow_const 2).ennreal_ofReal, ENNReal.ofReal_add hN.le (by positivity)]
        exact add_le_add (input_w hc hF hch hadm) (lintegral_ofReal_mul_le hex0.le a1)
    _ = _ := congrArg _ (by ring)

private theorem weight_le (hc : 0 < c) (hF : Facts S G c C B R) (hr1 : 1 ≤ B.r₀) (hD : Data B E) (hC : Coeff B E F 𝒩) {Ca : ℝ} (hCa0 : 0 < Ca) (hCa : ∀ t : ℝ, -1 ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
      ∀ s : ℝ, -1 ≤ s → s ≤ t → ∀ k : B.Fld, Integrable (fun k' => B.ρ t k' x ^ 1) (B.stepLaw s t k) ∧
        ∫ k', B.ρ t k' x ^ 1 ∂B.stepLaw s t k ≤ Ca * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x) ^ 1) {C₁ C₂ : ℝ} (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩)
    (s1 : E ^ 6 * B.ε ≤ (4 * (2744 ^ 2 + 2))⁻¹) (s2 : Ca ^ 2 * (1 + |C₁|) * (2 * B.ε ^ (1 / 2 : ℝ)) ≤ 1) :
    ∫ k, ∑ x, B.ρ B.last k x * B.tilde B.last (B.next F) k x ^ 2 ∂B.obsLaw B.last ≤ (4 * Ca + 8) * 𝒩 := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hF.param (isChainBase_top B.N)
  replace hch : B.IsChain φ H P := hch
  obtain ⟨L, V, hd, M⟩ := exists_model hF hch
  have hNt : IsTrialFunction (B.next F) := (blockIdentity B hε hε1 hF.param hr F hC.trial Ω P φ H hch).2.2.2.2.1
  set Q : Ω → Pth B := fun ω => L (H (B.len B.last) ω) + V ω
  have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
  have hmρ (y : TorusSite B.N) := (measurable_rho B B.last y).comp (hmt B.last)
  have e1 (v : B.Fld) (x : TorusSite B.N) : ∑ y, (Pi.single x (1 : ℝ) : B.Fld) y * v y = v x := by simp [Pi.single_apply]
  have h1 := mean_sum M hε hε1 hr hF.param hC.trial (ι := TorusSite B.N) (fun x => Pi.single x 1) (v := fun x k => B.ρ B.last k x) (fun x => measurable_rho B _ x) (fun x k => rho_nonneg hr _ _ _) hNt
  simp only [e1] at h1
  have h2 := split_le (P := P) (ι := Fin 4) (n := 4) (by norm_num) (f := fun ω => ∑ x, B.ρ B.last (traj (Q ω) B.last) x * B.termW F (traj (Q ω)) x ^ 2)
    (a := ![fun ω => ∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.w F (traj (Q ω) 0) y ^ 2, fun ω => ∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.termY F (traj (Q ω)) y ^ 2,
      fun ω => ∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.termM F (traj (Q ω) 0) y ^ 2, fun ω => ∑ y, B.ρ B.last (traj (Q ω) B.last) y * B.termR F (traj (Q ω)) y ^ 2])
    (A := ![Ca * 𝒩 + Ca ^ 2 * (1 + |C₁|) * Real.exp (-(B.last / 2)) * 𝒩, E ^ 6 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2), 2744 ^ 2 * E ^ 4 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2), E ^ 4 * 𝒩 * B.ε ^ 2])
    ?_ ?_ ?_ ?_ ?_
  · have hK := sq_K_le hε hε1
    have hx := exp_last_le (B := B) hε
    have h0 : 0 ≤ (4 * Ca + 8) * 𝒩 := by positivity
    refine (integral_le_of_lintegral (fun k => sum_nonneg fun x _ => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _))
      (Finset.measurable_fun_sum _ fun x _ => (measurable_rho B _ x).mul ((measurable_tilde hNt _ x).pow_const 2)).aestronglyMeasurable h0 (h1.trans (h2.trans (ENNReal.ofReal_le_ofReal ?_)))).2
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have q1 : Ca ^ 2 * (1 + |C₁|) * Real.exp (-(B.last / 2)) * 𝒩 ≤ 1 * 𝒩 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx (by positivity)).trans s2) hN.le
    have hE46 : E ^ 4 ≤ E ^ 6 := pow_le_pow_right₀ hE (by norm_num)
    have q2 : E ^ 6 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2) ≤ 4 * (E ^ 6 * B.ε) * 𝒩 := (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq (by ring)
    have q3 : 2744 ^ 2 * E ^ 4 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2) ≤ 2744 ^ 2 * (E ^ 6 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2)) := by
      have h3 := mul_le_mul_of_nonneg_right hE46 (show 0 ≤ 2744 ^ 2 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2) by positivity)
      linarith
    have q4 : E ^ 4 * 𝒩 * B.ε ^ 2 ≤ 4 * (E ^ 6 * B.ε) * 𝒩 := by
      have h3 : B.ε ^ 2 ≤ B.ε := by nlinarith
      calc _ ≤ E ^ 6 * 𝒩 * B.ε := by gcongr
        _ ≤ _ := by have : 0 ≤ E ^ 6 * B.ε * 𝒩 := by positivity
                    linarith
    have q5 := mul_le_mul_of_nonneg_right s1 hN.le
    have q6 : (4 * (2744 ^ 2 + 2) : ℝ)⁻¹ * 𝒩 * (4 * (2744 ^ 2 + 2)) = 𝒩 := by field_simp
    linarith
  · intro i
    fin_cases i
    · exact Finset.measurable_fun_sum _ fun y _ => (hmρ y).mul (((isTame_w hε hε1 hr hC.trial y).continuous.measurable.comp (hmt 0)).pow_const 2)
    · exact Finset.measurable_fun_sum _ fun y _ => (hmρ y).mul ((measurable_termY hε hε1 hr hC.trial (measurable_path M) y).pow_const 2)
    · exact Finset.measurable_fun_sum _ fun y _ => (hmρ y).mul (((measurable_termM hε hε1 hr hF.param hC.trial y).comp (hmt 0)).pow_const 2)
    · exact Finset.measurable_fun_sum _ fun y _ => (hmρ y).mul ((measurable_termR hε hε1 hr hF.param hC.trial (measurable_path M) y).pow_const 2)
  · intro i ω
    fin_cases i <;> exact sum_nonneg fun y _ => mul_nonneg (rho_nonneg hr _ _ _) (sq_nonneg _)
  · intro i
    fin_cases i
    · change 0 ≤ Ca * 𝒩 + Ca ^ 2 * (1 + |C₁|) * Real.exp (-(B.last / 2)) * 𝒩
      positivity
    · change 0 ≤ E ^ 6 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2)
      positivity
    · change 0 ≤ 2744 ^ 2 * E ^ 4 * 𝒩 * (B.ε ^ 2 * (B.K : ℝ) ^ 2)
      positivity
    · change 0 ≤ E ^ 4 * 𝒩 * B.ε ^ 2
      positivity
  · intro ω
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h3 := rho_nonneg hr B.last (traj (Q ω) B.last) y
    rw [← mul_add, ← mul_add, ← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ h3
    simp only [LowerBlock.termW, Pi.add_apply, Pi.sub_apply]
    set a := B.w F (traj (Q ω) 0) y
    set b := B.termY F (traj (Q ω)) y
    set c := B.termM F (traj (Q ω) 0) y
    set d := B.termR F (traj (Q ω)) y
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a - d), sq_nonneg (b + c), sq_nonneg (b - d), sq_nonneg (c + d)]
  · intro i
    fin_cases i
    · exact weight_w M hc hF hch hCa0 hCa hadm
    · exact weight_Y M hF hD hC
    · exact weight_M M hF hr1 hD hC
    · exact weight_R M hF hD hC

end LowerStep

open LowerStep MovingWeights in
/-- **Proposition 20.4, the weighted energy** (line 9295). -/
theorem lowerBlockStepWeight_of (h1 : Phi44Eps.LowerFluctuation.Stmt) (h2 : Phi44Eps.LowerResponse.Stmt) (_h3 : Phi44Eps.LowerGain.Stmt) (h4 : Phi44Eps.LowerDerivatives.partCubic.Stmt)
    (h5 : Phi44Eps.LowerDerivatives.partCoefficient.Stmt) (h6 : Phi44Eps.LowerTermNorms.Stmt) : Phi44Eps.LowerBlockStep.partWeight.Stmt := by
  filter_upwards [eventually_data h1 h2 h4 h5 h6] with Cw h G
  refine (h G).mono fun S _ h => ?_
  obtain ⟨c, C, hc0, -, h⟩ := h
  obtain ⟨Ca, hCa0, hCa⟩ := exists_size G (C := C) hc0 1
  refine ⟨4 * Ca + 8, by positivity, fun C₁ C₂ => ?_⟩
  obtain ⟨A, hA, h⟩ := h C₁
  have hX : 0 < Ca ^ 2 * (1 + |C₁|) * 2 := by positivity
  filter_upwards [Ioo_mem_nhdsGT one_pos, eventually_small hA 6 one_pos (show (0 : ℝ) < (4 * (2744 ^ 2 + 2))⁻¹ by positivity), eventually_input C₂,
    eventually_small one_pos 0 (show (0 : ℝ) < 1 / 2 by norm_num) (inv_pos.2 hX)] with cΞ hc ⟨e₁, he₁, s₁⟩ ⟨e₂, he₂, s₂⟩ ⟨e₃, he₃, s₃⟩
  obtain ⟨e, he, h⟩ := h cΞ hc
  refine ⟨min (min e e₃) (min e₁ e₂), by positivity, fun ε g R => ?_⟩
  obtain ⟨n₀, h⟩ := h ε g R
  refine ⟨n₀, fun B hBε hBg hBc hBn hB F 𝒩 hadm => ?_⟩
  obtain ⟨hF, hD, hC⟩ := h B hBε hBg hBc hBn (hB.mono ((min_le_left _ _).trans (min_le_left _ _)))
  have hlt := hB.ε_lt
  have p1 := s₁ B hBc hF.ε_pos (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have p2 := s₂ B hBc hF.ε_pos (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have p3 := s₃ B hBc hF.ε_pos (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [Real.rpow_one] at p1
  rw [pow_zero, one_mul] at p3
  have hr1 : 1 ≤ B.r₀ := by
    have := hF.one_le 0 ⟨by norm_num, LowerIdentity.last_nonneg hF.ε_pos⟩
    rwa [len_zero] at this
  refine weight_le hc0 hF hr1 hD (hC F 𝒩 ⟨C₂, p2, hadm⟩) hCa0 (fun t h0 h1 x => (hCa S B R hF t h0 h1 x).1) hadm p1 ?_
  calc _ = Ca ^ 2 * (1 + |C₁|) * 2 * B.ε ^ (1 / 2 : ℝ) := by ring
    _ ≤ Ca ^ 2 * (1 + |C₁|) * 2 * (Ca ^ 2 * (1 + |C₁|) * 2)⁻¹ := mul_le_mul_of_nonneg_left p3 hX.le
    _ = 1 := mul_inv_cancel₀ hX.ne'

end Phi44Eps.Proofs
