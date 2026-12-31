module

public import Phi44Eps.Statements.S20.BlockStatement
public import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Derivatives.Cut
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Step.Input
import Phi44Eps.Proofs.S20.Step.Regular
import Phi44Eps.Proofs.S20.Step.Split
import Phi44Eps.Proofs.S20.Step.SpreadTerms
import Phi44Eps.Proofs.S20.Step.Terms
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# Proposition 20.4, the dependence on the field

Paper `paper/phi44eps.tex`, Step 5 of the proof (lines 9313–9335): `[∂𝒲]_{K-1}² ≤ ½ d_{K-1} 𝒩`. The matrix `∂𝒲` is the sum of eight parts (`slopeW`), whose norms are bounded in `SpreadTerms`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LowerStep

open LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E 𝒩 : ℝ} {F : B.Fld → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → Pth B}

/-- `∑_{x',y} (1 + |x'-y|/r_{K-1}) T(x',y)²`. -/
private noncomputable def quad (B : LowerBlock) (T : TorusSite B.N → TorusSite B.N → ℝ) : ℝ := ∑ x', ∑ y, wt (B.len B.last) (x' - y) * T x' y ^ 2

private theorem quad_nonneg (hr : 0 < B.r₀) (T : TorusSite B.N → TorusSite B.N → ℝ) : 0 ≤ quad B T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (wt_pos (B.len_pos hr _) _).le (sq_nonneg _)

private theorem measurable_quad {T : Ω → TorusSite B.N → TorusSite B.N → ℝ} (h : ∀ x y, Measurable fun ω => T ω x y) : Measurable fun ω => quad B (T ω) :=
  Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => ((h x y).pow_const 2).const_mul _

private theorem sq_eight (a b c d e f g h : ℝ) : (a + b + c - d - e + f - g + h) ^ 2 ≤ 8 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) := by
  have key (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h1 := key (a + b + (c - d)) (f - e + (h - g))
  have h2 := key (a + b) (c - d)
  have h3 := key (f - e) (h - g)
  have h4 := key a b
  have h5 := key c (-d)
  have h6 := key f (-e)
  have h7 := key h (-g)
  calc _ = (a + b + (c - d) + (f - e + (h - g))) ^ 2 := by ring
    _ ≤ _ := by linarith

private theorem quad_eight (hr : 0 < B.r₀) (a b c d e f g h : TorusSite B.N → TorusSite B.N → ℝ) :
    quad B (fun x y => a x y + b x y + c x y - d x y - e x y + f x y - g x y + h x y) ≤ 8 * (quad B a + quad B b + quad B c + quad B d + quad B e + quad B f + quad B g + quad B h) := by
  simp only [quad, ← sum_add_distrib]
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine (mul_le_mul_of_nonneg_left (sq_eight (a x y) (b x y) (c x y) (d x y) (e x y) (f x y) (g x y) (h x y)) (wt_pos (B.len_pos hr _) _).le).trans_eq ?_
  ring

private theorem measurable_gradGradPsi (hF : Facts S G c C B R) {p : ℝ → Ω → B.Fld} (hp : Measurable (Function.uncurry p)) (x y y' : TorusSite B.N) : Measurable fun ω => gradGradPsi (fun s => p s ω) x y y' := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hck (z : TorusSite B.N) : Measurable fun a : Ω × ℝ => B.kKer a.2 z := (CoarseDeriv.continuous_kKer hε hε1 hr z).measurable.comp measurable_snd
  have h1 : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => B.σ t * B.u t (p t ω) x * B.kKer t (x - y) * B.kKer t (x - y')) :=
    ((((continuous_sigma hε hr).measurable.comp measurable_snd).mul ((continuous_u hε hε1 hr x).measurable.comp (measurable_snd.prodMk (hp.comp measurable_swap)))).mul (hck _)).mul (hck _)
  simp only [gradGradPsi, intervalIntegral.integral_of_le (last_nonneg (B := B) hε)]
  exact ((h1.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc 0 B.last))).measurable.const_mul 2).neg

/-- The bound for `∂𝒲`. -/
private theorem slope_le (M : Model B P Q) (hF : Facts S G c C B R) (hr1 : 1 ≤ B.r₀) (hD : Data B E) (hC : Coeff B E F 𝒩) {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) {C₁ C₂ : ℝ}
    (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal (quad B fun x' y => slopeW F (traj (Q ω)) x' y) ∂P ≤
      ENNReal.ofReal (8 * ((Real.exp (-(B.last / 2)) + (2 * 2744 ^ 2 + 2744 ^ 3 + 7) * E ^ 8 * (B.ε ^ 2 * (B.K : ℝ) ^ 2)) * 𝒩 * B.d B.last)) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hT := hC.trial
  have hd := hF.d_pos B.last
  have hK := one_le_K (B := B) hε
  have hp := measurable_path M
  have hm0 : Measurable fun ω => traj (Q ω) 0 := (continuous_traj_at 0).measurable.comp M.meas
  have b1 (x y : TorusSite B.N) : Measurable fun ω => B.grad 0 (fun k => B.wbar F k x) (traj (Q ω) 0) y := (measurable_grad_wbar hε hε1 hr hT x y).comp hm0
  have b2 (x y : TorusSite B.N) : Measurable fun ω => B.gradPsi (traj (Q ω)) x y := measurable_gradPsi hε hε1 hr hp x y
  have b3 (x : TorusSite B.N) : Measurable fun ω => B.wbar F (traj (Q ω) 0) x := (measurable_wbar hT x).comp hm0
  have b4 (x y : TorusSite B.N) : Measurable fun ω => B.grad 0 (fun k => B.psiBar k x) (traj (Q ω) 0) y := (measurable_grad_psiBar hε hε1 hr hF.param x y).comp hm0
  have b5 (x y x' : TorusSite B.N) : Measurable fun ω => B.gradTwo (fun k => B.psiBar k x) (traj (Q ω) 0) y x' := by
    obtain ⟨-, C', m, -, h⟩ := reg_gradPsiBar hF hD x x'
    exact Measurable.comp (g := fun k => B.gradTwo (fun k => B.psiBar k x) k y x') (CoarseDeriv.measurable_grad ⟨C', m, h⟩ 0 y) hm0
  have b6 (x y x' : TorusSite B.N) : Measurable fun ω => B.gradTwo (fun k => B.wbar F k x) (traj (Q ω) 0) y x' := (measurable_gradTwo_wbar hF hC x y x').comp hm0
  have b7 (x : TorusSite B.N) : Measurable fun ω => B.psi (traj (Q ω)) x - B.psiBar (traj (Q ω) 0) x := (measurable_psi hε hε1 hr hp x).sub ((measurable_psiBar hε hε1 hr hF.param x).comp hm0)
  let T1 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => B.grad 0 (fun k => B.w F k x') (traj (Q ω) 0) y
  let T2 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => ∑ x, B.grad 0 (fun k => B.wbar F k x) (traj (Q ω) 0) y * B.gradPsi (traj (Q ω)) x x'
  let T3 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => ∑ x, B.wbar F (traj (Q ω) 0) x * gradGradPsi (traj (Q ω)) x y x'
  let T4 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => ∑ x, B.grad 0 (fun k => B.wbar F k x) (traj (Q ω) 0) y * B.grad 0 (fun k => B.psiBar k x) (traj (Q ω) 0) x'
  let T5 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => ∑ x, B.wbar F (traj (Q ω) 0) x * B.gradTwo (fun k => B.psiBar k x) (traj (Q ω) 0) y x'
  let T6 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => ∑ x, B.grad 0 (fun k => B.wbar F k x) (traj (Q ω) 0) x' * B.gradPsi (traj (Q ω)) x y
  let T7 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => ∑ x, B.grad 0 (fun k => B.wbar F k x) (traj (Q ω) 0) x' * B.grad 0 (fun k => B.psiBar k x) (traj (Q ω) 0) y
  let T8 : Ω → TorusSite B.N → TorusSite B.N → ℝ := fun ω x' y => ∑ x, B.gradTwo (fun k => B.wbar F k x) (traj (Q ω) 0) y x' * (B.psi (traj (Q ω)) x - B.psiBar (traj (Q ω) 0) x)
  set κ := B.ε ^ 2 * (B.K : ℝ) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : B.ε ^ 2 ≤ κ := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hK)
  have q1 : ∫⁻ ω, ENNReal.ofReal (quad B (T1 ω)) ∂P ≤ ENNReal.ofReal (Real.exp (-(B.last / 2)) * 𝒩 * B.d B.last) := spread_w hF hch M hadm
  have q2 : ∫⁻ ω, ENNReal.ofReal (quad B (T2 ω)) ∂P ≤ ENNReal.ofReal (E ^ 6 * κ * 𝒩 * B.d B.last) := by
    refine to_last hF (by positivity) (le_of_eq_of_le (lintegral_congr fun ω => congrArg _ ?_) (spread_psi M hF hD hC))
    exact sum_comm
  have q3 : ∫⁻ ω, ENNReal.ofReal (quad B (T3 ω)) ∂P ≤ ENNReal.ofReal (4 * E ^ 8 * κ * 𝒩 * B.d B.last) := spread_psiTwo M hF hD hC
  have q4 : ∫⁻ ω, ENNReal.ofReal (quad B (T4 ω)) ∂P ≤ ENNReal.ofReal (2744 ^ 2 * E ^ 3 * κ * 𝒩 * B.d B.last) := by
    refine to_last hF (by positivity) (le_of_eq_of_le (lintegral_congr fun ω => congrArg _ ?_) (spread_bar M hF hr1 hD hC))
    exact sum_comm
  have q5 : ∫⁻ ω, ENNReal.ofReal (quad B (T5 ω)) ∂P ≤ ENNReal.ofReal (2744 ^ 3 * E ^ 4 * κ * 𝒩 * B.d B.last) := to_last hF (by positivity) (spread_barTwo M hF hr1 hD hC)
  have q6 : ∫⁻ ω, ENNReal.ofReal (quad B (T6 ω)) ∂P ≤ ENNReal.ofReal (E ^ 6 * κ * 𝒩 * B.d B.last) := by
    refine to_last hF (by positivity) (le_of_eq_of_le (lintegral_congr fun ω => congrArg _ ?_) (spread_psi M hF hD hC))
    exact sum_congr rfl fun x' _ => sum_congr rfl fun y _ => by rw [wt_sub_comm]
  have q7 : ∫⁻ ω, ENNReal.ofReal (quad B (T7 ω)) ∂P ≤ ENNReal.ofReal (2744 ^ 2 * E ^ 3 * κ * 𝒩 * B.d B.last) := by
    refine to_last hF (by positivity) (le_of_eq_of_le (lintegral_congr fun ω => congrArg _ ?_) (spread_bar M hF hr1 hD hC))
    exact sum_congr rfl fun x' _ => sum_congr rfl fun y _ => by rw [wt_sub_comm]
  have q8 : ∫⁻ ω, ENNReal.ofReal (quad B (T8 ω)) ∂P ≤ ENNReal.ofReal (E ^ 4 * B.ε ^ 2 * 𝒩 * B.d B.last) := to_last hF (by positivity) (spread_fluct M hF hD hC)
  refine (split_le (P := P) (ι := Fin 8) (n := 8) (by norm_num) (a := ![fun ω => quad B (T1 ω), fun ω => quad B (T2 ω), fun ω => quad B (T3 ω), fun ω => quad B (T4 ω), fun ω => quad B (T5 ω),
    fun ω => quad B (T6 ω), fun ω => quad B (T7 ω), fun ω => quad B (T8 ω)])
    (A := ![Real.exp (-(B.last / 2)) * 𝒩 * B.d B.last, E ^ 6 * κ * 𝒩 * B.d B.last, 4 * E ^ 8 * κ * 𝒩 * B.d B.last, 2744 ^ 2 * E ^ 3 * κ * 𝒩 * B.d B.last, 2744 ^ 3 * E ^ 4 * κ * 𝒩 * B.d B.last,
      E ^ 6 * κ * 𝒩 * B.d B.last, 2744 ^ 2 * E ^ 3 * κ * 𝒩 * B.d B.last, E ^ 4 * B.ε ^ 2 * 𝒩 * B.d B.last]) ?_ ?_ ?_ (fun ω => ?_) ?_).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · intro i
    fin_cases i
    · exact measurable_quad fun x' y => (CoarseDeriv.measurable_grad (isTame_w hε hε1 hr hT x').isTrialFunction.polyLipschitz 0 y).comp hm0
    · exact measurable_quad fun x' y => Finset.measurable_fun_sum _ fun x _ => (b1 x y).mul (b2 x x')
    · exact measurable_quad fun x' y => Finset.measurable_fun_sum _ fun x _ => (b3 x).mul (measurable_gradGradPsi hF hp x y x')
    · exact measurable_quad fun x' y => Finset.measurable_fun_sum _ fun x _ => (b1 x y).mul (b4 x x')
    · exact measurable_quad fun x' y => Finset.measurable_fun_sum _ fun x _ => (b3 x).mul (b5 x y x')
    · exact measurable_quad fun x' y => Finset.measurable_fun_sum _ fun x _ => (b1 x x').mul (b2 x y)
    · exact measurable_quad fun x' y => Finset.measurable_fun_sum _ fun x _ => (b1 x x').mul (b4 x y)
    · exact measurable_quad fun x' y => Finset.measurable_fun_sum _ fun x _ => (b6 x y x').mul (b7 x)
  · intro i ω
    fin_cases i <;> exact quad_nonneg hr _
  · intro i
    fin_cases i <;> simp <;> positivity
  · refine (quad_eight hr (T1 ω) (T2 ω) (T3 ω) (T4 ω) (T5 ω) (T6 ω) (T7 ω) (T8 ω)).trans_eq ?_
    simp only [Fin.sum_univ_eight, Matrix.cons_val]
  · intro i
    fin_cases i
    exacts [q1, q2, q3, q4, q5, q6, q7, q8]
  · simp only [Fin.sum_univ_eight, Matrix.cons_val]
    have e3 : E ^ 3 ≤ E ^ 8 := pow_le_pow_right₀ hE (by norm_num)
    have e4 : E ^ 4 ≤ E ^ 8 := pow_le_pow_right₀ hE (by norm_num)
    have e6 : E ^ 6 ≤ E ^ 8 := pow_le_pow_right₀ hE (by norm_num)
    have hX : 0 ≤ κ * 𝒩 * B.d B.last := by positivity
    have u3 := mul_le_mul_of_nonneg_right e3 hX
    have u4 := mul_le_mul_of_nonneg_right e4 hX
    have u6 := mul_le_mul_of_nonneg_right e6 hX
    have u8 : E ^ 4 * B.ε ^ 2 * 𝒩 * B.d B.last ≤ E ^ 8 * (κ * 𝒩 * B.d B.last) := by
      calc _ ≤ E ^ 8 * κ * 𝒩 * B.d B.last := by gcongr
        _ = _ := by ring
    linarith

private theorem jensen_quad (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) (hNt : IsTrialFunction (B.next F)) {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P)
    {L : B.Fld →L[ℝ] Pth B} {V : Ω → Pth B} (hd' : PathData B P H L V) :
    ∫⁻ k, ENNReal.ofReal (∑ x, ∑ y, wt (B.len B.last) (x - y) * B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y ^ 2) ∂B.obsLaw B.last ≤
      ∫⁻ ω, ENNReal.ofReal (quad B fun x' y => slopeW F (traj (L (H (B.len B.last) ω) + V ω)) x' y) ∂P := by
  have hr := hF.r_pos
  have ms := mean_slope hF hD hC.trial hC.smooth hNt hch hd'
  have hW (z : TorusSite B.N) : 0 ≤ wt (B.len B.last) z := (wt_pos (B.len_pos hr _) z).le
  have hm (x y : TorusSite B.N) : Measurable fun k => B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y := CoarseDeriv.measurable_grad (CoarseDeriv.polyLipschitz_tilde hNt B.last x) B.last y
  have m1 (x y : TorusSite B.N) : Measurable fun k => wt (B.len B.last) (x - y) * B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y ^ 2 := ((hm x y).pow_const 2).const_mul _
  have m2 (x y : TorusSite B.N) : Measurable fun ω => wt (B.len B.last) (x - y) * slopeW F (traj (L (H (B.len B.last) ω) + V ω)) x y ^ 2 := ((ms x y).1.pow_const 2).const_mul _
  simp only [quad]
  rw [lintegral_ofReal_sum _ (fun x => Finset.measurable_fun_sum _ fun y _ => m1 x y) fun x k => sum_nonneg fun y _ => mul_nonneg (hW _) (sq_nonneg _),
    lintegral_ofReal_sum _ (fun x => Finset.measurable_fun_sum _ fun y _ => m2 x y) fun x k => sum_nonneg fun y _ => mul_nonneg (hW _) (sq_nonneg _)]
  refine sum_le_sum fun x _ => ?_
  rw [lintegral_ofReal_sum _ (m1 x) fun y k => mul_nonneg (hW _) (sq_nonneg _), lintegral_ofReal_sum _ (m2 x) fun y k => mul_nonneg (hW _) (sq_nonneg _)]
  refine sum_le_sum fun y _ => ?_
  simp only [ENNReal.ofReal_mul (hW _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (ms x y).2 _

private theorem spread_num {m X d : ℝ} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hN : 0 < 𝒩) (hd : 0 < d) (hm : 0 < m) (hX : 0 < X) (s1 : X * B.ε ≤ (128 * m)⁻¹) (s2 : B.ε ^ (1 / 2 : ℝ) ≤ 1 / 64) :
    8 * ((Real.exp (-(B.last / 2)) + m * X * (B.ε ^ 2 * (B.K : ℝ) ^ 2)) * 𝒩 * d) ≤ 1 / 2 * d * 𝒩 := by
  have h1 := exp_last_le (B := B) hε
  have h2 := sq_K_le hε hε1
  have h3 : m * X * (B.ε ^ 2 * (B.K : ℝ) ^ 2) ≤ 1 / 32 := by
    calc _ ≤ m * X * (4 * B.ε) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * m * (X * B.ε) := by ring
      _ ≤ 4 * m * (128 * m)⁻¹ := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = _ := by field_simp; norm_num
  have h4 : Real.exp (-(B.last / 2)) + m * X * (B.ε ^ 2 * (B.K : ℝ) ^ 2) ≤ 1 / 16 := by linarith
  calc _ ≤ 8 * (1 / 16 * 𝒩 * d) := by gcongr
    _ = _ := by ring

private theorem spread_le (hF : Facts S G c C B R) (hr1 : 1 ≤ B.r₀) (hD : Data B E) (hC : Coeff B E F 𝒩) {C₁ C₂ : ℝ} (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩)
    (s1 : E ^ 8 * B.ε ≤ (128 * (2 * 2744 ^ 2 + 2744 ^ 3 + 7))⁻¹) (s2 : B.ε ^ (1 / 2 : ℝ) ≤ 1 / 64) :
    ∫ k, ∑ x, ∑ y, (1 + torusNorm (x - y) / B.len B.last) * B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y ^ 2 ∂B.obsLaw B.last ≤ 1 / 2 * B.d B.last * 𝒩 := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hd := hF.d_pos B.last
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hF.param (isChainBase_top B.N)
  replace hch : B.IsChain φ H P := hch
  obtain ⟨L, V, hd', M⟩ := exists_model hF hch
  have hNt : IsTrialFunction (B.next F) := (blockIdentity B hε hε1 hF.param hr F hC.trial Ω P φ H hch).2.2.2.2.1
  have hW (z : TorusSite B.N) : 0 ≤ wt (B.len B.last) z := (wt_pos (B.len_pos hr _) z).le
  have j := jensen_quad hF hD hC hNt hch hd'
  have hm (x y : TorusSite B.N) : Measurable fun k => B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y := CoarseDeriv.measurable_grad (CoarseDeriv.polyLipschitz_tilde hNt B.last x) B.last y
  have m1 (x y : TorusSite B.N) : Measurable fun k => wt (B.len B.last) (x - y) * B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y ^ 2 := ((hm x y).pow_const 2).const_mul _
  refine (integral_le_of_lintegral (fun k => sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hW _) (sq_nonneg _))
    (Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => m1 x y).aestronglyMeasurable (by positivity)
    (j.trans ((slope_le M hF hr1 hD hC hch hadm).trans (ENNReal.ofReal_le_ofReal ?_)))).2
  exact spread_num hε hε1 hN hd (by positivity) (by positivity) s1 s2

end LowerStep

open LowerStep MovingWeights in
/-- **Proposition 20.4, the dependence on the field** (line 9313). -/
theorem lowerBlockStepSpread_of (h1 : Phi44Eps.LowerFluctuation.Stmt) (h2 : Phi44Eps.LowerResponse.Stmt) (_h3 : Phi44Eps.LowerGain.Stmt) (h4 : Phi44Eps.LowerDerivatives.partCubic.Stmt)
    (h5 : Phi44Eps.LowerDerivatives.partCoefficient.Stmt) (h6 : Phi44Eps.LowerTermNorms.Stmt) : Phi44Eps.LowerBlockStep.partSpread.Stmt := by
  filter_upwards [eventually_data h1 h2 h4 h5 h6] with Cw h G
  refine (h G).mono fun S _ h => ?_
  obtain ⟨c, C, -, -, h⟩ := h
  intro C₁ C₂
  obtain ⟨A, hA, h⟩ := h C₁
  filter_upwards [Ioo_mem_nhdsGT one_pos, eventually_small hA 8 one_pos (show (0 : ℝ) < (128 * (2 * 2744 ^ 2 + 2744 ^ 3 + 7))⁻¹ by positivity), eventually_input C₂,
    eventually_small one_pos 0 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 64 by norm_num)] with cΞ hc ⟨e₁, he₁, s₁⟩ ⟨e₂, he₂, s₂⟩ ⟨e₃, he₃, s₃⟩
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
  exact spread_le hF hr1 hD (hC F 𝒩 ⟨C₂, p2, hadm⟩) hadm p1 p3

end Phi44Eps.Proofs
