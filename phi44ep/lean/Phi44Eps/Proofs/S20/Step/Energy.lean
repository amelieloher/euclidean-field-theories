module

public import Phi44Eps.Statements.S20.BlockStatement
public import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Step.Input
import Phi44Eps.Proofs.S20.Step.Split
import Phi44Eps.Proofs.S20.Step.Terms
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proposition 20.4, the energy

Paper `paper/phi44eps.tex`, Step 2 of the proof (lines 9281–9294). `cross_le` is the bound `|E[⟨w,𝒴⟩]| ≤ Ξ^C ε² 𝒩`, which uses (e.lower.smooth) for `k_t w` and the slow variation of `w`. The products of `𝒴` with `ℳ` and `ℛ` are estimated with
the inequality `2ab ≤ λa² + λ⁻¹b²`, `λ = K^{-1/2}`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology Matrix

namespace Phi44Eps.Proofs

namespace LowerStep

open LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E 𝒩 : ℝ} {F : B.Fld → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} {Q : Ω → Pth B}

/-! ### The product of `w` and `𝒴` -/

/-- `∑ₓ w̄(x) σ_t u_t(x)² (k_t w)(x)`. -/
private noncomputable def slope (F : B.Fld → ℝ) (t : ℝ) (q : Pth B) : ℝ :=
  ∑ x, B.wbar F (traj q 0) x * (B.σ t * B.u t (traj q t) x ^ 2) * ∑ y, B.kKer t (x - y) * B.w F (traj q 0) y

private theorem continuous_slope (hF : Facts S G c C B R) (hT : IsTrialFunction F) : Continuous (Function.uncurry (slope F)) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have h0 : Continuous fun p : ℝ × Pth B => traj p.2 0 := (continuous_traj_at 0).comp continuous_snd
  have h1 : Continuous fun p : ℝ × Pth B => (p.1, traj p.2 p.1) := continuous_fst.prodMk continuous_traj
  refine continuous_finsetSum _ fun x _ => ((((isTame_wbar hε hε1 hr hT x).continuous.comp h0).mul
    (((continuous_sigma hε hr).comp continuous_fst).mul (((continuous_u hε hε1 hr x).comp h1).pow 2))).mul (continuous_finsetSum _ fun y _ => ?_))
  exact ((CoarseDeriv.continuous_kKer hε hε1 hr _).comp continuous_fst).mul ((isTame_w hε hε1 hr hT y).continuous.comp h0)

private theorem integral_double {ι : Type*} [Fintype ι] {a : ι → ι → ℝ} {f : ι → ι → ℝ → ℝ} (hf : ∀ x y, Continuous (f x y)) (l : ℝ) :
    ∫ t in (0 : ℝ)..l, ∑ x, ∑ y, a x y * f x y t = ∑ x, ∑ y, a x y * ∫ t in (0 : ℝ)..l, f x y t := by
  have h1 (x y : ι) : Continuous fun t => a x y * f x y t := continuous_const.mul (hf x y)
  rw [intervalIntegral.integral_finsetSum fun x _ => (continuous_finsetSum _ fun y _ => h1 x y).intervalIntegrable _ _]
  refine sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_finsetSum fun y _ => (h1 x y).intervalIntegrable _ _]
  exact sum_congr rfl fun y _ => intervalIntegral.integral_const_mul _ _

private theorem continuous_slope_time (hF : Facts S G c C B R) (hT : IsTrialFunction F) (q : Pth B) : Continuous fun t => |slope F t q| := by
  have h : Continuous fun t : ℝ => (t, q) := by fun_prop
  exact continuous_abs.comp (Continuous.comp (g := Function.uncurry (slope F)) (f := fun t : ℝ => (t, q)) (continuous_slope hF hT) h)

private theorem dot_termY (hF : Facts S G c C B R) (q : Pth B) : B.w F (traj q 0) ⬝ᵥ B.termY F (traj q) = -∫ t in (0 : ℝ)..B.last, slope F t q := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hc (x y : TorusSite B.N) : Continuous fun t => B.σ t * B.u t (traj q t) x ^ 2 * B.kKer t (x - y) :=
    ((continuous_sigma hε hr).mul (((continuous_u hε hε1 hr x).comp (continuous_id.prodMk (continuous_traj_time q))).pow 2)).mul (CoarseDeriv.continuous_kKer hε hε1 hr _)
  have e1 (t : ℝ) : slope F t q = ∑ x, ∑ y, B.wbar F (traj q 0) x * B.w F (traj q 0) y * (B.σ t * B.u t (traj q t) x ^ 2 * B.kKer t (x - y)) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp only [e1]
  rw [integral_double hc, ← sum_neg_distrib]
  simp only [dotProduct, LowerBlock.termY, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [LowerBlock.gradPsi]
  ring

private theorem abs_slope_le (hF : Facts S G c C B R) (hD : Data B E) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) (q : Pth B) :
    |slope F t q| ≤ E ^ 2 * B.ε * Real.exp (-t) * (1 / 2) * (B.ε * ∑ x, B.wbar F (traj q 0) x ^ 2 * B.ρ t (traj q t) x ^ 4 + B.ε⁻¹ * B.r₀ ^ 2 * B.sqGrad (B.w F (traj q 0))) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE0 : 0 < E := by linarith [hD.one_le]
  have hs := hD.sigma_nonneg t ht
  set w := B.w F (traj q 0)
  set b := B.wbar F (traj q 0)
  set z : B.Fld := B.mat (B.symk t) *ᵥ w with hz
  have ez (x : TorusSite B.N) : ∑ y, B.kKer t (x - y) * w y = z x := rfl
  have hz2 : ∑ x, z x ^ 2 ≤ E ^ 2 * (B.r₀ * Real.exp (-t)) ^ 2 * B.sqGrad w := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hD.smooth t ht w) 2
    rw [Real.sq_sqrt (LowerReduction.sqNorm_nonneg _), mul_pow, Real.sq_sqrt (LowerReduction.sqGrad_nonneg _), mul_pow] at h1
    exact h1
  set ν := E * B.ε * Real.exp (-t) with hν
  have hν0 : 0 < ν := by positivity
  have h2 (x : TorusSite B.N) : |b x * (B.σ t * B.u t (traj q t) x ^ 2) * z x| ≤ E * B.ε * (1 / 2) * (ν * (b x ^ 2 * B.ρ t (traj q t) x ^ 4) + ν⁻¹ * z x ^ 2) := by
    have h3 : 0 ≤ B.σ t * B.u t (traj q t) x ^ 2 := mul_nonneg hs (sq_nonneg _)
    have h4 := hD.square t ht (traj q t) x
    have h5 : (|b x| * B.ρ t (traj q t) x ^ 2) * |z x| ≤ 1 / 2 * (ν * (|b x| * B.ρ t (traj q t) x ^ 2) ^ 2 + ν⁻¹ * |z x| ^ 2) := by
      have h6 : 1 / 2 * (ν * (|b x| * B.ρ t (traj q t) x ^ 2) ^ 2 + ν⁻¹ * |z x| ^ 2) - (|b x| * B.ρ t (traj q t) x ^ 2) * |z x| = (ν * (|b x| * B.ρ t (traj q t) x ^ 2) - |z x|) ^ 2 / (2 * ν) := by
        field_simp
        ring
      have := div_nonneg (sq_nonneg (ν * (|b x| * B.ρ t (traj q t) x ^ 2) - |z x|)) (by positivity : 0 ≤ 2 * ν)
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg h3]
    calc _ ≤ |b x| * (E * B.ε * B.ρ t (traj q t) x ^ 2) * |z x| := by gcongr
      _ = E * B.ε * ((|b x| * B.ρ t (traj q t) x ^ 2) * |z x|) := by ring
      _ ≤ E * B.ε * (1 / 2 * (ν * (|b x| * B.ρ t (traj q t) x ^ 2) ^ 2 + ν⁻¹ * |z x| ^ 2)) := by gcongr
      _ = _ := by rw [mul_pow, sq_abs, sq_abs]; ring
  have e : slope F t q = ∑ x, b x * (B.σ t * B.u t (traj q t) x ^ 2) * z x := rfl
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h2 x).trans ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  calc _ ≤ E * B.ε * (1 / 2) * (ν * ∑ x, b x ^ 2 * B.ρ t (traj q t) x ^ 4 + ν⁻¹ * (E ^ 2 * (B.r₀ * Real.exp (-t)) ^ 2 * B.sqGrad w)) := by gcongr
    _ = _ := by
        have := Real.exp_pos (-t)
        rw [hν]
        field_simp

private theorem slope_level (M : Model B P Q) (hc : 0 < c) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) (hch : B.IsChain φ H P) {C₁ C₂ : ℝ} (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩)
    {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) :
    ∫⁻ ω, ENNReal.ofReal |slope F t (Q ω)| ∂P ≤ ENNReal.ofReal (E ^ 2 * (1 / 2) * (E ^ 2 + B.Ξ ^ C₂) * B.ε ^ 2 * 𝒩 * Real.exp (-t)) := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hl := last_nonneg (B := B) hε
  have hΞ : 0 < B.Ξ ^ C₂ := Real.rpow_pos_of_pos (two_pos.trans_le hD.two_le) _
  have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
  have hw (x : TorusSite B.N) : Measurable fun k => B.wbar F k x := measurable_wbar hC.trial x
  have f1 : ∫⁻ ω, ENNReal.ofReal (∑ x, B.wbar F (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4) ∂P ≤ ENNReal.ofReal (E * (E * 𝒩)) := by
    rw [lintegral_ofReal_sum _ (f := fun x ω => B.wbar F (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4)
      (fun x => (((hw x).comp (hmt 0)).pow_const 2).mul (((measurable_rho B t x).comp (hmt t)).pow_const 4)) fun x ω => mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _)]
    calc _ ≤ ∑ x, ∫⁻ k, ENNReal.ofReal (E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) ∂B.obsLaw 0 := by
          refine sum_le_sum fun x _ => (two_le M hD hr (m := 4) (by norm_num) le_rfl ht.1 ht.2 ((hw x).pow_const 2) (fun k => sq_nonneg _) x).trans (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_)
          have := rho_pow_mono hr k x (show 4 ≤ 20 by norm_num)
          gcongr
      _ = ∫⁻ k, ENNReal.ofReal (E * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20) ∂B.obsLaw 0 := by
          rw [← lintegral_ofReal_sum _ (f := fun x k => E * (B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20)) (fun x => (((hw x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)).const_mul E)
            fun x k => mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _))]
          simp only [mul_sum]
      _ ≤ _ := lintegral_ofReal_mul_le (by linarith) hC.weight
  have hmw : Measurable fun k => B.sqGrad (B.w F k) := by
    have h (y : TorusSite B.N) : Measurable fun k => B.w F k y := (isTame_w hε hF.ε_le hr hC.trial y).continuous.measurable
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun x _ => ((h _).sub (h _)).pow_const 2
  have f2 : ∫⁻ ω, ENNReal.ofReal (B.sqGrad (B.w F (traj (Q ω) 0))) ∂P ≤ ENNReal.ofReal ((B.r₀⁻¹) ^ 2 * (B.Ξ ^ C₂ * B.ε ^ 2 * 𝒩)) := by
    rw [M.level 0 ⟨by norm_num, hl⟩ (fun k => ENNReal.ofReal (B.sqGrad (B.w F k))) hmw.ennreal_ofReal]
    exact input_slow hc hF hch hadm
  have g1 := lintegral_ofReal_mul_le hε.le f1
  have g2 := lintegral_ofReal_mul_le (show 0 ≤ B.ε⁻¹ * B.r₀ ^ 2 by positivity) f2
  have h0 (ω : Ω) : 0 ≤ B.ε * ∑ x, B.wbar F (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 :=
    mul_nonneg hε.le (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _))
  have h0' (ω : Ω) : 0 ≤ B.ε⁻¹ * B.r₀ ^ 2 * B.sqGrad (B.w F (traj (Q ω) 0)) := mul_nonneg (by positivity) (LowerReduction.sqGrad_nonneg _)
  have g3 : ∫⁻ ω, ENNReal.ofReal (B.ε * ∑ x, B.wbar F (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 + B.ε⁻¹ * B.r₀ ^ 2 * B.sqGrad (B.w F (traj (Q ω) 0))) ∂P ≤
      ENNReal.ofReal (B.ε * (E * (E * 𝒩)) + B.ε⁻¹ * B.r₀ ^ 2 * ((B.r₀⁻¹) ^ 2 * (B.Ξ ^ C₂ * B.ε ^ 2 * 𝒩))) := by
    simp only [ENNReal.ofReal_add (h0 _) (h0' _)]
    have hm2 : Measurable fun ω => ENNReal.ofReal (B.ε⁻¹ * B.r₀ ^ 2 * B.sqGrad (B.w F (traj (Q ω) 0))) := ((hmw.comp (hmt 0)).const_mul _).ennreal_ofReal
    rw [lintegral_add_right _ hm2, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add g1 g2
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (abs_slope_le hF hD ht (Q ω))).trans ((lintegral_ofReal_mul_le (by positivity) g3).trans_eq (congrArg _ ?_))
  field_simp

private theorem cross_le (M : Model B P Q) (hc : 0 < c) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) (hch : B.IsChain φ H P) {C₁ C₂ : ℝ} (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    ∫⁻ ω, ENNReal.ofReal |B.w F (traj (Q ω) 0) ⬝ᵥ B.termY F (traj (Q ω))| ∂P ≤ ENNReal.ofReal (E ^ 2 * (1 / 2) * (E ^ 2 + B.Ξ ^ C₂) * B.ε ^ 2 * 𝒩) := by
  have hE := hD.one_le
  have hN := hC.pos
  have hl := last_nonneg (B := B) hF.ε_pos
  have hP := M.prob
  have hΞ : 0 < B.Ξ ^ C₂ := Real.rpow_pos_of_pos (two_pos.trans_le hD.two_le) _
  have hm : Measurable (Function.uncurry fun (t : ℝ) (q : Pth B) => |slope F t q|) := (continuous_abs.comp (continuous_slope hF hC.trial)).measurable
  have hb0 := fun t ht => slope_level M hc hF hD hC hch hadm (t := t) ht
  set D := E ^ 2 * (1 / 2) * (E ^ 2 + B.Ξ ^ C₂) * B.ε ^ 2 * 𝒩 with hDd
  have hD0 : 0 ≤ D := by positivity
  have key := lintegral_time (P := P) (Q := Q) M.meas hl (g := fun t q => |slope F t q|) (fun t q => abs_nonneg _) hm (continuous_slope_time hF hC.trial) (b := fun t => D * Real.exp (-t)) (by fun_prop)
    (fun t => by positivity) hb0
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [dot_termY hF, abs_neg]
    exact intervalIntegral.abs_integral_le_integral_abs hl
  · have h1 : ∫ t in (0 : ℝ)..B.last, Real.exp (-t) = 1 - Real.exp (-B.last) := by
      rw [intervalIntegral.integral_comp_neg fun t => Real.exp t, integral_exp, neg_zero, Real.exp_zero]
    rw [intervalIntegral.integral_const_mul, h1]
    exact mul_le_of_le_one_right hD0 (by linarith [Real.exp_pos (-B.last)])

/-! ### The energy -/

private theorem square_le (w Y m r : B.Fld) {l : ℝ} (hl : 0 < l) :
    sqNorm (w + Y - m + r) ≤ (sqNorm w - 2 * (w ⬝ᵥ m) + sqNorm Y) + 2 * (w ⬝ᵥ r) + 2 * (w ⬝ᵥ Y) + l⁻¹ * sqNorm Y + (l + 1) * 2 * (sqNorm m + sqNorm r) := by
  simp only [sqNorm, dotProduct, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  have h1 : l⁻¹ * Y x ^ 2 + l * (r x - m x) ^ 2 - 2 * (Y x * (r x - m x)) = (Y x - l * (r x - m x)) ^ 2 / l := by
    field_simp
    ring
  have h2 := div_nonneg (sq_nonneg (Y x - l * (r x - m x))) hl.le
  have h3 : (r x - m x) ^ 2 ≤ 2 * (m x ^ 2 + r x ^ 2) := by nlinarith [sq_nonneg (r x + m x)]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ l + 1 by linarith)
  linarith

private theorem integral_comb {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) (h₆ : Integrable f₆ P)
    (h₇ : Integrable f₇ P) (a b : ℝ) :
    Integrable (fun ω => (f₁ ω - 2 * f₂ ω + f₃ ω) + 2 * f₄ ω + 2 * f₅ ω + a * f₃ ω + b * (f₆ ω + f₇ ω)) P ∧
      ∫ ω, ((f₁ ω - 2 * f₂ ω + f₃ ω) + 2 * f₄ ω + 2 * f₅ ω + a * f₃ ω + b * (f₆ ω + f₇ ω)) ∂P =
        (∫ ω, f₁ ω ∂P - 2 * ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P) + 2 * ∫ ω, f₄ ω ∂P + 2 * ∫ ω, f₅ ω ∂P + a * ∫ ω, f₃ ω ∂P + b * (∫ ω, f₆ ω ∂P + ∫ ω, f₇ ω ∂P) := by
  have i1 : Integrable (fun ω => f₁ ω - 2 * f₂ ω) P := h₁.sub (h₂.const_mul 2)
  have i2 : Integrable (fun ω => f₁ ω - 2 * f₂ ω + f₃ ω) P := i1.add h₃
  have i3 : Integrable (fun ω => f₁ ω - 2 * f₂ ω + f₃ ω + 2 * f₄ ω) P := i2.add (h₄.const_mul 2)
  have i4 : Integrable (fun ω => f₁ ω - 2 * f₂ ω + f₃ ω + 2 * f₄ ω + 2 * f₅ ω) P := i3.add (h₅.const_mul 2)
  have i5 : Integrable (fun ω => f₁ ω - 2 * f₂ ω + f₃ ω + 2 * f₄ ω + 2 * f₅ ω + a * f₃ ω) P := i4.add (h₃.const_mul a)
  have i6 : Integrable (fun ω => b * (f₆ ω + f₇ ω)) P := (h₆.add h₇).const_mul b
  refine ⟨i5.add i6, ?_⟩
  rw [integral_add i5 i6, integral_add i4 (h₃.const_mul a), integral_add i3 (h₅.const_mul 2), integral_add i2 (h₄.const_mul 2), integral_add i1 h₃, integral_sub h₁ (h₂.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_add h₆ h₇]

private theorem energy_le (hc : 0 < c) (hF : Facts S G c C B R) (hD : Data B E) (hC : Coeff B E F 𝒩) {C₁ C₂ g : ℝ} (hadm : B.IsAdmissible C₁ C₂ (-1) F 𝒩)
    (hgain : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
      Integrable (fun k => sqNorm (B.w F k)) (B.obsLaw 0) ∧ Integrable (fun k => B.w F k ⬝ᵥ B.termM F k) (B.obsLaw 0) ∧
      Integrable (fun ω => sqNorm (B.termY F (B.path H ω))) P ∧
      ∫ k, sqNorm (B.w F k) ∂B.obsLaw 0 - 2 * ∫ k, B.w F k ⬝ᵥ B.termM F k ∂B.obsLaw 0 + ∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P ≤ g * 𝒩) :
    ∫ k, sqNorm (B.tilde B.last (B.next F) k) ∂B.obsLaw B.last ≤ (g + E ^ 2 * (E ^ 2 + B.Ξ ^ C₂) * B.ε ^ 2 + 9 * E * B.ε ^ 2 * √B.K) * 𝒩 := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hN := hC.pos
  have hl := last_nonneg (B := B) hε
  have hT := hC.trial
  have hΞ : 0 < B.Ξ ^ C₂ := Real.rpow_pos_of_pos (two_pos.trans_le hD.two_le) _
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hF.param (isChainBase_top B.N)
  replace hch : B.IsChain φ H P := hch
  obtain ⟨L, V, hd, M⟩ := exists_model hF hch
  have hP := hch.isProbabilityMeasure
  obtain ⟨-, -, -, -, hNt, hWi, hR0⟩ := blockIdentity B hε hε1 hF.param hr F hT Ω P φ H hch
  obtain ⟨g1, g2, g3, g4⟩ := hgain Ω P φ H hch
  obtain ⟨m1, m2⟩ := hC.normM
  obtain ⟨r1, r2⟩ := hC.normR Ω P φ H hch
  obtain ⟨-, y2⟩ := hC.normY Ω P φ H hch
  have hH0 : Measurable (H (B.len 0)) := hch.measurable_obs _ (mem_chainLengths hF 0)
  have hH1 : P.map (H (B.len 0)) = B.obsLaw 0 := map_obs hε hε1 hF.param hr hch 0
  have tr {f : B.Fld → ℝ} (hi : Integrable f (B.obsLaw 0)) : Integrable (fun ω => f (B.path H ω 0)) P ∧ ∫ ω, f (B.path H ω 0) ∂P = ∫ k, f k ∂B.obsLaw 0 := by
    rw [← hH1] at hi ⊢
    exact ⟨(integrable_map_measure hi.aestronglyMeasurable hH0.aemeasurable).1 hi, (integral_map hH0.aemeasurable hi.aestronglyMeasurable).symm⟩
  obtain ⟨w1, w2⟩ := tr g1
  obtain ⟨wm1, wm2⟩ := tr g2
  obtain ⟨m3, m4⟩ := tr m1
  obtain ⟨z1, z2⟩ := hR0 (B.w F) fun y => by
    obtain ⟨_, m, -, -, hb, -⟩ := exists_growth (isTame_w hε hε1 hr hT y).isTrialFunction.polyLipschitz
    have hm := (isTame_w hε hε1 hr hT y).continuous.measurable
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (integrable_pow hF 0 hm ⟨_, m, hb⟩ 2)
  -- the product of `w` and `𝒴`
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (-1) B.last, traj (L (H (B.len B.last) ω) + V ω) t = B.path H ω t := hd.path
  have cr := cross_le M hc hF hD hC hch hadm
  have hYm (y : TorusSite B.N) := measurable_termY hε hε1 hr hT (measurable_path M) y
  have hwm (y : TorusSite B.N) : Measurable fun k => B.w F k y := (isTame_w hε hε1 hr hT y).continuous.measurable
  have hm0 := (continuous_traj_at (B := B) 0).measurable.comp M.meas
  obtain ⟨c1, c2⟩ := integral_le_of_lintegral (fun ω => abs_nonneg _) (Measurable.aestronglyMeasurable (by
    have h : Measurable fun ω => B.w F (traj (L (H (B.len B.last) ω) + V ω) 0) ⬝ᵥ B.termY F (traj (L (H (B.len B.last) ω) + V ω)) :=
      Finset.measurable_fun_sum _ fun y _ => ((hwm y).comp hm0).mul (hYm y)
    exact continuous_abs.measurable.comp h)) (by positivity) cr
  have ec : (fun ω => |B.w F (traj (L (H (B.len B.last) ω) + V ω) 0) ⬝ᵥ B.termY F (traj (L (H (B.len B.last) ω) + V ω))|) =ᵐ[P] fun ω => |B.w F (B.path H ω 0) ⬝ᵥ B.termY F (B.path H ω)| := by
    filter_upwards [hae] with ω hω
    have h0 := hω 0 ⟨by norm_num, hl⟩
    have h1 : B.termY F (traj (L (H (B.len B.last) ω) + V ω)) = B.termY F (B.path H ω) := by
      funext y
      simp only [LowerBlock.termY, h0]
      exact sum_congr rfl fun x _ => congrArg _ (gradPsi_congr hε (fun s hs => hω s ⟨by linarith [hs.1], hs.2⟩) x y)
    rw [h0, h1]
  replace c1 := c1.congr ec
  rw [integral_congr_ae ec] at c2
  -- the square of `𝒲`
  have hK1 := one_le_K (B := B) hε
  set l := √(B.K : ℝ) with hld
  have hl1 : 1 ≤ l := Real.one_le_sqrt.2 hK1
  have hl0 : 0 < l := by linarith
  have hlK : l * l = B.K := Real.mul_self_sqrt (by linarith)
  let U : Ω → ℝ := fun ω => (sqNorm (B.w F (B.path H ω 0)) - 2 * (B.w F (B.path H ω 0) ⬝ᵥ B.termM F (B.path H ω 0)) + sqNorm (B.termY F (B.path H ω))) + 2 * (B.w F (B.path H ω 0) ⬝ᵥ B.termR F (B.path H ω)) +
    2 * |B.w F (B.path H ω 0) ⬝ᵥ B.termY F (B.path H ω)| + l⁻¹ * sqNorm (B.termY F (B.path H ω)) + (l + 1) * 2 * (sqNorm (B.termM F (B.path H ω 0)) + sqNorm (B.termR F (B.path H ω)))
  obtain ⟨hUi, hUe⟩ : Integrable U P ∧ ∫ ω, U ω ∂P = _ := integral_comb w1 wm1 g3 z1 c1 m3 r1 l⁻¹ ((l + 1) * 2)
  rw [w2, wm2, z2, m4] at hUe
  have hUW (ω : Ω) : sqNorm (B.termW F (B.path H ω)) ≤ U ω := by
    refine (square_le (B.w F (B.path H ω 0)) (B.termY F (B.path H ω)) (B.termM F (B.path H ω 0)) (B.termR F (B.path H ω)) hl0).trans ?_
    have := le_abs_self (B.w F (B.path H ω 0) ⬝ᵥ B.termY F (B.path H ω))
    simp only [U]
    linarith
  have hU0 (ω : Ω) : 0 ≤ U ω := (LowerReduction.sqNorm_nonneg _).trans (hUW ω)
  have hUb : ∫ ω, U ω ∂P ≤ (g + E ^ 2 * (E ^ 2 + B.Ξ ^ C₂) * B.ε ^ 2 + 9 * E * B.ε ^ 2 * l) * 𝒩 := by
    rw [hUe]
    have n1 : l⁻¹ * ∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P ≤ E * B.ε ^ 2 * l * 𝒩 := by
      calc _ ≤ l⁻¹ * (E * B.ε ^ 2 * B.K * 𝒩) := mul_le_mul_of_nonneg_left y2 (by positivity)
        _ = _ := by rw [← hlK]; field_simp
    have n2 : (l + 1) * 2 * (∫ k, sqNorm (B.termM F k) ∂B.obsLaw 0 + ∫ ω, sqNorm (B.termR F (B.path H ω)) ∂P) ≤ 8 * (E * B.ε ^ 2 * l * 𝒩) := by
      calc _ ≤ (l + l) * 2 * (E * B.ε ^ 2 * 𝒩 + E * B.ε ^ 2 * 𝒩) := by
            refine mul_le_mul (by linarith) (add_le_add m2 r2) (add_nonneg (integral_nonneg fun _ => LowerReduction.sqNorm_nonneg _) (integral_nonneg fun _ => LowerReduction.sqNorm_nonneg _)) (by positivity)
        _ = _ := by ring
    linarith
  have e1 (v : B.Fld) (x : TorusSite B.N) : ∑ y, (Pi.single x (1 : ℝ) : B.Fld) y * v y = v x := by simp [Pi.single_apply]
  have j1 := mean_sum M hε hε1 hr hF.param hT (ι := TorusSite B.N) (fun x => Pi.single x 1) (v := fun _ _ => 1) (fun x => measurable_const) (fun x k => zero_le_one) hNt
  simp only [e1, one_mul] at j1
  have j2 : ∫⁻ ω, ENNReal.ofReal (∑ x, B.termW F (traj (L (H (B.len B.last) ω) + V ω)) x ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (U ω) ∂P := by
    refine lintegral_mono_ae (hae.mono fun ω hω => ENNReal.ofReal_le_ofReal (le_of_eq_of_le (sum_congr rfl fun x _ => ?_) (hUW ω)))
    rw [termW_congr hε F (fun s hs => hω s ⟨by linarith [hs.1], hs.2⟩) x]
  have hX0 := (integral_nonneg hU0).trans hUb
  refine (integral_le_of_lintegral (fun k => LowerReduction.sqNorm_nonneg _) (Finset.measurable_fun_sum _ fun x _ => (measurable_tilde hNt _ x).pow_const 2).aestronglyMeasurable hX0
    (j1.trans (j2.trans (lintegral_le_of_integral hU0 hUi hUb)))).2

end LowerStep

open LowerStep MovingWeights in
/-- **Proposition 20.4, the energy** (line 9281). -/
theorem lowerBlockStepEnergy_of (h1 : Phi44Eps.LowerFluctuation.Stmt) (h2 : Phi44Eps.LowerResponse.Stmt) (h3 : Phi44Eps.LowerGain.Stmt) (h4 : Phi44Eps.LowerDerivatives.partCubic.Stmt)
    (h5 : Phi44Eps.LowerDerivatives.partCoefficient.Stmt) (h6 : Phi44Eps.LowerTermNorms.Stmt) : Phi44Eps.LowerBlockStep.partEnergy.Stmt := by
  filter_upwards [eventually_data h1 h2 h4 h5 h6, h3] with Cw h h3 G
  refine ((h G).and (h3 G)).mono fun S _ h => ?_
  obtain ⟨⟨c, C, hc0, -, h⟩, h3⟩ := h
  intro C₁ C₂
  obtain ⟨A, hA, h⟩ := h C₁
  obtain ⟨C₃, hC₃, h3⟩ := h3 C₁ C₂
  set A' := A + C₃ + |C₂| with hA'
  have hA0 : 0 < A' := by positivity
  filter_upwards [Ioo_mem_nhdsGT one_pos, eventually_small hA0 4 (show (0 : ℝ) < 1 / 8 by norm_num) (show (0 : ℝ) < 1 / 24 by norm_num), eventually_input C₂] with cΞ hc ⟨e₁, he₁, s₁⟩ ⟨e₂, he₂, s₂⟩
  obtain ⟨e, he, h⟩ := h cΞ hc
  obtain ⟨e₃, he₃, h3⟩ := h3 cΞ hc
  have hθ : 0 < cΞ / (2 * C₃) := div_pos hc.1 (by positivity)
  set θ := cΞ / (2 * C₃) with hθd
  refine ⟨min θ (1 / 8), lt_min hθ (by norm_num), min (min e e₃) (min (min e₁ e₂) ((2 * C₃)⁻¹ ^ θ⁻¹)), by positivity, fun ε g R => ?_⟩
  obtain ⟨n₀, h⟩ := h ε g R
  obtain ⟨n₁, h3⟩ := h3 ε g R
  refine ⟨max n₀ n₁, fun B hBε hBg hBc hBn hB F 𝒩 hadm => ?_⟩
  obtain ⟨hF, hD, hC⟩ := h B hBε hBg hBc ((le_max_left _ _).trans hBn) (hB.mono ((min_le_left _ _).trans (min_le_left _ _)))
  replace h3 := h3 B hBε hBg hBc ((le_max_right _ _).trans hBn) (hB.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have hlt := hB.ε_lt.trans_le (min_le_right _ _)
  have hε := hF.ε_pos
  have p1 := s₁ B hBc hε (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have p2 := s₂ B hBc hε (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have p3 := hlt.trans_le (min_le_right _ _)
  replace hC := hC F 𝒩 ⟨C₂, p2, hadm⟩
  have hN := hC.pos
  refine (energy_le hc0 hF hD hC hadm (h3 p2 F 𝒩 hadm)).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
  have hΞ := hD.two_le
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  set X := B.Ξ ^ A' with hX
  set m := min θ (1 / 8) with hm
  have hε1 : B.ε ≤ 1 := by linarith [hF.ε_le]
  have mono {a : ℝ} (ha : a ≤ A') : B.Ξ ^ a ≤ X := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have x1 : 1 ≤ X := Real.one_le_rpow (by linarith) hA0.le
  have xa : B.Ξ ^ A ≤ X := mono (by rw [hA']; linarith [abs_nonneg C₂])
  have xb : B.Ξ ^ C₃ ≤ X := mono (by rw [hA']; linarith [abs_nonneg C₂])
  have xc : B.Ξ ^ C₂ ≤ X := mono (by rw [hA']; linarith [le_abs_self C₂])
  have ha0 : 0 < B.Ξ ^ A := Real.rpow_pos_of_pos hΞ0 _
  have hc2 : 0 < B.Ξ ^ C₂ := Real.rpow_pos_of_pos hΞ0 _
  have hK := one_le_K (B := B) hε
  set l := √(B.K : ℝ) with hld
  have hl1 : 1 ≤ l := Real.one_le_sqrt.2 hK
  have hlK : l * l = B.K := Real.mul_self_sqrt (by linarith)
  have hem : 0 < B.ε ^ m := Real.rpow_pos_of_pos hε _
  -- `1 ≤ ε^{1/4} K^{1/2}`
  have q1 : 1 ≤ B.ε ^ (1 / 4 : ℝ) * l := by
    have h4 : (B.ε ^ (1 / 4 : ℝ))⁻¹ ≤ l := by
      refine Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ (K_ge (B := B)))
      rw [← Real.rpow_neg hε.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      norm_num
    rwa [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hε _), mul_comm] at h4
  have q2 : X ^ 4 * B.ε ^ (1 / 4 : ℝ) ≤ 1 / 24 * B.ε ^ m := by
    have h5 : B.ε ^ (1 / 4 : ℝ) = B.ε ^ (1 / 8 : ℝ) * B.ε ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hε]; norm_num
    have h6 : B.ε ^ (1 / 8 : ℝ) ≤ B.ε ^ m := Real.rpow_le_rpow_of_exponent_ge hε hε1 (min_le_right _ _)
    rw [h5, ← mul_assoc]
    exact mul_le_mul p1 h6 (Real.rpow_nonneg hε.le _) (by norm_num)
  have q3 : X ^ 4 * l ≤ 1 / 24 * B.ε ^ m * B.K := by
    calc _ ≤ X ^ 4 * l * (B.ε ^ (1 / 4 : ℝ) * l) := le_mul_of_one_le_right (by positivity) q1
      _ = X ^ 4 * B.ε ^ (1 / 4 : ℝ) * B.K := by rw [← hlK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right q2 (by linarith)
  have q4 : B.Ξ ^ C₃ + (B.Ξ ^ A) ^ 2 * ((B.Ξ ^ A) ^ 2 + B.Ξ ^ C₂) + 9 * B.Ξ ^ A * l ≤ 12 * (X ^ 4 * l) := by
    have y1 : X ≤ X ^ 4 := le_self_pow₀ x1 (by norm_num)
    have y2 : X ^ 4 ≤ X ^ 4 * l := le_mul_of_one_le_right (by positivity) hl1
    have y3 : (B.Ξ ^ A) ^ 2 * ((B.Ξ ^ A) ^ 2 + B.Ξ ^ C₂) ≤ 2 * X ^ 4 := by
      calc _ ≤ X ^ 2 * (X ^ 2 + X ^ 2) := by
            have : B.Ξ ^ C₂ ≤ X ^ 2 := xc.trans (le_self_pow₀ x1 (by norm_num))
            gcongr
        _ = _ := by ring
    have y4 : B.Ξ ^ A * l ≤ X ^ 4 * l := mul_le_mul_of_nonneg_right (xa.trans y1) (by linarith)
    linarith
  have q5 : C₃ * B.Ξ ^ (-C₃⁻¹) ≤ 1 / 2 * B.ε ^ m := by
    have h7 : B.Ξ ^ (-C₃⁻¹) = B.ε ^ θ * B.ε ^ θ := by
      rw [LowerBlock.Ξ, hBc, ← Real.rpow_mul hε.le, ← Real.rpow_add hε, hθd]
      congr 1
      field_simp
      ring
    have h8 : B.ε ^ θ ≤ (2 * C₃)⁻¹ := by
      refine (Real.rpow_le_rpow hε.le p3.le hθ.le).trans_eq ?_
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
    have h9 : B.ε ^ θ ≤ B.ε ^ m := Real.rpow_le_rpow_of_exponent_ge hε hε1 (min_le_left _ _)
    calc _ = C₃ * B.ε ^ θ * B.ε ^ θ := by rw [h7]; ring
      _ ≤ C₃ * (2 * C₃)⁻¹ * B.ε ^ m := by gcongr
      _ = _ := by field_simp
  have e6 : B.ε ^ (2 + m) = B.ε ^ 2 * B.ε ^ m := by rw [Real.rpow_add hε, Real.rpow_two]
  rw [e6]
  have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q5 (show (0 : ℝ) ≤ B.K by linarith)) (sq_nonneg B.ε)
  have h11 := mul_le_mul_of_nonneg_left (q4.trans (mul_le_mul_of_nonneg_left q3 (by norm_num))) (sq_nonneg B.ε)
  linarith

end Phi44Eps.Proofs
