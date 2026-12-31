module

public import Phi44.Proofs.S8b.Coef.CenteredRow
import Phi44.Proofs.S8b.Coef.MasslessAliases
import Phi44.Proofs.S8b.Coef.MomentSums
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The massless conditional-mean displacement moments

Through degree two the centered row has only the central alias. Its first
moment is zero and its second moment is independent of the fine site. These
are the cancellations required by paper lines 2154–2160.
-/

open Filter
open scoped ContDiff Topology

namespace Phi44.Proofs

private theorem coef_sine_derivative_zero {ι : Type*} (f w : ι → ℝ)
    (h : Summable (fun z => w z * f z)) :
    deriv (fun u : ℝ => ∑' z, f z * Real.sin (u * w z)) 0 = ∑' z, w z * f z := by
  let g (z : ι) (u : ℝ) := f z * Real.sin (u * w z)
  let gp (z : ι) (u : ℝ) := (w z * f z) * Real.cos (u * w z)
  have hg (z : ι) (u : ℝ) : HasDerivAt (g z) (gp z u) u := by
    have hh := (((hasDerivAt_id u).mul_const (w z)).sin.const_mul (f z))
    convert hh using 1
    · rfl
    · dsimp only [g, gp, id]
      ring
  have hh : HasDerivAt (fun u => ∑' z, g z u) (∑' z, gp z 0) 0 := by
    have hzero : Summable (fun z => g z 0) := by simp [g]
    refine hasDerivAt_tsum h.abs hg (fun z u => ?_) hzero 0
    rw [Real.norm_eq_abs, show gp z u = (w z * f z) * Real.cos (u * w z) from rfl, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  simpa [g, gp] using hh.deriv

private theorem coef_cosine_curvature_zero {ι : Type*} (f w : ι → ℝ)
    (h0 : Summable f) (h1 : Summable (fun z => w z * f z))
    (h2 : Summable (fun z => w z ^ 2 * f z)) :
    iteratedDeriv 2 (fun u : ℝ => ∑' z, f z * Real.cos (u * w z)) 0 = -(∑' z, w z ^ 2 * f z) := by
  let g (z : ι) (u : ℝ) := f z * Real.cos (u * w z)
  let gp (z : ι) (u : ℝ) := -(w z * f z) * Real.sin (u * w z)
  let gpp (z : ι) (u : ℝ) := -(w z ^ 2 * f z) * Real.cos (u * w z)
  have hg (z : ι) (u : ℝ) : HasDerivAt (g z) (gp z u) u := by
    have hh := (((hasDerivAt_id u).mul_const (w z)).cos.const_mul (f z))
    convert hh using 1
    · rfl
    · dsimp only [g, gp, id]
      ring
  have hgp (z : ι) (u : ℝ) : HasDerivAt (gp z) (gpp z u) u := by
    have hh := (((hasDerivAt_id u).mul_const (w z)).sin.const_mul (-(w z * f z)))
    convert hh using 1
    · rfl
    · dsimp only [gp, gpp, id]
      ring
  have hD (u : ℝ) : deriv (fun u => ∑' z, g z u) u = ∑' z, gp z u := by
    have hzero : Summable (fun z => g z 0) := by simpa [g] using h0
    refine (hasDerivAt_tsum h1.abs hg (fun z v => ?_) hzero u).deriv
    rw [Real.norm_eq_abs, show gp z v = -(w z * f z) * Real.sin (v * w z) from rfl, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hh : HasDerivAt (fun u => ∑' z, gp z u) (∑' z, gpp z 0) 0 := by
    have hzero : Summable (fun z => gp z 0) := by simp [gp]
    refine hasDerivAt_tsum h2.abs hgp (fun z u => ?_) hzero 0
    rw [Real.norm_eq_abs, show gpp z u = -(w z ^ 2 * f z) * Real.cos (u * w z) from rfl, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (deriv (fun u => ∑' z, g z u)) 0 = _
  rw [funext hD, ← tsum_neg]
  simpa [gpp] using hh.deriv

private theorem coef_centered_moment_summable
    (hg : GaussianReference.onZ4.Stmt) (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) (p : ℕ) :
    Summable (fun y : Site => ((y 0 : ℝ) - (x 0 : ℝ) / (b : ℝ) ^ m) ^ p *
      condMeanZ4 b 0 m ν 0 x y) := by
  obtain ⟨a, ha, C, hC, hg⟩ := hg
  let s := b ^ m
  have hs : (0 : ℝ) < s := by dsimp [s]; positivity
  let A := C * (s : ℝ)⁻¹
  let r := a / (s : ℝ)
  let g (z : Site) := (z 0 : ℝ) ^ p * (A * Real.exp (-r * siteNorm z))
  have hg₀ : Summable g := coef_summable_moment_of_exp (div_pos ha hs)
    (fun z => (abs_of_nonneg (by dsimp [A]; positivity)).le) p
  let e (y : Site) := (s : ℤ) • y - x
  have he : Function.Injective e := by
    intro y z h
    funext j
    have hh := congrFun (sub_left_inj.mp h) j
    simp only [Pi.smul_apply, smul_eq_mul] at hh
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne s)) hh
  refine ((hg₀.abs.comp_injective he).mul_left ((s : ℝ)⁻¹ ^ p)).of_norm_bounded fun y => ?_
  have h := (hg b hb ho m ν hν 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.2.1 0 m.zero_le x y
  have h₁ : |condMeanZ4 b 0 m ν 0 x y| ≤ A * Real.exp (-r * siteNorm (e y)) := by
    have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (by positivity)).trans h)
    simp only [Nat.sub_zero] at hh
    have hs' : ((b : ℝ) ^ m) = (s : ℝ) := (Nat.cast_pow b m).symm
    rw [hs', refZ4_siteNorm_sub_comm x] at hh
    dsimp only [A, r, e]
    rw [show -(a / (s : ℝ)) * siteNorm ((s : ℤ) • y - x) =
      -a * siteNorm ((s : ℤ) • y - x) / (s : ℝ) by ring]
    exact hh
  have hcoord : (y 0 : ℝ) - (x 0 : ℝ) / (b : ℝ) ^ m = (e y 0 : ℝ) * (s : ℝ)⁻¹ := by
    have hs' : ((b : ℝ) ^ m) = (s : ℝ) := (Nat.cast_pow b m).symm
    rw [hs']
    simp only [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [hs.ne']
  rw [Real.norm_eq_abs, hcoord, abs_mul, abs_pow, abs_mul, abs_of_pos (inv_pos.mpr hs), mul_pow]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  dsimp only [Function.comp_apply, g, A]
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ C * (s : ℝ)⁻¹ * Real.exp (-r * siteNorm (e y)))]
  ring

/-- Relative to the rescaled fine site, the massless conditional mean has
zero first moment. Its second moment is the common central-alias curvature,
with the row normalization `ℓ_m⁻¹`. -/
public theorem coef_condMean_centered_moments
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) :
    let s := (b : ℝ) ^ m
    let f := condMeanZ4 b 0 m ν 0 x
    let w (y : Site) := (y 0 : ℝ) - (x 0 : ℝ) / s
    HasSum f s⁻¹ ∧ HasSum (fun y => w y * f y) 0 ∧
      HasSum (fun y => w y ^ 2 * f y) (s⁻¹ * (2 * ν * tau b m - (1 - s⁻¹ ^ 2) / 12)) := by
  intro s f w
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  let j (k : Fin 4 → Fin (b ^ m)) (u : ℝ) := jhatSymbol b m ν 0 (fun i => if i = 0 then u else 0) k
  let a (k : Fin 4 → Fin (b ^ m)) := coef_aliasResiduePhase (b ^ m) k x
  let G (u : ℝ) := ∑' y : Site, f y * Real.sin (u * w y)
  let H (u : ℝ) := ∑' y : Site, f y * Real.cos (u * w y)
  let I₁ (k : Fin 4 → Fin (b ^ m)) (u : ℝ) := (a k).im * (j k u - j k (-u))
  let I₂ (k : Fin 4 → Fin (b ^ m)) (u : ℝ) := (a k).re * (j k u + j k (-u))
  have hI₀ : a 0 = 1 := by
    simp [a, coef_aliasResiduePhase, RefZ4Fourier.phase, momentumDot, aliasMomentum]
  have hsum (u : ℝ) (hu : |u| ≤ Real.pi) :
      G u = (s⁻¹ / 2) * ∑ k, I₁ k u ∧ H u = (s⁻¹ / 2) * ∑ k, I₂ k u := by
    have h := coef_condMean_centered_fourier_zero hs hv hg b hb ho m hν x hu
    have hr := Complex.hasSum_re h
    have hi := Complex.hasSum_im h
    have h₁ : (fun y : Site => ((f y : ℂ) * Complex.exp (((u * w y : ℝ) : ℂ) * Complex.I)).im) =
        fun y => f y * Real.sin (u * w y) := by
      funext y
      simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have h₂ : (fun y : Site => ((f y : ℂ) * Complex.exp (((u * w y : ℝ) : ℂ) * Complex.I)).re) =
        fun y => f y * Real.cos (u * w y) := by
      funext y
      simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    dsimp only at hr hi
    change HasSum (fun y : Site => ((f y : ℂ) * Complex.exp (((u * w y : ℝ) : ℂ) * Complex.I)).re) _ at hr
    change HasSum (fun y : Site => ((f y : ℂ) * Complex.exp (((u * w y : ℝ) : ℂ) * Complex.I)).im) _ at hi
    rw [h₂] at hr
    rw [h₁] at hi
    constructor
    · refine hi.tsum_eq.trans ?_
      change (((s : ℂ)⁻¹ * (∑ k, ((j k u : ℂ) * a k + (j k (-u) : ℂ) * star (a k)))) / 2).im = _
      rw [div_eq_mul_inv, mul_right_comm ((s : ℂ)⁻¹), ← Complex.ofReal_inv,
        show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
      rw [show s⁻¹ * (1 / 2 : ℝ) = s⁻¹ / 2 by ring]
      apply congrArg (fun z : ℝ => s⁻¹ / 2 * z)
      change Complex.imCLM (∑ k, ((j k u : ℂ) * a k + (j k (-u) : ℂ) * star (a k))) =
        ∑ k, I₁ k u
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [I₁, Complex.imCLM_apply, Complex.add_im, Complex.im_ofReal_mul, Complex.star_def, Complex.conj_im]
        ring
    · refine hr.tsum_eq.trans ?_
      change (((s : ℂ)⁻¹ * (∑ k, ((j k u : ℂ) * a k + (j k (-u) : ℂ) * star (a k)))) / 2).re = _
      rw [div_eq_mul_inv, mul_right_comm ((s : ℂ)⁻¹), ← Complex.ofReal_inv,
        show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      rw [show s⁻¹ * (1 / 2 : ℝ) = s⁻¹ / 2 by ring]
      apply congrArg (fun z : ℝ => s⁻¹ / 2 * z)
      change Complex.reCLM (∑ k, ((j k u : ℂ) * a k + (j k (-u) : ℂ) * star (a k))) =
        ∑ k, I₂ k u
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [I₂, Complex.reCLM_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
        ring
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), |u| ≤ Real.pi := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos) fun u hu => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    exact hu.le
  have hGnear : G =ᶠ[𝓝 0] fun u => (s⁻¹ / 2) * ∑ k, I₁ k u := hnear.mono fun u hu => (hsum u hu).1
  have hHnear : H =ᶠ[𝓝 0] fun u => (s⁻¹ / 2) * ∑ k, I₂ k u := hnear.mono fun u hu => (hsum u hu).2
  obtain ⟨hj, hj₀, hj₁, hj₂⟩ := coef_massless_central_alias_jet b m ho hν₀
  have hjS k (hk : k ≠ 0) := coef_massless_alias_derivs b m ho hν₀ 0 k hk
  have hjs k : ContDiffAt ℝ 2 (j k) 0 := by
    by_cases hk : k = 0
    · simpa only [hk] using hj
    · exact (hjS k hk).1
  have hjneg k : ContDiffAt ℝ 2 (fun u => j k (-u)) 0 := by
    have hh : ContDiffAt ℝ 2 (j k) (-(0 : ℝ)) := by simpa only [neg_zero, Function.comp_def] using hjs k
    have h := hh.comp (0 : ℝ) (show ContDiffAt ℝ 2 (fun u : ℝ => -u) 0 by fun_prop)
    simpa only [neg_zero, Function.comp_def] using h
  have hGs : deriv G 0 = 0 := by
    rw [hGnear.deriv_eq, deriv_const_mul_field, ← iteratedDeriv_one,
      iteratedDeriv_fun_sum (fun k _ => (contDiffAt_const.mul ((hjs k).sub (hjneg k))).of_le (by decide))]
    simp only [iteratedDeriv_one]
    have hzero : (∑ k, deriv (I₁ k) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = 0
      · subst k
        simp [I₁, hI₀]
      · have hd := (hjS k hk).2.2.1
        change deriv (j k) 0 = 0 at hd
        simp only [I₁, deriv_const_mul_field]
        rw [deriv_fun_sub ((hjs k).differentiableAt (by decide)) ((hjneg k).differentiableAt (by decide))]
        simp only [← iteratedDeriv_one] at hd ⊢
        rw [iteratedDeriv_comp_neg]
        simp [hd]
    rw [hzero, mul_zero]
  have hHs : iteratedDeriv 2 H 0 = s⁻¹ * iteratedDeriv 2 (j 0) 0 := by
    rw [hHnear.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_sum (fun k _ => contDiffAt_const.mul ((hjs k).add (hjneg k)))]
    rw [Finset.sum_eq_single 0]
    · change s⁻¹ / 2 * iteratedDeriv 2 (fun u => (a 0).re * (j 0 u + j 0 (-u))) 0 = _
      simp only [hI₀, Complex.one_re, one_mul]
      rw [iteratedDeriv_fun_add (hjs 0) (hjneg 0), iteratedDeriv_comp_neg]
      norm_num
      ring
    · intro k _ hk
      have hd := (hjS k hk).2.2.2
      change iteratedDeriv 2 (j k) 0 = 0 at hd
      change iteratedDeriv 2 (fun u => (a k).re * (j k u + j k (-u))) 0 = _
      rw [iteratedDeriv_const_mul_field]
      rw [iteratedDeriv_fun_add (hjs k) (hjneg k), iteratedDeriv_comp_neg]
      simp [hd]
    · simp
  have h0 := coef_centered_moment_summable hg b hb ho m hν x 0
  have h1 := coef_centered_moment_summable hg b hb ho m hν x 1
  have h2 := coef_centered_moment_summable hg b hb ho m hν x 2
  have hf₀ : Summable f := by simpa only [pow_zero, one_mul] using h0
  have hf₁ : Summable (fun y => w y * f y) := by simpa only [pow_one] using h1
  have hf₂ : Summable (fun y => w y ^ 2 * f y) := h2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hg⟩ := hg
    simpa only [mul_zero, add_zero, inv_one, mul_one] using
      (hg b hb ho m ν hν 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.2.2.2.2.1 x
  · rw [← hGs, coef_sine_derivative_zero f w hf₁]
    exact hf₁.hasSum
  · have hh := coef_cosine_curvature_zero f w hf₀ hf₁ hf₂
    change iteratedDeriv 2 H 0 = _ at hh
    change iteratedDeriv 2 (j 0) 0 = _ at hj₂
    rw [hHs, hj₂] at hh
    rw [show s⁻¹ * (2 * ν * tau b m - (1 - s⁻¹ ^ 2) / 12) = ∑' y : Site, w y ^ 2 * f y by
      dsimp only [s]; linarith only [hh]]
    exact hf₂.hasSum

end Phi44.Proofs
