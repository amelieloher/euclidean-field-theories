module

public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Tangent.Exponential
import Phi44Eps.Proofs.S9.Tangent.Flow
import Phi44Eps.Proofs.S9.Tangent.Moment
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The range of the propagator of the chain

Paper `paper/phi44eps.tex`, `l.src.tangent`, e.src.kernel (line 3012) and lines 3020–3024. The target is `chainTangentKernel`.

`Π_{r,R} = e^A` with the convolution `A = ∫_r^R α d_u K_u G_u du/u ≥ 0`. Its sum is `e^S` with `S = ∑ₓ A(x)`. The weight `w(x) = e^{c|x|/R}` is submultiplicative, so the weighted sum is at most
`e^{S_w}` with `S_w = ∑ₓ w(x) A(x)`. Since `w - 1 ≤ (u/R) e^{c|x|/u}` for `u ≤ R`, and `∑ₓ e^{c|x|/u} (K_u G_u)(x) ≤ C u^α` for `c ≤ min(c₁,1)`, the difference `S_w - S` is at most
`∫_r^R (Cu/R) du/u ≤ C`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace SourceTangent

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r R : ℝ}

/-- `e^{θs} - 1 ≤ θ e^s` for `0 ≤ θ ≤ 1`: the convexity at line 3021. -/
private theorem exp_mul_sub_one_le {θ s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Real.exp (θ * s) - 1 ≤ θ * Real.exp s := by
  have h := convexOn_exp.2 (mem_univ s) (mem_univ 0) h0 (sub_nonneg.2 h1) (add_sub_cancel θ 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  linarith

private theorem sum_sub (f : TorusSite N → ℝ) (z : TorusSite N) : ∑ x, f (x - z) = ∑ x, f x := Equiv.sum_comp (Equiv.subRight z) f

omit [NeZero N] in
/-- The exponential weights are submultiplicative. -/
private theorem weight_le {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (x y : TorusSite N) :
    Real.exp (c * torusNorm x / u) ≤ Real.exp (c * torusNorm (x - y) / u) * Real.exp (c * torusNorm y / u) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, ← mul_add]
  have h := FiniteSet.torusNorm_add_le (x - y) y
  rw [sub_add_cancel] at h
  gcongr

/-- **The weighted sum of `K_u G_u`** on the length `u`. -/
private theorem sum_weight_response_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {c₁ C₁ c u : ℝ} (hu : 1 ≤ u) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : c ≤ c₁)
    (h : ∑ x : TorusSite N, Real.exp (c₁ * torusNorm x / u) * twoPoint (torusCutLaw N ε g lam u 0) x ≤ C₁ * u ^ alphaExp ε) :
    ∑ x, Real.exp (c * torusNorm x / u) * chainResponse N ε g lam u 0 x 0 ≤ 2 * (8 * Real.exp (3 * Real.exp (1 / 2))) * C₁ := by
  have hu0 : 0 < u := one_pos.trans_le hu
  set K₀ : ℝ := 8 * Real.exp (3 * Real.exp (1 / 2)) with hK₀
  have hK0 : 0 ≤ K₀ := by positivity
  have hG (z : TorusSite N) := twoPoint_nonneg (N := N) hε hε1 hg hu0 z
  have hK (z : TorusSite N) : 0 ≤ torusSmoothingKernel N u z := Kernels.torusHeatKernel_nonneg N (sq_nonneg u) z
  have hn (z : TorusSite N) : 0 ≤ torusNorm z := FiniteSet.torusNorm_nonneg z
  have hS : 0 ≤ ∑ x : TorusSite N, Real.exp (c₁ * torusNorm x / u) * twoPoint (torusCutLaw N ε g lam u 0) x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hG x)
  have hpow : 0 < u ^ alphaExp ε := Real.rpow_pos_of_pos hu0 _
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left (hS.trans h) hpow
  have hα0 : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hα2 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  have hd := (FreeField.cutMass_pos (ε := ε) (by linarith) hu0).le
  have h1 (z : TorusSite N) : ∑ x, Real.exp (c * torusNorm (x - z) / u) * torusSmoothingKernel N u (x - z) ≤ K₀ := by
    rw [sum_sub (fun x => Real.exp (c * torusNorm x / u) * torusSmoothingKernel N u x) z]
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hK x)).trans (sum_exp_mul_smoothing_le N hu)
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (hn x) hc1) hu0.le
  have h2 : ∑ x, Real.exp (c * torusNorm x / u) * ∑ z, torusSmoothingKernel N u (x - z) * twoPoint (torusCutLaw N ε g lam u 0) z ≤ K₀ * (C₁ * u ^ alphaExp ε) := by
    calc _ ≤ ∑ x, ∑ z, (Real.exp (c * torusNorm (x - z) / u) * torusSmoothingKernel N u (x - z)) *
            (Real.exp (c₁ * torusNorm z / u) * twoPoint (torusCutLaw N ε g lam u 0) z) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          have h3 : Real.exp (c * torusNorm z / u) ≤ Real.exp (c₁ * torusNorm z / u) :=
            Real.exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hn z)) hu0.le)
          have h4 := (weight_le hc0 hu0 x z).trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
          exact (mul_le_mul_of_nonneg_right h4 (mul_nonneg (hK (x - z)) (hG z))).trans_eq (by ring)
      _ = ∑ z, (∑ x, Real.exp (c * torusNorm (x - z) / u) * torusSmoothingKernel N u (x - z)) *
            (Real.exp (c₁ * torusNorm z / u) * twoPoint (torusCutLaw N ε g lam u 0) z) := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ ∑ z, K₀ * (Real.exp (c₁ * torusNorm z / u) * twoPoint (torusCutLaw N ε g lam u 0) z) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (h1 z) (mul_nonneg (Real.exp_pos _).le (hG z))
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h hK0
  calc _ = alphaExp ε * cutMass ε u * ∑ x, Real.exp (c * torusNorm x / u) * ∑ z, torusSmoothingKernel N u (x - z) * twoPoint (torusCutLaw N ε g lam u 0) z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [response_zero_apply hg]; ring
    _ ≤ alphaExp ε * cutMass ε u * (K₀ * (C₁ * u ^ alphaExp ε)) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hd)
    _ = alphaExp ε * (cutMass ε u * u ^ alphaExp ε) * (K₀ * C₁) := by ring
    _ ≤ 2 * 1 * (K₀ * C₁) := mul_le_mul_of_nonneg_right
        (mul_le_mul hα2 (cutMass_mul_rpow_le hε hε1 hu0) (mul_nonneg hd hpow.le) zero_le_two) (mul_nonneg hK0 hC₁)
    _ = _ := by ring

/-- The sum of `K_u G_u` is the susceptibility. -/
private theorem sum_response (hg : IsFerroParam g (-lam)) (u : ℝ) :
    ∑ x, chainResponse N ε g lam u 0 x 0 = alphaExp ε * cutMass ε u * ∑ x, twoPoint (torusCutLaw N ε g lam u 0) x := by
  simp only [response_zero_apply hg]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul, sum_sub (torusSmoothingKernel N u) z, show ∑ x, torusSmoothingKernel N u x = 1 from Kernels.sum_torusHeatKernel N _, one_mul]

end SourceTangent

open SourceTangent

/-- **Lemma 9.8, the range of `Π_{r,R}`** (`Phi44Eps.ChainTangent.partKernel.Stmt`). -/
theorem chainTangentKernel : Phi44Eps.ChainTangent.partKernel.Stmt := by
  intro c₁ hc₁ C₁
  set K₁ : ℝ := 2 * (8 * Real.exp (3 * Real.exp (1 / 2))) * C₁ with hK₁
  refine ⟨min c₁ 1, lt_min hc₁ one_pos, Real.exp K₁, fun N _ ε g lam r R hε hε1 hg hr hrR hG => ?_⟩
  set c := min c₁ 1
  have hc0 : 0 ≤ c := (lt_min hc₁ one_pos).le
  have hr0 : 0 < r := one_pos.trans_le hr
  have hR0 : 0 < R := hr0.trans_le hrR
  have hu0 {u : ℝ} (hu : u ∈ Icc r R) : 0 < u := hr0.trans_le hu.1
  set A : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.of fun x y => ∫ u in r..R, chainResponse N ε g lam u 0 x y / u with hA
  have hprop : chainPropagator N ε g lam r R = NormedSpace.exp A := rfl
  have hint (x y : TorusSite N) : IntervalIntegrable (fun u => chainResponse N ε g lam u 0 x y / u) volume r R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hrR]
    have h1 := (continuousOn_response (N := N) (V := fun _ => 0) hε hε1 hg hR0 continuousOn_const).mono fun u (hu : u ∈ Icc r R) => ⟨hu0 hu, hu.2⟩
    exact ((Continuous.matrix_elem continuous_id x y).comp_continuousOn h1).div continuousOn_id fun u hu => (hu0 hu).ne'
  have hA0 (x y : TorusSite N) : 0 ≤ A x y :=
    intervalIntegral.integral_nonneg hrR fun u hu => div_nonneg (response_nonneg hε hε1 hg (hu0 hu) 0 x y) (hu0 hu).le
  have hAT (a x y : TorusSite N) : A (x + a) (y + a) = A x y := by simp only [hA, Matrix.of_apply, response_translate]
  have hA1 (x y : TorusSite N) : A x y = A (x - y) 0 := by
    have h := hAT y (x - y) 0
    rwa [sub_add_cancel, zero_add] at h
  -- the sums of `A`, with a weight
  have hsum (v : TorusSite N → ℝ) : ∑ x, v x * A x 0 = ∫ u in r..R, (∑ x, v x * chainResponse N ε g lam u 0 x 0) / u := by
    simp only [hA, Matrix.of_apply, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun x _ => (hint x 0).const_mul (v x)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Finset.sum_div, mul_div_assoc]
  have hvint (v : TorusSite N → ℝ) : IntervalIntegrable (fun u => (∑ x, v x * chainResponse N ε g lam u 0 x 0) / u) volume r R := by
    simp only [Finset.sum_div, mul_div_assoc]
    have h := IntervalIntegrable.sum Finset.univ fun x (_ : x ∈ Finset.univ) => (hint x 0).const_mul (v x)
    refine h.congr fun u _ => ?_
    simp only [Finset.sum_apply]
  set S : ℝ := ∑ x, A x 0 with hS
  have hSeq : S = ∫ u in r..R, alphaExp ε * cutMass ε u * (∑ x, twoPoint (torusCutLaw N ε g lam u 0) x) / u := by
    have h := hsum fun _ => 1
    simp only [one_mul, sum_response hg] at h
    exact h
  have hone : ∑ x, chainPropagator N ε g lam r R x 0 = Real.exp S := by
    have h := sum_mul_exp_eq (A := A) (v := fun _ => 1) (s := S) (fun y => by
      simp only [one_mul, mul_one]
      rw [hS, ← sum_sub (fun x => A x 0) y]
      exact Finset.sum_congr rfl fun x _ => hA1 x y) 0
    simpa only [one_mul, mul_one, hprop] using h
  refine ⟨fun x y => ⟨exp_apply_nonneg hA0 x y, ?_⟩, ?_, by rw [hone, hSeq]⟩
  · have h := exp_translate hAT y (x - y) 0
    rw [sub_add_cancel, zero_add] at h
    exact h
  -- the weighted sum
  let v : TorusSite N → ℝ := fun x => Real.exp (c * torusNorm x / R)
  have hv0 (x : TorusSite N) : 0 ≤ v x := (Real.exp_pos _).le
  have hvz : v 0 = 1 := by simp [v, FiniteSet.torusNorm_zero]
  set Sw : ℝ := ∑ x, v x * A x 0 with hSw
  have hw : ∑ x, v x * NormedSpace.exp A x 0 ≤ Real.exp Sw * v 0 := by
    refine sum_mul_exp_le hA0 (Finset.sum_nonneg fun x _ => mul_nonneg (hv0 x) (hA0 x 0)) (fun y => ?_) 0
    rw [← sum_sub (fun x => v x * A x 0) y, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← hA1, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (weight_le hc0 hR0 x y) (hA0 x y)
  have hdiff : Sw - S ≤ K₁ := by
    have h1 : Sw - S = ∫ u in r..R, (∑ x, (v x - 1) * chainResponse N ε g lam u 0 x 0) / u := by
      rw [← hsum, hSw, hS, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∀ u ∈ Icc r R, (∑ x, (v x - 1) * chainResponse N ε g lam u 0 x 0) / u ≤ K₁ / R := by
      intro u hu
      have hu1 := hu0 hu
      rw [div_le_iff₀ hu1]
      calc _ ≤ ∑ x, u / R * (Real.exp (c * torusNorm x / u) * chainResponse N ε g lam u 0 x 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (response_nonneg hε hε1 hg hu1 0 x 0)
            have h3 := exp_mul_sub_one_le (s := c * torusNorm x / u) (div_nonneg hu1.le hR0.le) ((div_le_one hR0).2 hu.2)
            have h4 : u / R * (c * torusNorm x / u) = c * torusNorm x / R := by field_simp
            rwa [h4] at h3
        _ ≤ u / R * K₁ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_weight_response_le hε hε1 hg (hr.trans hu.1) hc0 (min_le_right _ _) (min_le_left _ _) (hG u hu))
              (div_nonneg hu1.le hR0.le)
        _ = _ := by ring
    have hK1 : 0 ≤ K₁ := by
      have h3 : (0 : ℝ) ≤ ∑ x, Real.exp (c * torusNorm x / r) * chainResponse N ε g lam r 0 x 0 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (response_nonneg hε hε1 hg hr0 0 x 0)
      exact h3.trans (sum_weight_response_le hε hε1 hg hr hc0 (min_le_right _ _) (min_le_left _ _) (hG r ⟨le_rfl, hrR⟩))
    rw [h1]
    calc _ ≤ ∫ _ in r..R, K₁ / R := intervalIntegral.integral_mono_on hrR (hvint _) intervalIntegrable_const h2
      _ = (R - r) / R * K₁ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ 1 * K₁ := mul_le_mul_of_nonneg_right ((div_le_one hR0).2 (by linarith)) hK1
      _ = K₁ := one_mul _
  calc _ ≤ Real.exp Sw * v 0 := hw
    _ = Real.exp Sw := by rw [hvz, mul_one]
    _ ≤ Real.exp (K₁ + S) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, hone]

end Phi44Eps.Proofs
