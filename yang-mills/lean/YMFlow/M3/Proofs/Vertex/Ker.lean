module

public import YMFlow.M3.Proofs.Vertex.Sym
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# l.vertex, helper: the moments of the kernel `K_∞`

For a kernel `K` with a finite weighted norm and Maxwell coefficient one, `r = m_{(z,i₂)} - m_{(0,i₁)}`:
`Σ_z K((0,i₁),(z,i₂)) = 0` and `Σ_z K((0,i₁),(z,i₂))(k·r)² = -2(|k|²δ_{i₁i₂} - k_{i₁}k_{i₂})` (`ker_sum0`, `ker_moment`). The real part of
`e^{i(k_{i₂}-k_{i₁})/2}K̂(k)` is `Σ K cos(k·r)` and that of `e^{i(k_{i₂}-k_{i₁})/2}K̂₀(k)` is `4Σ_a sin²(k_a/2)δ - 4 sin(k_{i₁}/2)sin(k_{i₂}/2)`; they
differ by `O(|k|³)`; now divide by `s²` at `sk` and let `s → 0`.
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

/-- `k·(m_{(z,i₂)} - m_{(0,i₁)})`. -/
def rk (i₁ i₂ : Dir) (k : Dir → ℝ) (z : Pt ℤ) : ℝ := ∑ a, k a * (midpt (z, i₂) a - midpt (0, i₁) a)

theorem rk_eq (i₁ i₂ : Dir) (k : Dir → ℝ) (z : Pt ℤ) :
    rk i₁ i₂ k z = (∑ a, k a * (z a : ℝ)) + (k i₂ - k i₁) / 2 := by
  have h : ∀ a, k a * (midpt (z, i₂) a - midpt (0, i₁) a) =
      k a * (z a : ℝ) + ((if a = i₂ then k a / 2 else 0) - if a = i₁ then k a / 2 else 0) := fun a => by
    simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero]
    split_ifs <;> ring
  unfold rk
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem rk_smul (i₁ i₂ : Dir) (s : ℝ) (k : Dir → ℝ) (z : Pt ℤ) : rk i₁ i₂ (s • k) z = s * rk i₁ i₂ k z := by
  unfold rk
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem abs_coord_le_ldist (i₁ i₂ : Dir) (z : Pt ℤ) (a : Dir) :
    |(z a : ℝ)| ≤ (ldist ((0, i₁) : Link ℤ) (z, i₂) : ℝ) := by
  have h1 : CoordAbs.cabs ((0 : Pt ℤ) a - z a) ≤ pdist (0 : Pt ℤ) z :=
    Finset.le_sup (f := fun i => CoordAbs.cabs ((0 : Pt ℤ) i - z i)) (Finset.mem_univ a)
  have h2 : CoordAbs.cabs ((0 : Pt ℤ) a - z a) = (z a).natAbs := by simp [CoordAbs.cabs]
  rw [h2] at h1
  have h3 : |(z a : ℝ)| = ((z a).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h3]
  exact_mod_cast h1

theorem abs_rk_le (i₁ i₂ : Dir) (k : Dir → ℝ) (z : Pt ℤ) :
    |rk i₁ i₂ k z| ≤ (∑ a, |k a|) * (1 + (ldist ((0, i₁) : Link ℤ) (z, i₂) : ℝ)) := by
  unfold rk
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := abs_le.1 (abs_coord_le_ldist i₁ i₂ z a)
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero]
  rw [abs_le]
  constructor <;> split_ifs <;> linarith [h1.1, h1.2]

/-- The weighted row sums. -/
theorem ker_weight {Kq : Kern} {ν C₀ : ℝ} (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀) (i₁ i₂ : Dir) :
    Summable fun z : Pt ℤ => |Kq (0, i₁) (z, i₂)| * (1 + (ldist ((0, i₁) : Link ℤ) (z, i₂) : ℝ)) ^ 2 := by
  have h1 : ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist ((0, i₁) : Link ℤ) e')) *
      (‖Kq (0, i₁) e'‖₊ : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (((le_max_left _ _).trans (le_iSup (fun e : Link ℤ => max
        (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kq e e'‖₊ : ℝ≥0∞))
        (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖Kq e' e‖₊ : ℝ≥0∞))) (0, i₁))).trans hw)
  have h2 := (ENNReal.summable_toReal h1).comp_injective (i := fun z : Pt ℤ => ((z, i₂) : Link ℤ))
    fun z z' h => congrArg Prod.fst h
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (h2.mul_left (2 * Real.exp ν / ν ^ 2))
  set u : ℝ := (ldist ((0, i₁) : Link ℤ) (z, i₂) : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have h3 : (Function.comp (fun e' : Link ℤ => (ENNReal.ofReal (Real.exp (ν * ldist ((0, i₁) : Link ℤ) e')) *
      (‖Kq (0, i₁) e'‖₊ : ℝ≥0∞)).toReal) fun z : Pt ℤ => ((z, i₂) : Link ℤ)) z =
      Real.exp (ν * u) * |Kq (0, i₁) (z, i₂)| := by
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  rw [h3]
  have h4 := Real.pow_div_factorial_le_exp (ν * (1 + u)) (by positivity) 2
  have h5 : Real.exp (ν * (1 + u)) = Real.exp ν * Real.exp (ν * u) := by rw [← Real.exp_add]; ring_nf
  have h6 : (1 + u) ^ 2 ≤ 2 * Real.exp ν / ν ^ 2 * Real.exp (ν * u) := by
    rw [h5, Nat.factorial_two, Nat.cast_two, mul_pow, div_le_iff₀ two_pos] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc |Kq (0, i₁) (z, i₂)| * (1 + u) ^ 2
      ≤ |Kq (0, i₁) (z, i₂)| * (2 * Real.exp ν / ν ^ 2 * Real.exp (ν * u)) :=
        mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    _ = _ := by ring

/-! ## The symbols -/

/-- `4Σ_a sin²(k_a/2) δ - 4 sin(k_{i₁}/2) sin(k_{i₂}/2)`. -/
def Qs (i₁ i₂ : Dir) (k : Dir → ℝ) : ℝ :=
  (∑ a, 4 * Real.sin (k a / 2) ^ 2) * (if i₁ = i₂ then 1 else 0) - 4 * Real.sin (k i₁ / 2) * Real.sin (k i₂ / 2)

theorem hvec_eq (k : Dir → ℝ) (i : Dir) :
    hvec k i = Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) * (2 * Complex.I * ((Real.sin (k i / 2) : ℝ) : ℂ)) := by
  have e : Complex.exp (Complex.I * (k i : ℂ)) =
      Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold hvec
  rw [e, Complex.ofReal_sin, Complex.sin]
  linear_combination (-1 + Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) ^ 2 + 1 -
    Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I_sq + h1 * 0 + h1

/-- The phase `e^{i(k_{i₂}-k_{i₁})/2}`. -/
def phs (i₁ i₂ : Dir) (k : Dir → ℝ) : ℂ := Complex.exp ((((k i₂ - k i₁) / 2 : ℝ) : ℂ) * Complex.I)

theorem phs_symbolK0 (i₁ i₂ : Dir) (k : Dir → ℝ) : phs i₁ i₂ k * symbolK0 k i₁ i₂ = ((Qs i₁ i₂ k : ℝ) : ℂ) := by
  have h1 : symbolK0 k i₁ i₂ = (hsq k : ℂ) * (if i₁ = i₂ then 1 else 0) - hvec k i₁ * star (hvec k i₂) := by
    simp [symbolK0, Matrix.vecMulVec_apply, Matrix.one_apply]
  have h2 : phs i₁ i₂ k * (hvec k i₁ * star (hvec k i₂)) =
      ((4 * Real.sin (k i₁ / 2) * Real.sin (k i₂ / 2) : ℝ) : ℂ) := by
    have hs : star (hvec k i₂) = Complex.exp (-((k i₂ / 2 : ℝ) : ℂ) * Complex.I) *
        (-(2 * Complex.I * ((Real.sin (k i₂ / 2) : ℝ) : ℂ))) := by
      rw [hvec_eq, star_mul', Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      congr 1
      · congr 1; ring
      · ring
    have he : phs i₁ i₂ k * Complex.exp (((k i₁ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((k i₂ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [phs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1; push_cast; ring
    rw [hs, hvec_eq]
    push_cast
    push_cast at he
    linear_combination (-4 * Complex.I ^ 2 * Complex.sin (k i₁ / 2) * Complex.sin (k i₂ / 2)) * he -
      4 * Complex.sin (k i₁ / 2) * Complex.sin (k i₂ / 2) * Complex.I_sq
  rw [h1, mul_sub, h2]
  have h3 : phs i₁ i₂ k * ((hsq k : ℂ) * (if i₁ = i₂ then 1 else 0)) =
      ((hsq k * (if i₁ = i₂ then 1 else 0) : ℝ) : ℂ) := by
    split_ifs with h
    · subst h; simp [phs]
    · simp
  rw [h3, ← Complex.ofReal_sub]
  congr 1
  unfold Qs hsq
  simp only [Lib.Misc.normSq_hvec_F2_1]

theorem phs_symbolK {Kq : Kern} (hs : ∀ i i' : Dir, Summable fun z : Pt ℤ => |Kq (0, i) (z, i')|) (i₁ i₂ : Dir)
    (k : Dir → ℝ) : (phs i₁ i₂ k * Kq.symbolK k i₁ i₂).re = ∑' z, Kq (0, i₁) (z, i₂) * Real.cos (rk i₁ i₂ k z) := by
  have h1 : ∀ z : Pt ℤ, phs i₁ i₂ k * ((Kq (0, i₁) (z, i₂) : ℂ) *
      Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))) =
      (Kq (0, i₁) (z, i₂) : ℂ) * Complex.exp (((rk i₁ i₂ k z : ℝ) : ℂ) * Complex.I) := by
    intro z
    rw [phs, mul_left_comm, ← Complex.exp_add, rk_eq]
    congr 2
    push_cast; ring
  have hsum : Summable fun z : Pt ℤ => (Kq (0, i₁) (z, i₂) : ℂ) *
      Complex.exp (((rk i₁ i₂ k z : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm ((hs i₁ i₂).congr fun z => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : phs i₁ i₂ k * Kq.symbolK k i₁ i₂ = ∑' z : Pt ℤ, (Kq (0, i₁) (z, i₂) : ℂ) *
      Complex.exp (((rk i₁ i₂ k z : ℝ) : ℂ) * Complex.I) := by
    rw [← tsum_congr h1, tsum_mul_left]; rfl
  rw [h2, Complex.re_tsum hsum]
  exact tsum_congr fun z => by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem ker_cubic {Kq : Kern} (hM : Kq.HasMaxwell 1) (i₁ i₂ : Dir) : ∃ C : ℝ, ∀ k : Dir → ℝ,
    |∑' z, Kq (0, i₁) (z, i₂) * Real.cos (rk i₁ i₂ k z) - Qs i₁ i₂ k| ≤ C * kEuc k ^ 3 := by
  obtain ⟨hs, C, hC⟩ := hM
  refine ⟨C, fun k => ?_⟩
  have h1 : (phs i₁ i₂ k * (Kq.symbolK k - ((1 : ℝ) : ℂ) • symbolK0 k) i₁ i₂).re =
      ∑' z, Kq (0, i₁) (z, i₂) * Real.cos (rk i₁ i₂ k z) - Qs i₁ i₂ k := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Complex.ofReal_one, one_smul, mul_sub, Complex.sub_re,
      phs_symbolK hs, phs_symbolK0, Complex.ofReal_re]
  rw [← h1]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, phs, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine le_trans ?_ (hC k)
  unfold mnorm
  exact (norm_le_pi_norm (fun j => (Kq.symbolK k - ((1 : ℝ) : ℂ) • symbolK0 k) i₁ j) i₂).trans
    (norm_le_pi_norm (fun i j => (Kq.symbolK k - ((1 : ℝ) : ℂ) • symbolK0 k) i j) i₁)

/-! ## The moments -/

/-- **`Σ_z K((0,i₁),(z,i₂)) = 0`.** -/
theorem ker_sum0 {Kq : Kern} (hM : Kq.HasMaxwell 1) (i₁ i₂ : Dir) : ∑' z : Pt ℤ, Kq (0, i₁) (z, i₂) = 0 := by
  obtain ⟨C, hC⟩ := ker_cubic hM i₁ i₂
  have h := hC 0
  have h1 : ∀ z, rk i₁ i₂ 0 z = 0 := fun z => by simp [rk]
  have h2 : kEuc 0 = 0 := by simp [kEuc]
  have h3 : Qs i₁ i₂ 0 = 0 := by simp [Qs]
  simp only [h1, h2, h3, Real.cos_zero, mul_one, sub_zero] at h
  exact abs_nonpos_iff.1 (by simpa using h)

/-- `sin(sy)/s → y`. -/
theorem tendsto_sin_div (y : ℝ) : Tendsto (fun s : ℝ => Real.sin (s * y) / s) (𝓝[≠] 0) (𝓝 y) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin (s * y)) y 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * y) y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const y
    simpa using h1.sin
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h
  refine h2.congr fun s => ?_
  simp [div_eq_inv_mul]

theorem cos_sub_one_div (s y : ℝ) : (Real.cos (s * y) - 1) / s ^ 2 = -2 * (Real.sin (s * (y / 2)) / s) ^ 2 := by
  have h : Real.cos (s * y) = 1 - 2 * Real.sin (s * (y / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (s * (y / 2))
    have h2 := Real.sin_sq_add_cos_sq (s * (y / 2))
    rw [show 2 * (s * (y / 2)) = s * y by ring] at h1
    linarith
  rw [h, div_pow]; ring

theorem tendsto_cos (y : ℝ) : Tendsto (fun s : ℝ => (Real.cos (s * y) - 1) / s ^ 2) (𝓝[≠] 0) (𝓝 (-(y ^ 2) / 2)) := by
  simp only [cos_sub_one_div]
  have h := ((tendsto_sin_div (y / 2)).pow 2).const_mul (-2)
  rwa [show -2 * (y / 2) ^ 2 = -(y ^ 2) / 2 by ring] at h

theorem abs_cos_div_le (s y : ℝ) : |(Real.cos (s * y) - 1) / s ^ 2| ≤ y ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [sq_nonneg]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s * y)
  have h2 := Real.cos_le_one (s * y)
  have hs2 : 0 < s ^ 2 := by positivity
  rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2, abs_of_nonpos (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg y)]

theorem tendsto_Qs (i₁ i₂ : Dir) (k : Dir → ℝ) : Tendsto (fun s : ℝ => Qs i₁ i₂ (s • k) / s ^ 2) (𝓝[≠] 0)
    (𝓝 ((∑ a, k a ^ 2) * (if i₁ = i₂ then 1 else 0) - k i₁ * k i₂)) := by
  have h1 : Tendsto (fun s : ℝ => ∑ a, 4 * (Real.sin (s * (k a / 2)) / s) ^ 2) (𝓝[≠] 0) (𝓝 (∑ a, 4 * (k a / 2) ^ 2)) :=
    tendsto_finsetSum _ fun a _ => ((tendsto_sin_div (k a / 2)).pow 2).const_mul 4
  have h2 := (h1.mul_const (if i₁ = i₂ then (1 : ℝ) else 0)).sub
    (((tendsto_sin_div (k i₁ / 2)).const_mul 4).mul (tendsto_sin_div (k i₂ / 2)))
  have e1 : (∑ a, 4 * (k a / 2) ^ 2) * (if i₁ = i₂ then (1 : ℝ) else 0) - 4 * (k i₁ / 2) * (k i₂ / 2) =
      (∑ a, k a ^ 2) * (if i₁ = i₂ then 1 else 0) - k i₁ * k i₂ := by
    have : ∀ a, 4 * (k a / 2) ^ 2 = k a ^ 2 := fun a => by ring
    simp only [this]; ring
  rw [e1] at h2
  refine h2.congr fun s => ?_
  have e2 : ∀ a, (s • k) a / 2 = s * (k a / 2) := fun a => by rw [Pi.smul_apply, smul_eq_mul]; ring
  unfold Qs
  simp only [e2, sub_div, div_pow]
  congr 1
  · rw [mul_div_right_comm, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  · ring

/-- **`Σ_z K((0,i₁),(z,i₂))(k·r)² = -2(|k|²δ - k_{i₁}k_{i₂})`.** -/
theorem ker_moment {Kq : Kern} {ν C₀ : ℝ} (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀) (hM : Kq.HasMaxwell 1)
    (i₁ i₂ : Dir) (k : Dir → ℝ) : ∑' z : Pt ℤ, Kq (0, i₁) (z, i₂) * rk i₁ i₂ k z ^ 2 =
      -2 * ((∑ a, k a ^ 2) * (if i₁ = i₂ then 1 else 0) - k i₁ * k i₂) := by
  obtain ⟨C, hC⟩ := ker_cubic hM i₁ i₂
  have hK := (hM.1 i₁ i₂).of_abs
  have hA : Tendsto (fun s : ℝ => ∑' z, Kq (0, i₁) (z, i₂) * ((Real.cos (s * rk i₁ i₂ k z) - 1) / s ^ 2)) (𝓝[≠] 0)
      (𝓝 (∑' z, Kq (0, i₁) (z, i₂) * (-(rk i₁ i₂ k z ^ 2) / 2))) := by
    refine tendsto_tsum_of_dominated_convergence ((ker_weight hν hw i₁ i₂).mul_left ((∑ a, |k a|) ^ 2))
      (fun z => (tendsto_cos _).const_mul _) (Eventually.of_forall fun s z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := (abs_cos_div_le s (rk i₁ i₂ k z)).trans_eq (sq_abs _).symm
    have h2 := h1.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_rk_le i₁ i₂ k z) 2)
    refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  have hD : Tendsto (fun s : ℝ => ∑' z, Kq (0, i₁) (z, i₂) * ((Real.cos (s * rk i₁ i₂ k z) - 1) / s ^ 2) -
      Qs i₁ i₂ (s • k) / s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => C * kEuc k ^ 3 * |s|) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => C * kEuc k ^ 3 * |s|) (𝓝 0) (𝓝 (C * kEuc k ^ 3 * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs2 : 0 < s ^ 2 := by have : s ≠ 0 := hs; positivity
    have hcos : Summable fun z : Pt ℤ => Kq (0, i₁) (z, i₂) * Real.cos (s * rk i₁ i₂ k z) := by
      refine Summable.of_norm_bounded (hM.1 i₁ i₂) fun z => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have e1 : ∑' z, Kq (0, i₁) (z, i₂) * ((Real.cos (s * rk i₁ i₂ k z) - 1) / s ^ 2) =
        (∑' z, Kq (0, i₁) (z, i₂) * Real.cos (rk i₁ i₂ (s • k) z)) / s ^ 2 := by
      have : ∀ z, Kq (0, i₁) (z, i₂) * ((Real.cos (s * rk i₁ i₂ k z) - 1) / s ^ 2) =
          (Kq (0, i₁) (z, i₂) * Real.cos (s * rk i₁ i₂ k z) - Kq (0, i₁) (z, i₂)) / s ^ 2 := fun z => by ring
      simp only [this, rk_smul]
      rw [tsum_div_const, hcos.tsum_sub hK, ker_sum0 hM, sub_zero]
    rw [e1, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    refine (hC (s • k)).trans (le_of_eq ?_)
    rw [Lib.Misc.kEuc_smul, ← sq_abs s]; ring
  have hlim := tendsto_nhds_unique (hA.sub (tendsto_Qs i₁ i₂ k)) hD
  have e2 : ∑' z, Kq (0, i₁) (z, i₂) * (-(rk i₁ i₂ k z ^ 2) / 2) =
      (-1 / 2) * ∑' z, Kq (0, i₁) (z, i₂) * rk i₁ i₂ k z ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun z => by ring
  rw [e2] at hlim
  linarith

end YMFlow.M3.Proofs.Vertex
