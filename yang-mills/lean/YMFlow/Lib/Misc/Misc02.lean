module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.Misc.Misc01

/-!
# YMFlow.Lib.Misc.Misc02

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.F2_3.L2`
- `YMFlow.M1.Proofs.F2_3.Model`
- `YMFlow.M1.Proofs.F2_6.Dyson`
- `YMFlow.M1.Proofs.F2_6.Frob`
- `YMFlow.M1.Proofs.Fluctuation.Sums`
- `YMFlow.M1.Proofs.Fluctuation.Tb`
- `YMFlow.M1.Proofs.GradInv`
- `YMFlow.M1.Proofs.Hinv.Group`
- `YMFlow.M1.Proofs.Interpolation.Psd`
- `YMFlow.M1.Proofs.Joint.Coord`
- `YMFlow.M1.Proofs.Joint.Glue`
- `YMFlow.M1.Proofs.LastStep`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem tendsto_integral_mul {f g : ℕ → Ω → ℝ} {f' g' : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hg : ∀ n, MemLp (g n) 2 P) (hf' : MemLp f' 2 P)
    (hg' : MemLp g' 2 P)
    (h1 : Tendsto (fun n => eLpNorm (fun ω => f n ω - f' ω) 2 P) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun ω => g n ω - g' ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, f n ω * g n ω ∂P) atTop (𝓝 (∫ ω, f' ω * g' ω ∂P)) := by
  have h := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_toLp hf hf' h1) (tendsto_toLp hg hg' h2)
  have e : ∀ {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P),
      inner ℝ (ha.toLp a) (hb.toLp b) = ∫ ω, a ω * b ω ∂P := by
    intro a b ha hb
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with ω h1 h2
    simp [h1, h2, mul_comm]
  simp_rw [e] at h
  exact h

theorem norm_exp_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

theorem integral_norm_le_eLpNorm {E : Type} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) (h : eLpNorm f 2 P ≠ ⊤) :
    ∫ ω, ‖f ω‖ ∂P ≤ (eLpNorm f 2 P).toReal := by
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono h (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hf)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Complex

theorem model_one (t R : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2 + Complex.I * (R : ℂ) * x)) =
      (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-(R ^ 2 / (4 * t) : ℝ)) := by
  have hb : (-(t : ℂ)).re < 0 := by simpa using ht
  have h := integral_cexp_quadratic hb (Complex.I * (R : ℂ)) 0
  simp only [add_zero, neg_neg] at h
  rw [h]
  congr 1
  · have := Complex.ofReal_cpow (x := Real.pi / t) (by positivity) (1 / 2)
    push_cast at this
    rw [Real.sqrt_eq_rpow, this]
  · congr 1
    push_cast
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    rw [Complex.I_sq]; ring

theorem model_two (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-t * x ^ 2)) = Real.sqrt Real.pi / (2 * t ^ (3 / 2 : ℝ)) := by
  have hu : ∀ x ∈ tsupport (fun x : ℝ => -(Real.exp (-t * x ^ 2)) / (2 * t)),
      HasDerivAt (fun x : ℝ => x) 1 x := fun x _ => hasDerivAt_id x
  have hv : ∀ x ∈ tsupport (fun x : ℝ => x),
      HasDerivAt (fun x : ℝ => -(Real.exp (-t * x ^ 2)) / (2 * t)) (x * Real.exp (-t * x ^ 2)) x := by
    intro x _
    have h : HasDerivAt (fun x : ℝ => -t * x ^ 2) (-t * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-t))
    refine HasDerivAt.congr_deriv (((h.exp).neg).div_const (2 * t)) ?_
    field_simp
  have i1 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-t * x ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq ht (s := 2) (by norm_num)
  have i0 : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2)) := integrable_exp_neg_mul_sq ht
  have i2 : Integrable (fun x : ℝ => x * (-(Real.exp (-t * x ^ 2)) / (2 * t))) := by
    have := (integrable_mul_exp_neg_mul_sq ht).div_const (2 * t)
    refine (this.neg).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]; ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (by simpa [Pi.mul_def] using (i1.congr (Filter.Eventually.of_forall fun x => by simp [sq, mul_assoc])))
    (by simpa [Pi.mul_def] using (i0.neg.div_const (2 * t)))
    (by simpa [Pi.mul_def] using i2)
  have e : ∫ x : ℝ, x ^ 2 * Real.exp (-t * x ^ 2) = ∫ x : ℝ, x * (x * Real.exp (-t * x ^ 2)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [sq, mul_assoc])
  rw [e, key]
  have h2 : (∫ x : ℝ, 1 * (-Real.exp (-t * x ^ 2) / (2 * t))) = -(Real.sqrt (Real.pi / t) / (2 * t)) := by
    simp only [one_mul]
    rw [integral_div, integral_neg, integral_gaussian, neg_div]
  rw [h2, neg_neg]
  have h32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [h32, Real.sqrt_div Real.pi_pos.le]
  have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace MeasureTheory Function
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- One convolution step: `m ↦ ∫_0^m f(m-u) Z e^{uX} du`. -/
def conv_F2_6 (X Z : 𝔸) (f : ℝ → 𝔸) (m : ℝ) : 𝔸 :=
  ∫ u in (0 : ℝ)..m, f (m - u) * Z * exp (u • X)

/-- The recursion for the `n`-fold Dyson integrals. -/
def Tn (X : 𝔸) : (n : ℕ) → (Fin n → 𝔸) → ℝ → 𝔸
  | 0, _, m => exp (m • X)
  | n + 1, Y, m => YMFlow.Lib.Misc.conv_F2_6 X (Y (Fin.last n)) (Tn X n (Fin.init Y)) m

theorem continuous_exp_smul (X : 𝔸) : Continuous fun u : ℝ => exp (u • X) :=
  exp_continuous.comp (continuous_id.smul continuous_const)

theorem conv_continuous (X Z : 𝔸) {f : ℝ → 𝔸} (hf : Continuous f) : Continuous (YMFlow.Lib.Misc.conv_F2_6 X Z f) := by
  unfold YMFlow.Lib.Misc.conv_F2_6
  have h : Continuous (Function.uncurry fun m u : ℝ => f (m - u) * Z * exp (u • X)) := by
    have := continuous_exp_smul X
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_id

theorem Tn_continuous (X : 𝔸) : ∀ (n : ℕ) (Y : Fin n → 𝔸), Continuous (Tn X n Y)
  | 0, _ => continuous_exp_smul X
  | n + 1, _ => conv_continuous X _ (Tn_continuous X n _)

theorem conv_integrand_continuous (X Z : 𝔸) {f : ℝ → 𝔸} (hf : Continuous f) (m : ℝ) :
    Continuous fun u : ℝ => f (m - u) * Z * exp (u • X) := by
  have := continuous_exp_smul X
  fun_prop

theorem conv_add_left (X Z : 𝔸) {f g : ℝ → 𝔸} (hf : Continuous f) (hg : Continuous g) :
    YMFlow.Lib.Misc.conv_F2_6 X Z (f + g) = YMFlow.Lib.Misc.conv_F2_6 X Z f + YMFlow.Lib.Misc.conv_F2_6 X Z g := by
  funext m
  simp only [YMFlow.Lib.Misc.conv_F2_6, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add
    ((conv_integrand_continuous X Z hf m).intervalIntegrable _ _)
    ((conv_integrand_continuous X Z hg m).intervalIntegrable _ _)

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem conv_smul_left (X Z : 𝔸) (c : ℝ) (f : ℝ → 𝔸) :
    YMFlow.Lib.Misc.conv_F2_6 X Z (c • f) = c • YMFlow.Lib.Misc.conv_F2_6 X Z f := by
  funext m
  simp only [YMFlow.Lib.Misc.conv_F2_6, Pi.smul_apply, smul_mul_assoc]
  exact intervalIntegral.integral_smul c _

theorem conv_add_mid (X Z W : 𝔸) {f : ℝ → 𝔸} (hf : Continuous f) :
    YMFlow.Lib.Misc.conv_F2_6 X (Z + W) f = YMFlow.Lib.Misc.conv_F2_6 X Z f + YMFlow.Lib.Misc.conv_F2_6 X W f := by
  funext m
  simp only [YMFlow.Lib.Misc.conv_F2_6, Pi.add_apply, mul_add, add_mul]
  exact intervalIntegral.integral_add
    ((conv_integrand_continuous X Z hf m).intervalIntegrable _ _)
    ((conv_integrand_continuous X W hf m).intervalIntegrable _ _)

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem conv_smul_mid (X Z : 𝔸) (c : ℝ) (f : ℝ → 𝔸) :
    YMFlow.Lib.Misc.conv_F2_6 X (c • Z) f = c • YMFlow.Lib.Misc.conv_F2_6 X Z f := by
  funext m
  simp only [YMFlow.Lib.Misc.conv_F2_6, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  exact intervalIntegral.integral_smul c _

theorem Tn_update_add (X : 𝔸) : ∀ (n : ℕ) (Y : Fin n → 𝔸) (i : Fin n) (x y : 𝔸),
    Tn X n (update Y i (x + y)) = Tn X n (update Y i x) + Tn X n (update Y i y)
  | 0, _, i, _, _ => i.elim0
  | n + 1, Y, i, x, y => by
    induction i using Fin.lastCases with
    | last =>
      simp only [Tn, Fin.init_update_last, update_self]
      exact conv_add_mid X x y (Tn_continuous X n _)
    | cast i =>
      have hl : ∀ v, update Y (Fin.castSucc i) v (Fin.last n) = Y (Fin.last n) := fun v =>
        update_of_ne (Fin.castSucc_lt_last i).ne' _ _
      simp only [Tn, Fin.init_update_castSucc, hl]
      rw [Tn_update_add X n _ i x y]
      exact conv_add_left X _ (Tn_continuous X n _) (Tn_continuous X n _)

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
theorem Tn_update_smul (X : 𝔸) : ∀ (n : ℕ) (Y : Fin n → 𝔸) (i : Fin n) (c : ℝ) (x : 𝔸),
    Tn X n (update Y i (c • x)) = c • Tn X n (update Y i x)
  | 0, _, i, _, _ => i.elim0
  | n + 1, Y, i, c, x => by
    induction i using Fin.lastCases with
    | last =>
      simp only [Tn, Fin.init_update_last, update_self]
      exact conv_smul_mid X x c _
    | cast i =>
      have hl : ∀ v, update Y (Fin.castSucc i) v (Fin.last n) = Y (Fin.last n) := fun v =>
        update_of_ne (Fin.castSucc_lt_last i).ne' _ _
      simp only [Tn, Fin.init_update_castSucc, hl]
      rw [Tn_update_smul X n _ i c x]
      exact conv_smul_left X _ c _

/-- `Tn` at a fixed time as a multilinear map. -/
def TnML (X : 𝔸) (n : ℕ) (m : ℝ) : MultilinearMap ℝ (fun _ : Fin n => 𝔸) 𝔸 where
  toFun Y := Tn X n Y m
  map_update_add' Y i x y := by
    have := congrFun (Tn_update_add X n Y i x y) m
    rw [Pi.add_apply] at this
    convert this
  map_update_smul' Y i c x := by
    have := congrFun (Tn_update_smul X n Y i c x) m
    rw [Pi.smul_apply] at this
    convert this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius
open scoped Matrix
variable {N : ℕ}

theorem frob_sq (A : Matrix (Fin N) (Fin N) ℂ) : ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  have h : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  generalize A j i = z
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem frob_mul_unitary_left {U : Matrix (Fin N) (Fin N) ℂ} (hU : star U * U = 1)
    (A : Matrix (Fin N) (Fin N) ℂ) : ‖U * A‖ = ‖A‖ := by
  have h : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frob_sq, frob_sq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ]
    have : Uᴴ * U = 1 := hU
    rw [this, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem frob_mul_unitary_right {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * star U = 1)
    (A : Matrix (Fin N) (Fin N) ℂ) : ‖A * U‖ = ‖A‖ := by
  have h : ‖A * U‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frob_sq, frob_sq, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
    have : U * Uᴴ = 1 := hU
    have h2 : A * U * (Uᴴ * Aᴴ) = A * Aᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, this, Matrix.one_mul]
    rw [h2, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem summable_uncurry_of_abs {β γ : Type} {f : β → γ → ℝ}
    (h1 : ∀ b, Summable fun c => |f b c|) (h2 : Summable fun b => ∑' c, |f b c|) :
    Summable (Function.uncurry f) := by
  have hn : Summable fun q : β × γ => |f q.1 q.2| :=
    (summable_prod_of_nonneg (f := fun q : β × γ => |f q.1 q.2|) fun _ => abs_nonneg _).2 ⟨h1, h2⟩
  exact Summable.of_norm (by simpa [Function.uncurry, Real.norm_eq_abs] using hn)

/-- Absolutely convergent double sums: summability of the slices and of the partial sums, and the
exchange of the order. -/
theorem tsum_comm_abs {β γ : Type} {f : β → γ → ℝ}
    (h1 : ∀ b, Summable fun c => |f b c|) (h2 : Summable fun b => ∑' c, |f b c|) :
    (∀ c, Summable fun b => f b c) ∧ Summable (fun b => ∑' c, f b c) ∧
      Summable (fun c => ∑' b, f b c) ∧ ∑' b, ∑' c, f b c = ∑' c, ∑' b, f b c := by
  have hu := summable_uncurry_of_abs h1 h2
  have hb : ∀ b, Summable (f b) := fun b => (h1 b).of_abs
  refine ⟨fun c => hu.prod_symm.prod_factor c, hu.prod, hu.prod_symm.prod, ?_⟩
  exact (hu.tsum_comm' hb fun c => hu.prod_symm.prod_factor c).symm

/-- Nonnegative double sums: if the column sums are summable, the row sums are and the order may
be exchanged. -/
theorem tsum_comm_nonneg {β γ : Type} {f : β → γ → ℝ} (h0 : ∀ b c, 0 ≤ f b c)
    (h1 : ∀ c, Summable fun b => f b c) (h2 : Summable fun c => ∑' b, f b c) :
    (∀ b, Summable (f b)) ∧ Summable (fun b => ∑' c, f b c) ∧
      ∑' b, ∑' c, f b c = ∑' c, ∑' b, f b c := by
  have h1' : ∀ c, Summable fun b => |f b c| := fun c => (h1 c).congr fun b => (abs_of_nonneg (h0 b c)).symm
  have h2' : Summable fun c => ∑' b, |f b c| :=
    h2.congr fun c => tsum_congr fun b => (abs_of_nonneg (h0 b c)).symm
  obtain ⟨hc, -, hs, he⟩ := tsum_comm_abs (f := fun c b => f b c) h1' h2'
  exact ⟨hc, hs, he.symm⟩

theorem sq_tsum_le {β : Type} {w a : β → ℝ} (hw : ∀ j, 0 ≤ w j) (hws : Summable w)
    (hwa : Summable fun j => w j * a j ^ 2) :
    Summable (fun j => w j * |a j|) ∧
      (∑' j, w j * |a j|) ^ 2 ≤ (∑' j, w j) * ∑' j, w j * a j ^ 2 := by
  have hs : Summable fun j => w j * |a j| := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j) (abs_nonneg _)) (fun j => ?_)
      ((hws.add hwa).div_const 2)
    have : |a j| ≤ (1 + a j ^ 2) / 2 := by nlinarith [sq_nonneg (|a j| - 1), sq_abs (a j)]
    calc w j * |a j| ≤ w j * ((1 + a j ^ 2) / 2) := mul_le_mul_of_nonneg_left this (hw j)
      _ = (w j + w j * a j ^ 2) / 2 := by ring
  refine ⟨hs, ?_⟩
  set W := ∑' j, w j
  set P := ∑' j, w j * |a j|
  set Q := ∑' j, w j * a j ^ 2
  have key : ∀ t : ℝ, 2 * t * P ≤ t ^ 2 * W + Q := by
    intro t
    have h : ∀ j, 2 * t * (w j * |a j|) ≤ t ^ 2 * w j + w j * a j ^ 2 := by
      intro j
      have := mul_nonneg (hw j) (sq_nonneg (t - |a j|))
      have e : w j * (t - |a j|) ^ 2 = t ^ 2 * w j + w j * a j ^ 2 - 2 * t * (w j * |a j|) := by
        rw [← sq_abs (a j)]; ring
      linarith
    have h2 := Summable.tsum_le_tsum h (hs.mul_left _) ((hws.mul_left _).add hwa)
    rw [tsum_mul_left, Summable.tsum_add (hws.mul_left _) hwa, tsum_mul_left] at h2
    exact h2
  have hW : 0 ≤ W := tsum_nonneg hw
  have hP : 0 ≤ P := tsum_nonneg fun j => mul_nonneg (hw j) (abs_nonneg _)
  rcases hW.lt_or_eq with hW' | hW'
  · have := key (P / W)
    have e : 2 * (P / W) * P = P ^ 2 / W * 2 := by ring
    have e2 : (P / W) ^ 2 * W = P ^ 2 / W := by field_simp
    rw [e, e2] at this
    have h3 : P ^ 2 / W ≤ Q := by linarith
    calc P ^ 2 = P ^ 2 / W * W := by field_simp
      _ ≤ Q * W := mul_le_mul_of_nonneg_right h3 hW
      _ = W * Q := by ring
  · have hQ : 0 ≤ Q := tsum_nonneg fun j => mul_nonneg (hw j) (sq_nonneg _)
    have := key 1
    have h4 : ∀ t : ℝ, 0 < t → 2 * P ≤ Q / t := by
      intro t ht
      have := key t
      rw [← hW', mul_zero, zero_add] at this
      rw [le_div_iff₀ ht]; linarith
    have hP0 : P = 0 := by
      by_contra hne
      have hPp : 0 < P := lt_of_le_of_ne hP (Ne.symm hne)
      have := h4 (Q / P + 1) (by positivity)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [div_mul_cancel₀ Q hPp.ne']
    rw [hP0, ← hW']; simp

/-- Bounded absolute row sums. -/
def RowB {β γ : Type} (X : β → γ → ℝ) (S : ℝ) : Prop :=
  ∀ i, Summable (fun j => |X i j|) ∧ ∑' j, |X i j| ≤ S

/-- The action `(XA)_i = Σ_j X(i,j) A_j`. -/
def kact {β γ : Type} (X : β → γ → ℝ) (A : γ → ℝ) (i : β) : ℝ := ∑' j, X i j * A j

/-- The transposed kernel. -/
def ktr {β γ : Type} (X : β → γ → ℝ) : γ → β → ℝ := fun j i => X i j

theorem summable_mul_of_bdd {β : Type} {x A : β → ℝ} (hx : Summable fun j => |x j|) {a : ℝ}
    (hA : ∀ j, |A j| ≤ a) : Summable (fun j => |x j * A j|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA j) (abs_nonneg _))
    (hx.mul_right a)

/-- A square summable function is bounded by the square root of its square sum. -/
theorem abs_le_of_sq_summable {β : Type} {A : β → ℝ} (hA : Summable fun j => A j ^ 2) (j : β) :
    A j ^ 2 ≤ ∑' j, A j ^ 2 :=
  hA.le_tsum j fun _ _ => sq_nonneg _

theorem coarseZ_add (b : ℕ) (y v : Pt ℤ) : coarseZ b (y + v) = coarseZ b y + coarseZ b v := by
  funext i; simp [coarseZ, mul_add]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open _root_.YMFlow
variable {N : ℕ}

/-- `(1+r)^m` is dominated by `exp(ν r)`. -/
theorem pow_le_exp (ν : ℝ) (hν : 0 < ν) (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ m ≤ (m.factorial * Real.exp ν / ν ^ m) * Real.exp (ν * r) := by
  have h := Real.pow_div_factorial_le_exp (ν * (1 + r)) (by positivity) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf, mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
variable {N : ℕ}

theorem rho_inv (v : SU N) : rho v⁻¹ = rho v := by
  unfold rho
  have : ((v⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (v : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [this, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped Matrix
variable {N : ℕ} {ε : ℝ}

theorem covMatT_posSemidef {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (h : (Matrix.of Γ : Matrix (Link (Torus L)) (Link (Torus L)) ℝ).PosSemidef) :
    (covMatT (N := N) Γ).PosSemidef := by
  classical
  have he : covMatT (N := N) Γ =
      Matrix.kroneckerMap (· * ·) (Matrix.of Γ) (1 : Matrix (LieIdx N) (LieIdx N) ℝ) := by
    ext ⟨i, a⟩ ⟨j, c⟩
    by_cases hac : a = c <;> simp [covMatT, Matrix.kroneckerMap, Matrix.one_apply, hac]
  rw [he]
  exact h.kronecker Matrix.PosSemidef.one

/-- `M^Λ` is positive definite (4.9(vi) for `K̃_m`, which is in the class by 6.1). -/
theorem stepMat_posDef {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K)
    (hKF : KForm.Stmt N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef := by
  obtain ⟨η₀, ν₀, hη, hη1, hν, hall⟩ := hKF
  obtain ⟨c, C, hc, hbody⟩ := hFl η₀ ν₀ hη hη1 hν
  have hcls := (hall F m hm1.prev).1
  exact (hbody _ hcls).2.2.2.2.2 (F.side (m + 1)) (F.side m) (F.side_succ hm1) |>.1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem measurable_chainBase : ∀ j, Measurable (F.chainBase j)
  | 0 => measurable_id
  | j + 1 => (measurable_chainBase j).comp measurable_fst

theorem measurable_levelVars : ∀ (j : ℕ) (i : Fin j), Measurable (F.levelVars j i)
  | 0, i => i.elim0
  | j + 1, i => by
      induction i using Fin.lastCases with
      | last =>
        have e : F.levelVars (j + 1) (Fin.last j) = fun x => x.2 := by
          funext x; simp [Flow.levelVars]
        rw [e]; exact measurable_snd
      | cast i' =>
        have e : F.levelVars (j + 1) i'.castSucc = fun x => F.levelVars j i' x.1 := by
          funext x; simp [Flow.levelVars]
        rw [e]; exact (measurable_levelVars j i').comp measurable_fst

/-- The index of a coordinate of the first `j` levels, as one of the first `j + 1` levels. -/
def oldIdx {j : ℕ} : F.ChainIdx j → F.ChainIdx (j + 1)
  | none => none
  | some ⟨i, c⟩ => some ⟨i.castSucc, c⟩

/-- The index of a coordinate of the level `j + 1`. -/
def newIdx (j : ℕ) (c : Link (Torus (F.side (j + 1))) ⊕ Site (F.side (j + 1))) :
    F.ChainIdx (j + 1) :=
  some ⟨Fin.last j, c⟩

/-- All the indices of the first `j + 1` levels. -/
def glueIdx (j : ℕ) : F.ChainIdx j ⊕ (Link (Torus (F.side (j + 1))) ⊕ Site (F.side (j + 1))) →
    F.ChainIdx (j + 1)
  | Sum.inl k => oldIdx F k
  | Sum.inr c => newIdx F j c

theorem glueIdx_surjective (j : ℕ) : Function.Surjective (glueIdx F j) := by
  rintro (_ | ⟨i, c⟩)
  · exact ⟨Sum.inl none, rfl⟩
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · exact ⟨Sum.inl (some ⟨i', c⟩), rfl⟩
    · exact ⟨Sum.inr c, rfl⟩

theorem chainCoord_succ_none (j : ℕ) :
    F.chainCoord (j + 1) none = F.chainCoord j none ∘ Prod.fst := rfl

theorem chainCoord_succ_cast_inl (j : ℕ) (i : Fin j) (e : Link (Torus (F.side (i.1 + 1)))) :
    F.chainCoord (j + 1) (some ⟨i.castSucc, Sum.inl e⟩) =
      F.chainCoord j (some ⟨i, Sum.inl e⟩) ∘ Prod.fst := by
  funext x; simp [Flow.chainCoord, Flow.levelVars]

theorem chainCoord_succ_cast_inr (j : ℕ) (i : Fin j) (z : Site (F.side (i.1 + 1))) :
    F.chainCoord (j + 1) (some ⟨i.castSucc, Sum.inr z⟩) =
      F.chainCoord j (some ⟨i, Sum.inr z⟩) ∘ Prod.fst := by
  funext x; simp [Flow.chainCoord, Flow.levelVars]

theorem chainCoord_succ_last_inl (j : ℕ) (e : Link (Torus (F.side (j + 1)))) :
    F.chainCoord (j + 1) (some ⟨Fin.last j, Sum.inl e⟩) = fun x => x.2.1 e := by
  funext x; simp [Flow.chainCoord, Flow.levelVars]

theorem chainCoord_succ_last_inr (j : ℕ) (z : Site (F.side (j + 1))) :
    F.chainCoord (j + 1) (some ⟨Fin.last j, Sum.inr z⟩) = fun x => x.2.2 z := by
  funext x; simp [Flow.chainCoord, Flow.levelVars]

theorem measurable_chainCoord (j : ℕ) (k : F.ChainIdx j) : Measurable (F.chainCoord j k) := by
  rcases k with _ | ⟨i, c | c⟩
  · exact measurable_chainBase F j
  · exact (measurable_pi_apply c).comp ((measurable_fst).comp (measurable_levelVars F j i))
  · exact (measurable_pi_apply c).comp ((measurable_snd).comp (measurable_levelVars F j i))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Gluing independent families on a product space: if `m₁` is independent under `P₁` and `m₂` under
`P₂`, then the families pulled back along the projections are independent under `P₁ ⊗ P₂`. -/
theorem iIndep_glue {Ω₁ Ω₂ ι₁ ι₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {m₁ : ι₁ → MeasurableSpace Ω₁} {m₂ : ι₂ → MeasurableSpace Ω₂}
    (h₁ : iIndep m₁ P₁) (h₂ : iIndep m₂ P₂) :
    iIndep (Sum.elim (fun i => (m₁ i).comap (Prod.fst : Ω₁ × Ω₂ → Ω₁))
      (fun k => (m₂ k).comap (Prod.snd : Ω₁ × Ω₂ → Ω₂))) (P₁.prod P₂) := by
  classical
  rw [iIndep_iff] at h₁ h₂ ⊢
  intro S f hf
  have hA : ∀ i : ι₁, ∃ A : Set Ω₁, Sum.inl i ∈ S →
      MeasurableSet[m₁ i] A ∧ Prod.fst ⁻¹' A = f (Sum.inl i) := by
    intro i
    by_cases hi : Sum.inl i ∈ S
    · obtain ⟨A, hA, hAf⟩ := hf _ hi
      exact ⟨A, fun _ => ⟨hA, hAf⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  have hB : ∀ k : ι₂, ∃ B : Set Ω₂, Sum.inr k ∈ S →
      MeasurableSet[m₂ k] B ∧ Prod.snd ⁻¹' B = f (Sum.inr k) := by
    intro k
    by_cases hk : Sum.inr k ∈ S
    · obtain ⟨B, hB, hBf⟩ := hf _ hk
      exact ⟨B, fun _ => ⟨hB, hBf⟩⟩
    · exact ⟨∅, fun h => absurd h hk⟩
  choose A hA using hA
  choose B hB using hB
  have e1 : ⋂ i ∈ S, f i = (Prod.fst ⁻¹' ⋂ i ∈ S.toLeft, A i) ∩
      (Prod.snd ⁻¹' ⋂ k ∈ S.toRight, B k) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_toLeft,
      Finset.mem_toRight]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun k hk => ?_⟩
      · have := h _ hi
        rw [← (hA i hi).2] at this
        exact this
      · have := h _ hk
        rw [← (hB k hk).2] at this
        exact this
    · rintro ⟨h1, h2⟩ i hi
      rcases i with i | k
      · rw [← (hA i hi).2]; exact h1 i hi
      · rw [← (hB k hi).2]; exact h2 k hi
  have e2 : ∀ i ∈ S.toLeft, (P₁.prod P₂) (f (Sum.inl i)) = P₁ (A i) := by
    intro i hi
    rw [Finset.mem_toLeft] at hi
    rw [← (hA i hi).2, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have e3 : ∀ k ∈ S.toRight, (P₁.prod P₂) (f (Sum.inr k)) = P₂ (B k) := by
    intro k hk
    rw [Finset.mem_toRight] at hk
    rw [← (hB k hk).2, ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
  rw [e1, ← Set.prod_eq, Measure.prod_prod,
    h₁ S.toLeft (fun i hi => (hA i (Finset.mem_toLeft.mp hi)).1),
    h₂ S.toRight (fun k hk => (hB k (Finset.mem_toRight.mp hk)).1),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => (e2 i hi).symm
  · exact Finset.prod_congr rfl fun k hk => (e3 k hk).symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}

theorem cs_sq (A : Set (Field ℤ (SU N) → ℝ))
    (Q : (Field ℤ (SU N) → ℝ) → (Field ℤ (SU N) → ℝ) → ℝ)
    (hadd : ∀ F ∈ A, ∀ F' ∈ A, ∀ G ∈ A, Q (F + F') G = Q F G + Q F' G)
    (hsm : ∀ F ∈ A, ∀ G ∈ A, ∀ c : ℝ, Q (c • F) G = c * Q F G)
    (hsy : ∀ F ∈ A, ∀ G ∈ A, Q F G = Q G F)
    (hpos : ∀ F ∈ A, 0 ≤ Q F F)
    (hA_add : ∀ F ∈ A, ∀ G ∈ A, F + G ∈ A) (hA_sm : ∀ F ∈ A, ∀ c : ℝ, c • F ∈ A)
    {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ A) (hG : G ∈ A) :
    Q F G ^ 2 ≤ Q F F * Q G G := by
  have key : ∀ t : ℝ, 0 ≤ Q F F * (t * t) + (2 * Q F G) * t + Q G G := by
    intro t
    have hs := hA_sm F hF t
    have hsum := hA_add _ hs G hG
    have h1 := hpos _ hsum
    rw [hadd _ hs G hG _ hsum, hsm F hF _ hsum t, hsy F hF _ hsum, hadd _ hs G hG F hF,
      hsm F hF F hF t, hsy G hG _ hsum, hadd _ hs G hG G hG, hsm F hF G hG t,
      hsy G hG F hF] at h1
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

theorem mem_add {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N)
    (hG : G ∈ positiveAlgebra N) : F + G ∈ positiveAlgebra N := by
  obtain ⟨hFc, hFg, Y, hY, hFd⟩ := hF
  obtain ⟨hGc, hGg, Y', hY', hGd⟩ := hG
  classical
  refine ⟨hFc.add hGc, fun g U => by simp [hFg g U, hGg g U], Y ∪ Y', ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hY e h
    · exact hY' e h
  · intro U U' h
    simp only [Pi.add_apply]
    rw [hFd U U' fun e he => h e (by simp [he]), hGd U U' fun e he => h e (by simp [he])]

theorem mem_smul {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) (c : ℝ) :
    c • F ∈ positiveAlgebra N := by
  obtain ⟨hFc, hFg, Y, hY, hFd⟩ := hF
  refine ⟨hFc.const_smul c, fun g U => by simp [hFg g U], Y, hY, ?_⟩
  intro U U' h
  simp only [Pi.smul_apply, hFd U U' h]

theorem translate_translate {G : Type} (a b : Pt ℤ) (U : Link ℤ → G) :
    translate a (translate b U) = translate (a + b) U := by
  funext e
  simp only [translate, add_assoc]

theorem continuous_translate (v : Pt ℤ) :
    Continuous fun U : Field ℤ (SU N) => translate v U :=
  continuous_pi fun _ => continuous_apply _

theorem translate_gaugeAct (g : Gauge ℤ N) (v : Pt ℤ) (U : Field ℤ (SU N)) :
    translate v (gaugeAct g U) = gaugeAct (fun x => g (x + v)) (translate v U) := by
  funext e
  simp only [translate, gaugeAct, Link.tgt, add_right_comm]

theorem mem_translate' {F : Field ℤ (SU N) → ℝ} (hFc : Continuous F) (hFg : GaugeInv F)
    {Y : Finset (Link ℤ)} (hFd : DependsOn F (Y : Set (Link ℤ))) (v : Pt ℤ)
    (hv : ∀ e ∈ Y, 0 ≤ e.1 3 + v 3) : (fun U => F (translate v U)) ∈ positiveAlgebra N := by
  classical
  refine ⟨hFc.comp (continuous_translate v), fun g U => ?_,
    Y.image fun e => (e.1 + v, e.2), ?_, ?_⟩
  · simp only [translate_gaugeAct]
    exact hFg _ _
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have := hv e' he'
    simpa using this
  · intro U U' h
    apply hFd
    intro e he
    exact h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun e : Link ℤ => (e.1 + v, e.2)) he))

theorem mem_translate {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) (v : Pt ℤ)
    (hv : 0 ≤ v 3) : (fun U => F (translate v U)) ∈ positiveAlgebra N := by
  obtain ⟨hFc, hFg, Y, hY, hFd⟩ := hF
  exact mem_translate' hFc hFg hFd v fun e he => by have := hY e he; omega

/-- The reflection of a point. -/
def refl (x : Pt ℤ) : Pt ℤ := fun k => if k = 3 then -x k else x k

theorem refl_refl (x : Pt ℤ) : refl (refl x) = x := by
  funext k
  by_cases hk : k = 3 <;> simp [refl, hk]

theorem refl_add (x y : Pt ℤ) : refl (x + y) = refl x + refl y := by
  funext k
  by_cases hk : k = 3 <;> simp [refl, hk]
  ring

theorem refl_sub (x y : Pt ℤ) : refl (x - y) = refl x - refl y := by
  funext k
  by_cases hk : k = 3 <;> simp [refl, hk]
  ring

theorem refl_unit3 : refl (YMFlow.unit 3 : Pt ℤ) = -YMFlow.unit 3 := by
  funext k
  by_cases hk : k = 3 <;> simp [refl, hk, YMFlow.unit]

theorem refl_unit_ne {j : Dir} (hj : j ≠ 3) : refl (YMFlow.unit j : Pt ℤ) = YMFlow.unit j := by
  funext k
  by_cases hk : k = 3
  · subst hk
    simp [refl, YMFlow.unit, hj.symm]
  · simp [refl, hk]

theorem apply_reflect4 (x : Pt ℤ) : reflect4.apply x = refl x := by
  funext k
  by_cases hk : k = 3 <;> simp [reflect4, Sym.apply, Sym.sgn, refl, hk] <;> rfl

theorem reflect4_perm (j : Dir) : reflect4.perm j = j := rfl

theorem reflect4_flip (j : Dir) : reflect4.flip j = decide (j = 3) := rfl

theorem applyLink_of_ne {e : Link ℤ} (he : e.2 ≠ 3) :
    reflect4.applyLink e = ((refl e.1, e.2), true) := by
  simp only [Sym.applyLink, reflect4_perm, reflect4_flip, apply_reflect4, he, decide_false]
  rfl

theorem applyLink_of_eq {e : Link ℤ} (he : e.2 = 3) :
    reflect4.applyLink e = ((refl e.1 - YMFlow.unit 3, 3), false) := by
  simp only [Sym.applyLink, reflect4_perm, reflect4_flip, apply_reflect4, he, decide_true]
  rfl

theorem pull_of_ne {W : Field ℤ (SU N)} {e : Link ℤ} (he : e.2 ≠ 3) :
    reflect4.pull W e = W (refl e.1, e.2) := by
  simp [Sym.pull, applyLink_of_ne he]

theorem pull_of_eq {W : Field ℤ (SU N)} {e : Link ℤ} (he : e.2 = 3) :
    reflect4.pull W e = (W (refl e.1 - YMFlow.unit 3, 3))⁻¹ := by
  simp [Sym.pull, applyLink_of_eq he]

theorem pull_translate_pull (y : Pt ℤ) (U : Field ℤ (SU N)) :
    reflect4.pull (translate y (reflect4.pull U)) = translate (refl y) U := by
  funext ⟨x, j⟩
  by_cases hj : j = 3
  · subst hj
    simp only [pull_of_eq (e := (x, (3 : Dir))) rfl, translate]
    rw [pull_of_eq (e := (refl x - YMFlow.unit 3 + y, (3 : Dir))) rfl, inv_inv]
    congr 2
    rw [refl_add, refl_sub, refl_refl, refl_unit3]
    abel
  · simp only [pull_of_ne (e := (x, j)) hj, translate]
    rw [pull_of_ne (e := (refl x + y, j)) hj, refl_add, refl_refl]

theorem continuous_pull : Continuous fun U : Field ℤ (SU N) => reflect4.pull U := by
  refine continuous_pi fun e => ?_
  by_cases he : e.2 = 3
  · simp only [pull_of_eq he]
    exact (continuous_apply _).inv
  · simp only [pull_of_ne he]
    exact continuous_apply _

theorem pull_gaugeAct (g : Gauge ℤ N) (W : Field ℤ (SU N)) :
    reflect4.pull (gaugeAct g W) = gaugeAct (fun x => g (refl x)) (reflect4.pull W) := by
  funext ⟨x, j⟩
  by_cases hj : j = 3
  · subst hj
    simp only [pull_of_eq (e := (x, (3 : Dir))) rfl, gaugeAct, Link.tgt, mul_inv_rev, inv_inv,
      refl_add, refl_unit3, mul_assoc]
    simp [sub_eq_add_neg]
  · simp only [pull_of_ne (e := (x, j)) hj, gaugeAct, Link.tgt, refl_add, refl_unit_ne hj]

theorem tgt_applyLink (e : Link ℤ) : (reflect4.applyLink e).1.1 3 = -e.tgt 3 := by
  by_cases he : e.2 = 3
  · simp [applyLink_of_eq he, refl, Link.tgt, YMFlow.unit, he]
    ring
  · simp [applyLink_of_ne he, refl, Link.tgt, YMFlow.unit, he]

theorem mem_reflTranslate {H : Field ℤ (SU N) → ℝ} (hc : Continuous H) (hg : GaugeInv H)
    {Y : Finset (Link ℤ)} (hd : DependsOn H (Y : Set (Link ℤ))) (y : Pt ℤ)
    (hY : ∀ e ∈ Y, e.tgt 3 ≤ y 3) :
    (fun U => H (reflect4.pull (translate y U))) ∈ positiveAlgebra N := by
  classical
  refine ⟨hc.comp (continuous_pull.comp (continuous_translate y)), fun g U => ?_,
    Y.image fun e => ((reflect4.applyLink e).1.1 + y, (reflect4.applyLink e).1.2), ?_, ?_⟩
  · simp only [translate_gaugeAct, pull_gaugeAct]
    exact hg _ _
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have := hY e' he'
    have h2 := tgt_applyLink e'
    simp only [Pi.add_apply]
    omega
  · intro U U' h
    apply hd
    intro e he
    have hm := h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem
      (fun e : Link ℤ => ((reflect4.applyLink e).1.1 + y, (reflect4.applyLink e).1.2)) he))
    simp only [Sym.pull, translate]
    rw [hm]

theorem isLocal_mul {f g : Field ℤ (SU N) → ℝ} (hf : IsLocalObservable f)
    (hg : IsLocalObservable g) : IsLocalObservable fun U => f U * g U := by
  classical
  obtain ⟨hfc, Y, hY⟩ := hf
  obtain ⟨hgc, Y', hY'⟩ := hg
  refine ⟨hfc.mul hgc, Y ∪ Y', fun U U' h => ?_⟩
  show f U * g U = f U' * g U'
  rw [hY U U' fun e he => h e (by simp [he]), hY' U U' fun e he => h e (by simp [he])]

theorem isLocal_translate {f : Field ℤ (SU N) → ℝ} (hf : IsLocalObservable f) (v : Pt ℤ) :
    IsLocalObservable fun U => f (translate v U) := by
  classical
  obtain ⟨hfc, Y, hY⟩ := hf
  refine ⟨hfc.comp (continuous_translate v), Y.image fun e => (e.1 + v, e.2), fun U U' h => ?_⟩
  apply hY
  intro e he
  exact h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun e : Link ℤ => (e.1 + v, e.2)) he))

theorem isLocal_pull {f : Field ℤ (SU N) → ℝ} (hf : IsLocalObservable f) :
    IsLocalObservable fun U => f (reflect4.pull U) := by
  classical
  obtain ⟨hfc, Y, hY⟩ := hf
  refine ⟨hfc.comp continuous_pull, Y.image fun e => (reflect4.applyLink e).1, fun U U' h => ?_⟩
  apply hY
  intro e he
  have hm := h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem
      (fun e : Link ℤ => (reflect4.applyLink e).1) he))
  simp only [Sym.pull, hm]

theorem isLocal_of_mem {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    IsLocalObservable F := ⟨hF.1, hF.2.2.choose, hF.2.2.choose_spec.2⟩

theorem mem_theta {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    Murp.theta F ∈ positiveAlgebra N :=
  mem_translate hF (YMFlow.unit 3) (by simp [YMFlow.unit])

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {μ : ProbabilityMeasure (Field ℤ (SU N))}

theorem integral_theta (hP : Murp.Props μ) {F : Field ℤ (SU N) → ℝ}
    (hF : F ∈ positiveAlgebra N) :
    ∫ U, Murp.theta F U ∂(μ : Measure (Field ℤ (SU N))) =
      ∫ U, F U ∂(μ : Measure (Field ℤ (SU N))) :=
  (hP.1 F (isLocal_of_mem hF) (YMFlow.unit 3)).1

theorem cs_B (hP : Murp.Props μ) {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N)
    (hG : G ∈ positiveAlgebra N) : Murp.B μ F G ^ 2 ≤ Murp.B μ F F * Murp.B μ G G :=
  cs_sq _ (Murp.B μ) (fun F hF F' hF' G hG => (hP.2.2.1 F hF F' hF' G hG 0).1)
    (fun F hF G hG c => (hP.2.2.1 F hF F hF G hG c).2.1)
    (fun F hF G hG => (hP.2.1 F hF G hG).1) (fun F hF => (hP.2.2.2 F hF).1)
    (fun _ hF _ hG => mem_add hF hG) (fun _ hF c => mem_smul hF c) hF hG

theorem cs_B1 (hP : Murp.Props μ) {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N)
    (hG : G ∈ positiveAlgebra N) : Murp.B1 μ F G ^ 2 ≤ Murp.B1 μ F F * Murp.B1 μ G G :=
  cs_sq _ (Murp.B1 μ) (fun F hF F' hF' G hG => (hP.2.2.1 F hF F' hF' G hG 0).2.2.1)
    (fun F hF G hG c => (hP.2.2.1 F hF F hF G hG c).2.2.2)
    (fun F hF G hG => (hP.2.1 F hF G hG).2.1) (fun F hF => (hP.2.2.2 F hF).2)
    (fun _ hF _ hG => mem_add hF hG) (fun _ hF c => mem_smul hF c) hF hG

/-- Step 1 of the note. -/
theorem step1 (hP : Murp.Props μ) {a : ℝ}
    (hno : ¬ ∃ Ψ ∈ positiveAlgebra N, ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0 ∧
      0 < reflectionForm μ Ψ ∧ a * reflectionForm μ Ψ < transferForm μ Ψ)
    {K : Field ℤ (SU N) → ℝ} (hK : K ∈ positiveAlgebra N)
    (hc : ∫ U, K U ∂(μ : Measure (Field ℤ (SU N))) = 0) :
    Murp.B1 μ K K ≤ max a 0 * Murp.B μ K K := by
  rcases (hP.2.2.2 K hK).1.lt_or_eq with hpos | h0
  · have : ¬ a * Murp.B μ K K < Murp.B1 μ K K := fun h => hno ⟨K, hK, hc, hpos, h⟩
    have h2 : a * Murp.B μ K K ≤ max a 0 * Murp.B μ K K :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
    linarith
  · have h1 := cs_B hP (mem_theta hK) hK
    rw [← h0, mul_zero] at h1
    have h3 : Murp.B1 μ K K = Murp.B μ (Murp.theta K) K := (hP.2.1 K hK K hK).2.2.1
    have h4 : Murp.B μ (Murp.theta K) K = 0 := by nlinarith [sq_nonneg (Murp.B μ (Murp.theta K) K)]
    rw [h3, h4, ← h0]
    simp

/-- Step 2 of the note, one step. -/
theorem step2 (hP : Murp.Props μ) {r : ℝ} (hr0 : 0 ≤ r)
    (h1 : ∀ K ∈ positiveAlgebra N, ∫ U, K U ∂(μ : Measure (Field ℤ (SU N))) = 0 →
      Murp.B1 μ K K ≤ r * Murp.B μ K K)
    {K : Field ℤ (SU N) → ℝ} (hK : K ∈ positiveAlgebra N)
    (hc : ∫ U, K U ∂(μ : Measure (Field ℤ (SU N))) = 0) :
    Murp.B μ (Murp.theta K) (Murp.theta K) ≤ r ^ 2 * Murp.B μ K K := by
  have hθ := mem_theta hK
  have hθc : ∫ U, Murp.theta K U ∂(μ : Measure (Field ℤ (SU N))) = 0 := by
    rw [integral_theta hP hK, hc]
  have heq : Murp.B1 μ K (Murp.theta K) = Murp.B μ (Murp.theta K) (Murp.theta K) :=
    (hP.2.1 K hK _ hθ).2.2.1
  have hcs := cs_B1 hP hK hθ
  have hT1 := h1 K hK hc
  have hT2 := h1 _ hθ hθc
  have hd : 0 ≤ Murp.B μ K K := (hP.2.2.2 K hK).1
  have hd' : 0 ≤ Murp.B μ (Murp.theta K) (Murp.theta K) := (hP.2.2.2 _ hθ).1
  have hT1' : 0 ≤ Murp.B1 μ K K := (hP.2.2.2 K hK).2
  have hT2' : 0 ≤ Murp.B1 μ (Murp.theta K) (Murp.theta K) := (hP.2.2.2 _ hθ).2
  rw [heq] at hcs
  have hsq : Murp.B μ (Murp.theta K) (Murp.theta K) ^ 2 ≤
      (r * Murp.B μ K K) * (r * Murp.B μ (Murp.theta K) (Murp.theta K)) :=
    hcs.trans (mul_le_mul hT1 hT2 hT2' (by positivity))
  rcases hd'.lt_or_eq with hpos | h0
  · have : Murp.B μ (Murp.theta K) (Murp.theta K) * Murp.B μ (Murp.theta K) (Murp.theta K) ≤
        (r ^ 2 * Murp.B μ K K) * Murp.B μ (Murp.theta K) (Murp.theta K) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← h0]
    positivity

theorem iter_translate (F : Field ℤ (SU N) → ℝ) (j : ℕ) :
    Murp.theta^[j] F = fun U => F (translate (Pi.single 3 (j : ℤ)) U) := by
  induction j with
  | zero =>
    funext U
    have : translate (Pi.single 3 ((0 : ℕ) : ℤ)) U = U := by
      funext e
      simp [translate]
    show F U = F (translate _ U)
    rw [this]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext U
    simp only [Murp.theta, translate_translate]
    congr 1
    congr 1
    have : (YMFlow.unit 3 : Pt ℤ) = Pi.single 3 1 := rfl
    rw [this, ← Pi.single_add]
    push_cast
    rfl

end YMFlow.Lib.Misc
