module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.Foundations.SmoothNoise.Jets
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# The kernels of the smooth noise in `L²(du ν(dp); ℂ)`

For a word `α` in the three coordinates, `r ∈ ℝ` and `z ∈ ℝ³` the kernel is
`κ_α(r,z)(u,p) = 1_{u>r} √w_u(p) ∏_{i∈α}(i p_i) e^{i⟨p,z⟩}` for `a ≤ u ≤ b`. The kernels with `α = ∅` have the scalar products
`spectralNoiseCov`; the kernels are of the order ½ in `r`, and `κ_{iα}` is the derivative of `κ_α` in the direction `e_i`.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology ComplexConjugate

namespace Phi44Eps.Proofs.SmoothNoise

/-- The measure `du ν(dp)` on `[a,b] × ℝ³`. -/
@[expose] public noncomputable def slab (a b : ℝ) (ν : Measure Space) : Measure (ℝ × Space) :=
  (volume.restrict (Icc a b)).prod ν

/-- The hypotheses on the spectral densities. -/
public structure IsDensity (K : ℕ → ℝ) (a b : ℝ) (ν : Measure Space) (w : ℝ → Space → ℝ) : Prop where
  measurable : Measurable (Function.uncurry w)
  nonneg : ∀ u p, 0 ≤ w u p
  moment : ∀ u ∈ Icc a b, ∀ k : ℕ, Integrable (fun p => (1 + ‖p‖) ^ k * w u p) ν ∧ ∫ p, (1 + ‖p‖) ^ k * w u p ∂ν ≤ K k

/-- The factor `∏_{i∈α}(i p_i)`. -/
private noncomputable def symbol : List (Fin 3) → Space → ℂ
  | [], _ => 1
  | i :: α, p => (p i * Complex.I) * symbol α p

private theorem measurable_coord (i : Fin 3) : Measurable fun p : Space => p i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private theorem measurable_symbol (α : List (Fin 3)) : Measurable (symbol α) := by
  induction α with
  | nil => exact measurable_const
  | cons i α ih => exact ((Complex.measurable_ofReal.comp (measurable_coord i)).mul_const _).mul ih

private theorem abs_coord_le (p : Space) (i : Fin 3) : |p i| ≤ 1 + ‖p‖ :=
  (PiLp.norm_apply_le p i).trans (by linarith)

private theorem norm_symbol_le (α : List (Fin 3)) (p : Space) : ‖symbol α p‖ ≤ (1 + ‖p‖) ^ α.length := by
  induction α with
  | nil => simp [symbol]
  | cons i α ih =>
    rw [symbol, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, List.length_cons, pow_succ']
    exact mul_le_mul (abs_coord_le p i) ih (norm_nonneg _) (by positivity)

/-- The amplitude `√w_u(p) ∏(i p_i)`, without the factor in `r` and `z`. -/
private noncomputable def amplitude (w : ℝ → Space → ℝ) (α : List (Fin 3)) (x : ℝ × Space) : ℂ :=
  (Real.sqrt (w x.1 x.2) : ℂ) * symbol α x.2

private noncomputable def wave (z p : Space) : ℂ := Complex.exp ((⟪p, z⟫_ℝ : ℝ) * Complex.I)

private theorem norm_wave (z p : Space) : ‖wave z p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The kernel as a function. -/
private noncomputable def kernelFun (w : ℝ → Space → ℝ) (α : List (Fin 3)) (r : ℝ) (z : Space) (x : ℝ × Space) : ℂ :=
  (Ioi r).indicator (fun _ => amplitude w α x * wave z x.2) x.1

section L2

variable {K : ℕ → ℝ} {a b : ℝ} {ν : Measure Space} [SigmaFinite ν] {w : ℝ → Space → ℝ}

/-- The basic estimate in `L²`: a function bounded by `c √w (1+|p|)^n`, and zero unless `u ∈ (s,t]`. -/
private theorem norm_sq_le (hw : IsDensity K a b ν w) {n : ℕ} {c s t : ℝ} (hst : s ≤ t)
    {f : ℝ × Space → ℂ} (hf : Measurable f)
    (hb : ∀ x, x.1 ∈ Icc a b → ‖f x‖ ≤ (Ioc s t).indicator (fun u => c * (Real.sqrt (w u x.2) * (1 + ‖x.2‖) ^ n)) x.1) :
    ∃ h : MemLp f 2 (slab a b ν), ‖h.toLp f‖ ^ 2 ≤ c ^ 2 * ((t - s) * max (K (2 * n)) 0) := by
  have hsq (x : ℝ × Space) (hx : x.1 ∈ Icc a b) :
      ‖f x‖ ^ 2 ≤ (Ioc s t).indicator (fun u => c ^ 2 * ((1 + ‖x.2‖) ^ (2 * n) * w u x.2)) x.1 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
    by_cases hm : x.1 ∈ Ioc s t
    · rw [indicator_of_mem hm] at h ⊢
      refine h.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (hw.nonneg _ _), ← pow_mul, mul_comm n 2, mul_comm (w _ _)]
    · rw [indicator_of_notMem hm] at h ⊢
      simpa using h
  have hmeas2 : Measurable fun x => ‖f x‖ ^ 2 := hf.norm.pow_const 2
  have hslice (u : ℝ) (hu : u ∈ Icc a b) : Integrable (fun p => ‖f (u, p)‖ ^ 2) ν ∧
      ∫ p, ‖f (u, p)‖ ^ 2 ∂ν ≤ (Ioc s t).indicator (fun _ => c ^ 2 * max (K (2 * n)) 0) u := by
    obtain ⟨hi, hK⟩ := hw.moment u hu (2 * n)
    have hj : Integrable (fun p => (Ioc s t).indicator (fun u => c ^ 2 * ((1 + ‖p‖) ^ (2 * n) * w u p)) u) ν := by
      by_cases hm : u ∈ Ioc s t
      · simpa only [indicator_of_mem hm] using hi.const_mul (c ^ 2)
      · simp only [indicator_of_notMem hm]; exact integrable_zero _ _ _
    refine ⟨hj.mono' (hmeas2.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_), ?_⟩
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hsq (u, p) hu
    · refine (integral_mono_of_nonneg (Eventually.of_forall fun p => by positivity) hj
        (Eventually.of_forall fun p => hsq (u, p) hu)).trans ?_
      by_cases hm : u ∈ Ioc s t
      · simp only [indicator_of_mem hm]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hK.trans (le_max_left _ _)) (sq_nonneg c)
      · simp only [indicator_of_notMem hm, integral_zero, le_refl]
  have hbound : Integrable (fun u => (Ioc s t).indicator (fun _ => c ^ 2 * max (K (2 * n)) 0) u)
      (volume.restrict (Icc a b)) :=
    (integrable_const _).indicator measurableSet_Ioc
  have hint : Integrable (fun x => ‖f x‖ ^ 2) (slab a b ν) := by
    refine (integrable_prod_iff hmeas2.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using (hslice u hu).1
    · refine hbound.mono' ?_ ?_
      · exact (hmeas2.norm.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simpa only [norm_pow, norm_norm] using (hslice u hu).2
  have hmem : MemLp f 2 (slab a b ν) := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hint
  refine ⟨hmem, ?_⟩
  have e : ‖hmem.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂slab a b ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun x hx => ?_)
    dsimp only
    rw [hx, real_inner_self_eq_norm_sq]
  rw [e, slab, integral_prod _ hint]
  calc
    _ ≤ ∫ u in Icc a b, (Ioc s t).indicator (fun _ => c ^ 2 * max (K (2 * n)) 0) u :=
      integral_mono_ae hint.integral_prod_left hbound
        ((ae_restrict_mem measurableSet_Icc).mono fun u hu => (hslice u hu).2)
    _ ≤ ∫ u, (Ioc s t).indicator (fun _ => c ^ 2 * max (K (2 * n)) 0) u :=
      setIntegral_le_integral ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne))
        (Eventually.of_forall fun u => indicator_nonneg (fun _ _ => by positivity) u)
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring

omit [SigmaFinite ν] in
private theorem measurable_amplitude (hw : IsDensity K a b ν w) (α : List (Fin 3)) : Measurable (amplitude w α) :=
  (Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hw.measurable)).mul
    ((measurable_symbol α).comp measurable_snd)

omit [SigmaFinite ν] in
private theorem norm_amplitude_le (α : List (Fin 3)) (x : ℝ × Space) :
    ‖amplitude w α x‖ ≤ Real.sqrt (w x.1 x.2) * (1 + ‖x.2‖) ^ α.length := by
  rw [amplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_symbol_le _ _) (Real.sqrt_nonneg _)

private theorem measurable_wave (z : Space) : Measurable (wave z) := by
  unfold wave
  have : Continuous fun p : Space => ⟪p, z⟫_ℝ := continuous_id.inner continuous_const
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp this).mul continuous_const)).measurable

omit [SigmaFinite ν] in
private theorem measurable_kernelFun (hw : IsDensity K a b ν w) (α : List (Fin 3)) (r : ℝ) (z : Space) :
    Measurable (kernelFun w α r z) := by
  have e : kernelFun w α r z = (Prod.fst ⁻¹' Ioi r).indicator fun x => amplitude w α x * wave z x.2 := by
    funext x
    by_cases h : x.1 ∈ Ioi r <;> simp [kernelFun, h]
  rw [e]
  exact ((measurable_amplitude hw α).mul ((measurable_wave z).comp measurable_snd)).indicator
    (measurable_fst measurableSet_Ioi)

/-- The norm of the kernel. -/
private theorem kernelFun_bound (hw : IsDensity K a b ν w) (α : List (Fin 3)) {r : ℝ} (hr : r ∈ Icc a b) (z : Space) :
    ∃ h : MemLp (kernelFun w α r z) 2 (slab a b ν),
      ‖h.toLp _‖ ^ 2 ≤ 1 ^ 2 * ((b - r) * max (K (2 * α.length)) 0) := by
  refine norm_sq_le hw hr.2 (measurable_kernelFun hw α r z) fun x hx => ?_
  by_cases h : r < x.1
  · rw [kernelFun, indicator_of_mem (mem_Ioi.2 h), indicator_of_mem (mem_Ioc.2 ⟨h, hx.2⟩), norm_mul, norm_wave, mul_one, one_mul]
    exact norm_amplitude_le α x
  · rw [kernelFun, indicator_of_notMem (show x.1 ∉ Ioi r from h), indicator_of_notMem (fun h' => h h'.1), norm_zero]

/-- The kernel `κ_α(r,z)` in `L²`. It is used for `r ∈ [a,b]` only, and is zero otherwise. -/
public noncomputable def kernel (hw : IsDensity K a b ν w) (α : List (Fin 3)) (r : ℝ) (z : Space) : Lp ℂ 2 (slab a b ν) :=
  open Classical in if hr : r ∈ Icc a b then (kernelFun_bound hw α hr z).choose.toLp _ else 0

private theorem kernel_eq (hw : IsDensity K a b ν w) (α : List (Fin 3)) {r : ℝ} (hr : r ∈ Icc a b) (z : Space) :
    kernel hw α r z = (kernelFun_bound hw α hr z).choose.toLp _ := by
  rw [kernel, dite_eq_left hr]

public theorem norm_kernel_sq_le (hw : IsDensity K a b ν w) (α : List (Fin 3)) {r : ℝ} (hr : r ∈ Icc a b) (z : Space) :
    ‖kernel hw α r z‖ ^ 2 ≤ (b - a) * max (K (2 * α.length)) 0 := by
  rw [kernel_eq hw α hr]
  refine (kernelFun_bound hw α hr z).choose_spec.trans ?_
  rw [one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [hr.1]) (le_max_right _ _)

/-- The increment in `r`. -/
public theorem norm_kernel_sub_time_le (hw : IsDensity K a b ν w) (α : List (Fin 3)) {r s : ℝ} (hr : r ∈ Icc a b)
    (hs : s ∈ Icc a b) (z : Space) :
    ‖kernel hw α r z - kernel hw α s z‖ ^ 2 ≤ |r - s| * max (K (2 * α.length)) 0 := by
  wlog hrs : r ≤ s generalizing r s
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hs hr (le_of_not_ge hrs)
  rw [kernel_eq hw α hr, kernel_eq hw α hs, ← MemLp.toLp_sub]
  obtain ⟨_, h⟩ := norm_sq_le hw (n := α.length) (c := 1) hrs
    ((measurable_kernelFun hw α r z).sub (measurable_kernelFun hw α s z)) fun x _ => by
      by_cases h : r < x.1
      · by_cases h' : s < x.1
        · rw [indicator_of_notMem (fun h'' => absurd h''.2 (not_le.2 h'))]
          simp [kernelFun, h, h']
        · rw [indicator_of_mem (mem_Ioc.2 ⟨h, not_lt.1 h'⟩), one_mul]
          simpa [kernelFun, h, h', norm_wave] using norm_amplitude_le α x
      · have h' : ¬ s < x.1 := fun h' => h (hrs.trans_lt h')
        rw [indicator_of_notMem (fun h'' => h h''.1)]
        simp [kernelFun, h, h']
  refine h.trans_eq ?_
  rw [one_pow, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hrs)]

private theorem norm_wave_sub_le (z z' p : Space) : ‖wave z p - wave z' p‖ ≤ ‖z - z'‖ * (1 + ‖p‖) := by
  have e : wave z p - wave z' p = (Complex.exp (Complex.I * ((⟪p, z - z'⟫_ℝ : ℝ) : ℂ)) - 1) * wave z' p := by
    rw [sub_mul, one_mul, wave, wave, ← Complex.exp_add, inner_sub_right]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_wave, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm]
  gcongr
  linarith

/-- The increment in `z`. -/
public theorem norm_kernel_sub_space_le (hw : IsDensity K a b ν w) (α : List (Fin 3)) {r : ℝ} (hr : r ∈ Icc a b)
    (z z' : Space) :
    ‖kernel hw α r z - kernel hw α r z'‖ ^ 2 ≤ ‖z - z'‖ ^ 2 * ((b - a) * max (K (2 * (α.length + 1))) 0) := by
  rw [kernel_eq hw α hr, kernel_eq hw α hr, ← MemLp.toLp_sub]
  obtain ⟨_, h⟩ := norm_sq_le hw (n := α.length + 1) (c := ‖z - z'‖) hr.2
    ((measurable_kernelFun hw α r z).sub (measurable_kernelFun hw α r z')) fun x hx => by
      by_cases h : r < x.1
      · rw [indicator_of_mem (mem_Ioc.2 ⟨h, hx.2⟩)]
        simp only [Pi.sub_apply, kernelFun, indicator_of_mem (mem_Ioi.2 h)]
        rw [← mul_sub, norm_mul, pow_succ]
        refine (mul_le_mul (norm_amplitude_le α x) (norm_wave_sub_le z z' x.2) (norm_nonneg _)
          (by positivity)).trans_eq ?_
        ring
      · rw [indicator_of_notMem (fun h' => h h'.1)]
        simp [kernelFun, h]
  refine h.trans ?_
  gcongr
  exact hr.1

private theorem norm_exp_sub_le (x : ℝ) : ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ≤ 3 * x ^ 2 := by
  have hx : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rcases le_total |x| 1 with h | h
  · refine (Complex.norm_exp_sub_one_sub_id_le (by rw [hx]; exact h)).trans ?_
    rw [hx, sq_abs]
    nlinarith [sq_nonneg x]
  · have h1 : ‖Complex.exp (x * Complex.I) - 1‖ ≤ |x| := by
      rw [mul_comm]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine (norm_sub_le _ _).trans ?_
    rw [hx, ← sq_abs x]
    nlinarith

/-- The kernel `κ_{iα}` is the derivative of `κ_α` in the direction `e_i`, with a quadratic error. -/
public theorem norm_kernel_taylor_le (hw : IsDensity K a b ν w) (α : List (Fin 3)) (i : Fin 3) {r : ℝ} (hr : r ∈ Icc a b)
    (z : Space) (h : ℝ) :
    ‖kernel hw α r (z + h • unitVec i) - kernel hw α r z - h • kernel hw (i :: α) r z‖ ^ 2 ≤
      (3 * h ^ 2) ^ 2 * ((b - a) * max (K (2 * (α.length + 2))) 0) := by
  rw [kernel_eq hw α hr, kernel_eq hw α hr, kernel_eq hw (i :: α) hr, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul,
    ← MemLp.toLp_sub]
  obtain ⟨_, h⟩ := norm_sq_le hw (n := α.length + 2) (c := 3 * h ^ 2) hr.2
    (((measurable_kernelFun hw α r (z + h • unitVec i)).sub (measurable_kernelFun hw α r z)).sub
      ((measurable_kernelFun hw (i :: α) r z).const_smul h)) fun x hx => by
      by_cases hx' : r < x.1
      · rw [indicator_of_mem (mem_Ioc.2 ⟨hx', hx.2⟩)]
        have hinner : ⟪x.2, z + h • unitVec i⟫_ℝ = ⟪x.2, z⟫_ℝ + h * x.2 i := by
          rw [inner_add_right, real_inner_smul_right, show unitVec i = EuclideanSpace.single i 1 from rfl, EuclideanSpace.inner_single_right]
          simp
        have e : kernelFun w α r (z + h • unitVec i) x - kernelFun w α r z x - h • kernelFun w (i :: α) r z x =
            amplitude w α x * wave z x.2 *
              (Complex.exp (((h * x.2 i : ℝ) : ℂ) * Complex.I) - 1 - ((h * x.2 i : ℝ) : ℂ) * Complex.I) := by
          have hexp : wave (z + h • unitVec i) x.2 =
              wave z x.2 * Complex.exp (((h * x.2 i : ℝ) : ℂ) * Complex.I) := by
            rw [wave, wave, hinner, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          simp only [kernelFun, indicator_of_mem (mem_Ioi.2 hx'), hexp, amplitude, symbol, Complex.real_smul]
          push_cast
          ring
        change ‖kernelFun w α r (z + h • unitVec i) x - kernelFun w α r z x - h • kernelFun w (i :: α) r z x‖ ≤ _
        rw [e, norm_mul, norm_mul, norm_wave, mul_one]
        have h2 : (h * x.2 i) ^ 2 ≤ h ^ 2 * (1 + ‖x.2‖) ^ 2 := by
          rw [mul_pow, ← sq_abs (x.2 i)]
          gcongr
          exact abs_coord_le _ _
        calc
          _ ≤ (Real.sqrt (w x.1 x.2) * (1 + ‖x.2‖) ^ α.length) * (3 * (h ^ 2 * (1 + ‖x.2‖) ^ 2)) :=
            mul_le_mul (norm_amplitude_le α x) ((norm_exp_sub_le _).trans (by gcongr)) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [indicator_of_notMem (fun h' => hx' h'.1)]
        simp [kernelFun, hx']
  refine h.trans ?_
  gcongr
  exact hr.1

/-- The scalar products of the kernels without derivatives. -/
public theorem inner_kernel (hw : IsDensity K a b ν w) {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (z z' : Space) :
    ⟪kernel hw [] r z, kernel hw [] s z'⟫_ℝ = ∫ u in (max r s)..b, ∫ p, w u p * Real.cos ⟪p, z - z'⟫_ℝ ∂ν := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (kernel hw [] r z) (kernel hw [] s z')
  rw [L2.inner_def]
  have e : (fun x => ⟪kernel hw [] r z x, kernel hw [] s z' x⟫_ℝ) =ᵐ[slab a b ν]
      fun x => (Ioi (max r s)).indicator (fun u => w u x.2 * Real.cos ⟪x.2, z - z'⟫_ℝ) x.1 := by
    rw [kernel_eq hw _ hr, kernel_eq hw _ hs]
    filter_upwards [(kernelFun_bound hw [] hr z).choose.coeFn_toLp,
      (kernelFun_bound hw [] hs z').choose.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    by_cases hx : max r s < x.1
    · have hx1 : r < x.1 := (le_max_left _ _).trans_lt hx
      have hx2 : s < x.1 := (le_max_right _ _).trans_lt hx
      rw [indicator_of_mem (mem_Ioi.2 hx), Complex.inner]
      simp only [kernelFun, indicator_of_mem (mem_Ioi.2 hx1), indicator_of_mem (mem_Ioi.2 hx2), amplitude, symbol, mul_one]
      have h3 : wave z' x.2 * conj (wave z x.2) = wave (z' - z) x.2 := by
        rw [wave, wave, wave, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, h3, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hw.nonneg _ _), Complex.re_ofReal_mul, wave, Complex.exp_ofReal_mul_I_re,
        ← neg_sub z z', inner_neg_right, Real.cos_neg]
    · rw [indicator_of_notMem (show x.1 ∉ Ioi (max r s) from hx)]
      rcases le_max_iff.1 (not_lt.1 hx) with h | h
      · simp [kernelFun, not_lt.2 h]
      · simp [kernelFun, not_lt.2 h]
  rw [integral_congr_ae e]
  have hint' := hint.congr e
  rw [slab] at hint' ⊢
  rw [integral_prod _ hint']
  have e2 (u : ℝ) : ∫ p, (Ioi (max r s)).indicator (fun u => w u p * Real.cos ⟪p, z - z'⟫_ℝ) u ∂ν =
      (Ioi (max r s)).indicator (fun u => ∫ p, w u p * Real.cos ⟪p, z - z'⟫_ℝ ∂ν) u := by
    by_cases h : u ∈ Ioi (max r s)
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, integral_zero]
  simp only [e2]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    intervalIntegral.integral_of_le (max_le hr.2 hs.2)]
  congr 2
  ext u
  simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hr.1.trans (le_max_left _ _)).trans h.1.le, h.2⟩⟩

end L2

end Phi44Eps.Proofs.SmoothNoise
