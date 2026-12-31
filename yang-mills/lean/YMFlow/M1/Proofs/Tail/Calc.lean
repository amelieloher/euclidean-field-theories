module

public import YMFlow.M1.Statements.FlowBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus06

/-!
# The symmetric second difference of a local function (helper of Tail, Step 1)

For a function `f` of the links of `X`, `C²` in the exponential chart at every field, with
`‖D²f‖ ≤ M` everywhere, and a field `A` with `‖A_e‖ ≤ ρ` on `X`:
`|f(exp A) + f(exp(-A)) - 2 f(1)| ≤ 2 M ρ²`. Along `t ↦ f(exp(tA))` one has
`exp((s+δ)A) = exp(δA) exp(sA)`, so the derivatives of this function at `s` are those of the chart at
`exp(sA)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R]

theorem expMul_add_smul (X : Finset (Link R)) (b : X → Lie N) (s δ : ℝ) :
    expMul (extendZero X ((s + δ) • b)) (1 : Field R (SU N)) =
      expMul (extendZero X (δ • b)) (expMul (extendZero X (s • b)) 1) := by
  funext e
  simp only [expMul, Lib.Torus.extendZero_smul_Tail, Pi.smul_apply, Pi.one_apply, mul_one]
  rw [Lib.Torus.expSU_add_smul]

/-- The function `t ↦ f(exp(t a))` along the links of `X`. -/
def lineFn (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (a : X → Lie N) (t : ℝ) : ℝ :=
  f (expMul (extendZero X (t • a)) 1)

/-- The chart at the field `exp(s a)`. -/
def lineChart (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (a : X → Lie N) (s : ℝ) :
    (X → Lie N) → ℝ :=
  chart f X (expMul (extendZero X (s • a)) 1)

theorem lineFn_eq (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (a : X → Lie N) (s t : ℝ) :
    lineFn f X a t = lineChart f X a s ((t - s) • a) := by
  have : t = s + (t - s) := by ring
  conv_lhs => rw [this]
  simp only [lineFn, lineChart, chart]
  rw [expMul_add_smul]

theorem lineFn_hasDerivAt (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (a : X → Lie N)
    {s : ℝ} (t : ℝ) (hd : DifferentiableAt ℝ (lineChart f X a s) ((t - s) • a)) :
    HasDerivAt (lineFn f X a) (fderiv ℝ (lineChart f X a s) ((t - s) • a) a) t := by
  have h1 : HasDerivAt (fun u : ℝ => (u - s) • a) a t := by
    simpa using ((hasDerivAt_id t).sub_const s).smul_const a
  have h2 := hd.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : (lineChart f X a s ∘ fun u : ℝ => (u - s) • a) = lineFn f X a := by
    funext u
    simp only [Function.comp_apply]
    rw [lineFn_eq f X a s u]
  rw [h3] at h2
  exact h2

theorem lineFn_hasDerivAt_two (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (a : X → Lie N)
    (hC : IsCk 2 f X) (s : ℝ) :
    HasDerivAt (deriv (lineFn f X a))
      (iteratedFDeriv ℝ 2 (lineChart f X a s) 0 ![a, a]) s := by
  set k := lineChart f X a s with hk
  have hk2 : ContDiffAt ℝ 2 k 0 := hC _
  have hev : ∀ᶠ y in nhds (0 : X → Lie N), DifferentiableAt ℝ k y := by
    filter_upwards [hk2.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hcont : Continuous fun u : ℝ => (u - s) • a := by fun_prop
  have hev' : ∀ᶠ u in nhds s, DifferentiableAt ℝ k ((u - s) • a) := by
    have : Filter.Tendsto (fun u : ℝ => (u - s) • a) (nhds s) (nhds 0) := by
      have := hcont.tendsto s
      simpa using this
    exact this.eventually hev
  have heq : (fun u => fderiv ℝ k ((u - s) • a) a) =ᶠ[nhds s] deriv (lineFn f X a) := by
    filter_upwards [hev'] with u hu
    exact ((lineFn_hasDerivAt f X a u hu).deriv).symm
  have hfd : DifferentiableAt ℝ (fderiv ℝ k) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ k) 0 := hk2.fderiv_right (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun u : ℝ => (u - s) • a) a s := by
    simpa using ((hasDerivAt_id s).sub_const s).smul_const a
  have hψ : HasFDerivAt (fun y => fderiv ℝ k y a)
      ((fderiv ℝ (fderiv ℝ k) 0).flip a) ((s - s) • a) := by
    rw [sub_self, zero_smul]
    have := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const a (0 : X → Lie N))
    rwa [ContinuousLinearMap.comp_zero, zero_add] at this
  have h3 : HasDerivAt (fun u : ℝ => fderiv ℝ k ((u - s) • a) a)
      (fderiv ℝ (fderiv ℝ k) 0 a a) s := by
    have := hψ.comp_hasDerivAt s h1
    simpa [Function.comp_def] using this
  rw [iteratedFDeriv_two_apply]
  exact h3.congr_of_eventuallyEq heq.symm

theorem lineFn_deriv2_le (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (a : X → Lie N)
    {M : ℝ} (hM : ∀ U, ‖derivX f X U 2‖ ≤ M) (s : ℝ) :
    ‖iteratedFDeriv ℝ 2 (lineChart f X a s) 0 ![a, a]‖ ≤ M * ‖a‖ ^ 2 := by
  have h := (iteratedFDeriv ℝ 2 (lineChart f X a s) 0).le_opNorm ![a, a]
  have hn : ‖iteratedFDeriv ℝ 2 (lineChart f X a s) 0‖ ≤ M := hM _
  calc _ ≤ ‖iteratedFDeriv ℝ 2 (lineChart f X a s) 0‖ * ∏ i : Fin 2, ‖(![a, a] : Fin 2 → _) i‖ := h
    _ = ‖iteratedFDeriv ℝ 2 (lineChart f X a s) 0‖ * ‖a‖ ^ 2 := by
        simp [Fin.prod_univ_two, sq]
    _ ≤ M * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hn (by positivity)

/-- The second difference of `t ↦ f(exp(t a))` at `0`. -/
theorem lineFn_second_diff (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (a : X → Lie N)
    (hC : IsCk 2 f X) {M : ℝ} (hM : ∀ U, ‖derivX f X U 2‖ ≤ M) :
    |lineFn f X a 1 + lineFn f X a (-1) - 2 * lineFn f X a 0| ≤ 2 * (M * ‖a‖ ^ 2) := by
  set g := lineFn f X a with hg
  set B := M * ‖a‖ ^ 2 with hB
  have hd1 : ∀ t, HasDerivAt g (deriv g t) t := by
    intro t
    have hk2 : ContDiffAt ℝ 2 (lineChart f X a t) 0 := hC _
    have hd : DifferentiableAt ℝ (lineChart f X a t) ((t - t) • a) := by
      rw [sub_self, zero_smul]; exact hk2.differentiableAt (by norm_num)
    exact (lineFn_hasDerivAt f X a t hd).differentiableAt.hasDerivAt
  -- `|g'(t) - g'(0)| ≤ B |t|`
  have hg' : ∀ t, ‖deriv g t - deriv g 0‖ ≤ B * ‖t - 0‖ := by
    intro t
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv g) (s := Set.univ)
      (fun u _ => (lineFn_hasDerivAt_two f X a hC u).hasDerivWithinAt)
      (fun u _ => lineFn_deriv2_le f X a hM u) convex_univ trivial trivial
  -- `φ(t) = g(t) - t g'(0)` has `|φ'| ≤ B` on `[-1, 1]`
  set φ : ℝ → ℝ := fun t => g t - t * deriv g 0 with hφ
  have hφd : ∀ t, HasDerivAt φ (deriv g t - deriv g 0) t := by
    intro t
    have := (hd1 t).sub ((hasDerivAt_id t).mul_const (deriv g 0))
    simp only [id, one_mul] at this
    exact this
  have hφb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖deriv g t - deriv g 0‖ ≤ B := by
    intro t ht
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (lineFn_deriv2_le f X a hM 0)
    have ht' : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_le]; exact ⟨ht.1, ht.2⟩
    calc _ ≤ B * ‖t - 0‖ := hg' t
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left ht' hB0
      _ = B := mul_one B
  have hmv : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖φ y - φ 0‖ ≤ B * ‖y - 0‖ := fun y hy =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (s := Set.Icc (-1 : ℝ) 1)
      (fun u _ => (hφd u).hasDerivWithinAt) hφb (convex_Icc _ _)
      (by constructor <;> norm_num) hy
  have h1 := hmv 1 (by constructor <;> norm_num)
  have h2 := hmv (-1) (by constructor <;> norm_num)
  simp only [hφ, Real.norm_eq_abs, sub_zero, abs_one, abs_neg, mul_one, zero_mul] at h1 h2
  have : g 1 + g (-1) - 2 * g 0 = (g 1 - 1 * deriv g 0 - g 0) + (g (-1) - -1 * deriv g 0 - g 0) := by
    ring
  rw [this]
  calc _ ≤ |g 1 - 1 * deriv g 0 - g 0| + |g (-1) - -1 * deriv g 0 - g 0| := abs_add_le _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

end YMFlow.M1.Tail
