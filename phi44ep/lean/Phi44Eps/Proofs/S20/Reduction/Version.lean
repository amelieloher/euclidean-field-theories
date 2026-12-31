module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Reduction.Response
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Floor

/-!
# The time integrals as measurable functions of the path

Paper `paper/phi44eps.tex`, line 9072. `rate B t p x = α ∫₀ᵗ σ_t u_t(x)² β_{s,t}(x) ds` and `total B p x = ∫₀^{K-1} rate B t p x dt` are functions of a path `p : t ↦ h_t`. The path space of the chain has the product σ-algebra, for which the
evaluation is not measurable in the level and the path together. `readPath` is a version of the evaluation that is measurable (a limit along the levels `⌊t n⌋ / n`) and correct for every continuous path. With it the two functions are measurable, and
Fubini's theorem applies.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.LowerReduction

variable {B : LowerBlock}

/-- `α ∫₀ᵗ σ_t u_t(x)² β_{s,t}(x) ds` along the path `p`. -/
@[expose] noncomputable def rate (B : LowerBlock) (t : ℝ) (p : ℝ → B.Fld) (x : TorusSite B.N) : ℝ :=
  B.α * ∫ s in (0 : ℝ)..t, B.σ t * B.u t (p t) x ^ 2 * B.responseRow s t (p s) x

/-- `∫₀^{K-1} α ∫₀ᵗ σ_t u_t(x)² β_{s,t}(x) ds dt` along the path `p`. -/
@[expose] noncomputable def total (B : LowerBlock) (p : ℝ → B.Fld) (x : TorusSite B.N) : ℝ := ∫ t in (0 : ℝ)..B.last, rate B t p x

theorem rate_congr {t : ℝ} (ht : 0 ≤ t) {p q : ℝ → B.Fld} (h : ∀ s ∈ Set.Icc 0 t, p s = q s) (x : TorusSite B.N) : rate B t p x = rate B t q x := by
  rw [rate, rate, h t ⟨ht, le_rfl⟩]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  simp only [h s hs]

theorem total_congr (hε : 0 < B.ε) {p q : ℝ → B.Fld} (h : ∀ s ∈ Set.Icc 0 B.last, p s = q s) (x : TorusSite B.N) : total B p x = total B q x := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (LowerIdentity.last_nonneg hε)] at ht
  exact rate_congr ht.1 (fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩) x

/-! ### Measurability -/

section Measurability

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (hg : IsFerroParam B.g (-B.lam))
include hε hε1 hr hg

/-- The integrand is a measurable function of measurable data. -/
private theorem measurable_integrand {Y : Type*} [MeasurableSpace Y] {s t : Y → ℝ} {k k' : Y → B.Fld} (hs : Measurable s) (ht : Measurable t) (hk : Measurable k) (hk' : Measurable k')
    (x : TorusSite B.N) : Measurable fun y => B.σ (t y) * B.u (t y) (k y) x ^ 2 * B.responseRow (s y) (t y) (k' y) x := by
  have h1 := (continuous_responseRow hε hε1 hr hg x).measurable.comp (hs.prodMk (ht.prodMk hk'))
  have h2 := (LowerIdentity.continuous_sigma hε hr).measurable.comp ht
  have h3 := (LowerIdentity.continuous_u hε hε1 hr x).measurable.comp (ht.prodMk hk)
  simp only [Function.comp_def] at h1 h2 h3
  exact (h2.mul (h3.pow_const 2)).mul h1

omit hε hε1 hr hg in
/-- The integral over `[0,t]` as an integral over `[0,1]`. -/
private theorem rate_eq (t : ℝ) (p : ℝ → B.Fld) (x : TorusSite B.N) :
    rate B t p x = B.α * (t * ∫ v in Set.Ioc (0 : ℝ) 1, B.σ t * B.u t (p t) x ^ 2 * B.responseRow (t * v) t (p (t * v)) x) := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := fun s => B.σ t * B.u t (p t) x ^ 2 * B.responseRow s t (p s) x) t
  rw [mul_zero, mul_one] at h
  rw [rate, ← h, intervalIntegral.integral_of_le zero_le_one]

variable {Z : Type*} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p))
include hp

theorem measurable_rate (x : TorusSite B.N) : Measurable fun z : ℝ × Z => rate B z.1 (fun s => p s z.2) x := by
  simp only [rate_eq]
  have h0 : Measurable fun w : (ℝ × Z) × ℝ => w.1.1 := measurable_fst.comp measurable_fst
  have h1 : Measurable fun w : (ℝ × Z) × ℝ => w.1.1 * w.2 := h0.mul measurable_snd
  have h2 : Measurable fun w : (ℝ × Z) × ℝ => p w.1.1 w.1.2 := hp.comp measurable_fst
  have h3 : Measurable fun w : (ℝ × Z) × ℝ => p (w.1.1 * w.2) w.1.2 := hp.comp (h1.prodMk (measurable_snd.comp measurable_fst))
  have h4 := (measurable_integrand hε hε1 hr hg h1 h0 h2 h3 x).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
  exact measurable_const.mul (measurable_fst.mul h4.measurable)

theorem measurable_total (x : TorusSite B.N) : Measurable fun z : Z => total B (fun s => p s z) x := by
  simp only [total, intervalIntegral.integral_of_le (LowerIdentity.last_nonneg hε)]
  exact ((measurable_rate hε hε1 hr hg hp x).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

end Measurability

/-- `|rate B t p x| ≤ C |h_t|²`. This is qualitative: it is used for integrability only. -/
theorem exists_rate_bound (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (hg : IsFerroParam B.g (-B.lam)) (x : TorusSite B.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 B.last, ∀ p : ℝ → B.Fld, |rate B t p x| ≤ C * ‖p t‖ ^ 2 := by
  obtain ⟨K, hK, hu⟩ := LowerIdentity.exists_u_bound hε hε1 hr 0 B.last x
  obtain ⟨K', hK', hβ⟩ := exists_responseRow_bound hε hε1 hr hg B.last x
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B.last)).exists_bound_of_continuousOn (LowerIdentity.continuous_sigma hε hr).continuousOn
  have hl := LowerIdentity.last_nonneg (B := B) hε
  refine ⟨|B.α| * (|M| * K ^ 2 * K' * B.last), by positivity, fun t ht p => ?_⟩
  have h1 : ‖∫ s in (0 : ℝ)..t, B.σ t * B.u t (p t) x ^ 2 * B.responseRow s t (p s) x‖ ≤ |M| * (K * ‖p t‖) ^ 2 * K' * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht.1] at hs
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul ((hM t ht).trans (le_abs_self M)) (pow_le_pow_left₀ (norm_nonneg _) (hu t ht (p t)) 2) (by positivity) (abs_nonneg _))
      (hβ s ⟨hs.1.le, hs.2.trans ht.2⟩ t ht (p s)) (norm_nonneg _) (by positivity)
  rw [sub_zero, abs_of_nonneg ht.1] at h1
  rw [rate, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)
  calc _ ≤ |M| * (K * ‖p t‖) ^ 2 * K' * B.last := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ = _ := by ring

/-! ### A measurable evaluation -/

/-- The length of the level `m / n`. -/
private noncomputable def gridLen (hr : 0 < B.r₀) (n m : ℕ) : Set.Ioc (0 : ℝ) (B.len 0) := ⟨B.len (m / n), B.len_pos hr _, LowerKernel.len_anti hr (by positivity)⟩

/-- The value at the level `t` of a path that is given at the lengths in `(0,r_0]`: the upper limit of the values at the levels `⌊t n⌋ / n`. -/
noncomputable def readPath (hr : 0 < B.r₀) (t : ℝ) (q : Set.Ioc (0 : ℝ) (B.len 0) → B.Fld) : B.Fld := fun x => limsup (fun n : ℕ => q (gridLen hr n ⌊t * n⌋₊) x) atTop

theorem measurable_readPath (hr : 0 < B.r₀) : Measurable (Function.uncurry (readPath (B := B) hr)) := by
  refine measurable_pi_iff.2 fun x => Measurable.limsup fun n => ?_
  have h1 : Measurable fun z : ℕ × (Set.Ioc (0 : ℝ) (B.len 0) → B.Fld) => z.2 (gridLen hr n z.1) x :=
    measurable_from_prod_countable_right fun m => (measurable_pi_apply x).comp (measurable_pi_apply (gridLen hr n m))
  have h2 : Measurable fun z : ℝ × (Set.Ioc (0 : ℝ) (B.len 0) → B.Fld) => (⌊z.1 * n⌋₊, z.2) := (Nat.measurable_floor.comp (measurable_fst.mul_const _)).prodMk measurable_snd
  exact h1.comp h2

/-- For a continuous path the version is the value. -/
theorem readPath_eq (hr : 0 < B.r₀) {Ω : Type*} {H : ℝ → Ω → B.Fld} {ω : Ω} {T : ℝ} (hc : ContinuousOn (B.path H ω) (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    readPath hr t (obsPath H (Set.Ioc 0 (B.len 0)) ω) = B.path H ω t := by
  funext x
  have h1 : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝[Set.Icc 0 T] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_nat_floor_mul_div_atTop ht.1).comp tendsto_natCast_atTop_atTop, .of_forall fun n => ⟨by positivity, le_trans ?_ ht.2⟩⟩
    exact div_le_of_le_mul₀ (Nat.cast_nonneg n) ht.1 (Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg n)))
  exact ((continuous_apply x).continuousAt.tendsto.comp ((hc t ht).tendsto.comp h1)).limsup_eq

end Phi44Eps.Proofs.LowerReduction
