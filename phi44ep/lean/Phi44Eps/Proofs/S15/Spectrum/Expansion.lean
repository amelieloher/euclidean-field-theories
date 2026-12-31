module

public import Phi44Eps.Defs.P1b.Process
public import Phi44Eps.Defs.Core.FreeState
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# The correlation of `X_v` as a sum over the spins

For a stationary process of fields on a countable group of sites, whose second moments do not depend on the site, `𝔼[|φ(0,x) φ(t,y)|] ≤ 𝔼[φ(0,0)²]` (`integral_norm_mul_le`), and
`𝔼[X_v(0) X_v(t)] = ∑ v(x) 𝔼[φ(0,x) φ(t,y)] v(y)` for `v ∈ ℓ¹` (`observableCorr_eq_tsum`). Paper `paper/phi44eps.tex`, lines 5712 and 5779.
-/

public section

open MeasureTheory
open scoped NNReal

namespace Phi44Eps.Proofs.SpectrumKernel

variable {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → X → ℝ}

private theorem map_eq (h : IsStationaryProcess φ P) (t : ℝ≥0) : P.map (φ t) = P.map (φ 0) := by
  have hs := congrArg (fun ν : Measure (Fin 1 → X → ℝ) => ν.map fun u => u 0) (h.map_shift t 1 fun _ => 0)
  simp only [zero_add] at hs
  have hm (r : ℝ≥0) : AEMeasurable (fun ω (_ : Fin 1) => φ r ω) P := AEMeasurable.of_eval fun _ => h.aemeasurable r
  rwa [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (hm t), AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (hm 0)] at hs

/-- The second moment of a spin at the time `t`. -/
private theorem second_moment (h : IsStationaryProcess φ P) (hint : ∀ (t : ℝ≥0) (x y : X), Integrable (fun ω => φ 0 ω x * φ t ω y) P) (t : ℝ≥0) (x : X) :
    Integrable (fun ω => φ t ω x * φ t ω x) P ∧ ∫ ω, φ t ω x * φ t ω x ∂P = timeCorr φ P x x 0 := by
  have hm : Measurable fun u : X → ℝ => u x * u x := (measurable_pi_apply x).mul (measurable_pi_apply x)
  have h0 := hint 0 x x
  have e : ∫ ω, φ 0 ω x * φ 0 ω x ∂P = timeCorr φ P x x 0 := by rw [timeCorr, Real.toNNReal_zero]
  rw [← e]
  constructor
  · have h1 := (integrable_map_measure (μ := P) (f := φ 0) hm.aestronglyMeasurable (h.aemeasurable 0)).2 h0
    rw [← map_eq h t] at h1
    exact (integrable_map_measure hm.aestronglyMeasurable (h.aemeasurable t)).1 h1
  · rw [← integral_map (μ := P) (φ := φ t) (h.aemeasurable t) (f := fun u : X → ℝ => u x * u x) hm.aestronglyMeasurable, map_eq h t,
      integral_map (h.aemeasurable 0) hm.aestronglyMeasurable]

theorem integral_norm_mul_le [Zero X] (h : IsStationaryProcess φ P) (hint : ∀ (t : ℝ≥0) (x y : X), Integrable (fun ω => φ 0 ω x * φ t ω y) P)
    (h0 : ∀ x, timeCorr φ P x x 0 = timeCorr φ P 0 0 0) (t : ℝ≥0) (x y : X) : ∫ ω, ‖φ 0 ω x * φ t ω y‖ ∂P ≤ timeCorr φ P 0 0 0 := by
  obtain ⟨h1, h2⟩ := second_moment h hint 0 x
  obtain ⟨h3, h4⟩ := second_moment h hint t y
  have h5 : ∫ ω, (φ 0 ω x * φ 0 ω x + φ t ω y * φ t ω y) / 2 ∂P = timeCorr φ P 0 0 0 := by
    rw [integral_div, integral_add h1 h3, h2, h4, h0 x, h0 y, add_self_div_two]
  rw [← h5]
  refine integral_mono (hint t x y).norm ((h1.add h3).div_const 2) fun ω => ?_
  dsimp only
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [mul_self_nonneg (φ 0 ω x + φ t ω y)]
  · linarith only [mul_self_nonneg (φ 0 ω x - φ t ω y)]

theorem abs_timeCorr_le [Zero X] (h : IsStationaryProcess φ P) (hint : ∀ (t : ℝ≥0) (x y : X), Integrable (fun ω => φ 0 ω x * φ t ω y) P)
    (h0 : ∀ x, timeCorr φ P x x 0 = timeCorr φ P 0 0 0) (x y : X) (t : ℝ) : |timeCorr φ P x y t| ≤ timeCorr φ P 0 0 0 :=
  (norm_integral_le_integral_norm _).trans (integral_norm_mul_le h hint h0 t.toNNReal x y)

/-- The terms of the double series. -/
private theorem integral_norm_term_le [Zero X] (h : IsStationaryProcess φ P) (hint : ∀ (t : ℝ≥0) (x y : X), Integrable (fun ω => φ 0 ω x * φ t ω y) P)
    (h0 : ∀ x, timeCorr φ P x x 0 = timeCorr φ P 0 0 0) (a b : ℝ) (t : ℝ≥0) (x y : X) : ∫ ω, ‖a * (φ 0 ω x * φ t ω y) * b‖ ∂P ≤ |a| * |b| * timeCorr φ P 0 0 0 := by
  have e : (fun ω => ‖a * (φ 0 ω x * φ t ω y) * b‖) = fun ω => |a| * |b| * ‖φ 0 ω x * φ t ω y‖ := funext fun ω => by
    rw [norm_mul, norm_mul, Real.norm_eq_abs a, Real.norm_eq_abs b]
    ring
  rw [e, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_mul_le h hint h0 _ _ _) (mul_nonneg (abs_nonneg a) (abs_nonneg b))

private theorem summable_bound {v : X → ℝ} (hv : Summable fun x => |v x|) (M : ℝ) : Summable fun p : X × X => |v p.1| * |v p.2| * M :=
  (hv.mul_of_nonneg hv (fun x => abs_nonneg (v x)) fun x => abs_nonneg (v x)).mul_right M

private theorem summable_integral_norm [Zero X] (h : IsStationaryProcess φ P) (hint : ∀ (t : ℝ≥0) (x y : X), Integrable (fun ω => φ 0 ω x * φ t ω y) P)
    (h0 : ∀ x, timeCorr φ P x x 0 = timeCorr φ P 0 0 0) {v : X → ℝ} (hv : Summable fun x => |v x|) (t : ℝ≥0) :
    Summable fun p : X × X => ∫ ω, ‖v p.1 * (φ 0 ω p.1 * φ t ω p.2) * v p.2‖ ∂P := by
  have h1 (p : X × X) : 0 ≤ ∫ ω, ‖v p.1 * (φ 0 ω p.1 * φ t ω p.2) * v p.2‖ ∂P := integral_nonneg fun _ => norm_nonneg _
  have h2 (p : X × X) := integral_norm_term_le h hint h0 (v p.1) (v p.2) t p.1 p.2
  exact Summable.of_nonneg_of_le h1 h2 (summable_bound hv _)

private theorem fieldPairing_mul {v a b : X → ℝ} (ha : Summable fun x => |v x * a x|) (hb : Summable fun x => |v x * b x|) :
    fieldPairing v a * fieldPairing v b = ∑' p : X × X, v p.1 * (a p.1 * b p.2) * v p.2 := by
  have ha' : Summable fun x => ‖v x * a x‖ := ha
  have hb' : Summable fun x => ‖v x * b x‖ := hb
  rw [fieldPairing, fieldPairing, tsum_mul_tsum_of_summable_norm ha' hb']
  exact tsum_congr fun p => by ring

/-- **The correlation of `X_v` is the sum of the correlations of the spins.** -/
theorem observableCorr_eq_tsum [Countable X] [Zero X] (h : IsStationaryProcess φ P) (hint : ∀ (t : ℝ≥0) (x y : X), Integrable (fun ω => φ 0 ω x * φ t ω y) P)
    (h0 : ∀ x, timeCorr φ P x x 0 = timeCorr φ P 0 0 0) {v : X → ℝ} (hv : Summable fun x => |v x|) (hs : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Summable fun x => |v x * φ t ω x|) (t : ℝ) :
    observableCorr φ P (fieldPairing v) (fieldPairing v) t = ∑' p : X × X, v p.1 * timeCorr φ P p.1 p.2 t * v p.2 := by
  have h1 (p : X × X) : Integrable (fun ω => v p.1 * (φ 0 ω p.1 * φ t.toNNReal ω p.2) * v p.2) P := ((hint _ p.1 p.2).const_mul _).mul_const _
  have h3 := integral_tsum_of_summable_integral_norm h1 (summable_integral_norm h hint h0 hv t.toNNReal)
  have h4 (p : X × X) : ∫ ω, v p.1 * (φ 0 ω p.1 * φ t.toNNReal ω p.2) * v p.2 ∂P = v p.1 * timeCorr φ P p.1 p.2 t * v p.2 := by
    rw [integral_mul_const, integral_const_mul, timeCorr]
  refine Eq.trans ?_ (h3.symm.trans (tsum_congr h4))
  refine integral_congr_ae ?_
  filter_upwards [hs 0, hs t.toNNReal] with ω h5 h6
  exact fieldPairing_mul h5 h6

end Phi44Eps.Proofs.SpectrumKernel
