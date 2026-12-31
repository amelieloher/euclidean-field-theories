module

public import KPZ.Defs.Plane
public import KPZ.Proofs.Sec08.MomentKernels.HeatCell
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.GaussianSum
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Order.Floor.Ring
import KPZ.Proofs.Common.GaussianKernels

/-!
# Periodized heat bounds on tori of side at least one

Paper 1, Lemma A.4 (`l.de.pairs`, `paper-weak/sections/08-decay.tex:153-215`), Step 1 bounds the
Gaussian sum `∑_m p_{2s}(Lm)` "for `s ≤ 1 ≤ L`". The library for the original paper proves the pointwise bound
`p^l_{2s}(x) ≤ 1/(4πs) + 1/√(πs) + 1` (`KPZ.resolvent_shifted_heat_bounds`) for `4 ≤ l` only, by
centering `x` in a cell of the lattice of side `l/2`. Here it is proved for `1 ≤ l`, with the same
right side: the periodized heat density is largest at the origin (`KPZ.moments_cellHeat_max`, by
Cauchy–Schwarz on the cell), and at the origin the Gaussian sum is at most
`1/(4πs) + 1/(l√(πs)) + 1/l²` (`KPZ.resolvent_periodize_heat_zero_le`).

The declarations live in `KPZ.SmallTorus` and carry the names of the lemmas of the original paper they generalise
(hypothesis `1 ≤ l` in place of `4 ≤ l`, same conclusion), so that the copies of the downstream
proofs in this folder use them unchanged.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

private def resolvent_latticeMap (a : ℝ) (m : Fin 2 → ℤ) : Plane :=
  a • WithLp.toLp 2 (fun i => (m i : ℝ))

private theorem resolvent_latticeMap_injective {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (resolvent_latticeMap a) := by
  intro m n h
  funext i
  have hi := congrArg (fun x : Plane => x i) h
  change a * (m i : ℝ) = a * (n i : ℝ) at hi
  exact_mod_cast mul_left_cancel₀ ha hi

private noncomputable def resolvent_latticeEquiv (l : ℝ≥0∞) (ha : l.toReal ≠ 0) :
    (Fin 2 → ℤ) ≃ lattice l :=
  Equiv.ofInjective (resolvent_latticeMap l.toReal) (resolvent_latticeMap_injective ha)

private theorem resolvent_summable_lattice_heat_zero (a : ℝ) {s : ℝ} (ha : a ≠ 0) (hs : 0 < s) :
    Summable (fun m : Fin 2 → ℤ => heatKernel s (-resolvent_latticeMap a m)) := by
  let b := a ^ 2 / (2 * s)
  let f : ℤ → ℝ := fun k => Real.exp (-b * (k : ℝ) ^ 2)
  have hsum : Summable f := KPZ.summable_int_gaussian (by dsimp only [b]; positivity)
  have hprod := summable_mul_of_summable_norm hsum.norm hsum.norm
  have hmul := (finTwoArrowEquiv ℤ).summable_iff.mpr hprod
  refine (hmul.mul_left ((2 * Real.pi * s)⁻¹)).congr (fun m => ?_)
  have hc (i : Fin 2) : resolvent_latticeMap a m i = a * (m i : ℝ) := rfl
  change (2 * Real.pi * s)⁻¹ * (f (m 0) * f (m 1)) = heatKernel s (-resolvent_latticeMap a m)
  rw [heatKernel, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hc, hc]
  simp only [f, ← Real.exp_add]
  congr 2
  dsimp only [b]
  field_simp
  ring

private theorem resolvent_centered_bound {a : ℝ} (ha : 0 < a) (x : Plane) :
    ∃ k : Fin 2 → ℤ, ∀ m : Fin 2 → ℤ,
      ‖resolvent_latticeMap (a / 2) m‖ ≤ ‖x - resolvent_latticeMap a (m + k)‖ := by
  let k : Fin 2 → ℤ := fun i => ⌊x i / a + 1 / 2⌋
  refine ⟨k, fun m => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have hx₀ : (k i : ℝ) ≤ x i / a + 1 / 2 := Int.floor_le _
  have hx₁ : x i / a + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
  have hx₂ : |x i - a * (k i : ℝ)| ≤ a / 2 := by
    rw [abs_le]
    constructor
    · have h := (le_div_iff₀ ha).mp (show (k i : ℝ) - 1 / 2 ≤ x i / a by linarith)
      linarith
    · have h := (div_le_iff₀ ha).mp (show x i / a ≤ (k i : ℝ) + 1 / 2 by linarith)
      linarith
  change (a / 2 * (m i : ℝ)) ^ 2 ≤ (x i - a * ((m + k) i : ℝ)) ^ 2
  by_cases hm : m i = 0
  · simpa only [hm, Int.cast_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      sq_nonneg (x i - a * ((m + k) i : ℝ))
  have hm₁ : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have he : a * (m i : ℝ) = x i - a * (k i : ℝ) - (x i - a * ((m + k) i : ℝ)) := by
    rw [Pi.add_apply, Int.cast_add]
    ring
  have ht := abs_sub (x i - a * (k i : ℝ)) (x i - a * ((m + k) i : ℝ))
  rw [← he, abs_mul, abs_of_pos ha] at ht
  have hle : |a / 2 * (m i : ℝ)| ≤ |x i - a * ((m + k) i : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a / 2)]
    nlinarith only [ht, hx₂, mul_le_mul_of_nonneg_left hm₁ ha.le]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- The lattice sum of the heat kernel converges at every point, for every side `l > 0`. -/
public theorem summable_lattice_heat {l : ℝ≥0∞} (hl : 0 < l) {s : ℝ} (hs : 0 < s) (x : Plane) :
    Summable (fun β : lattice l => heatKernel (2 * s) (x - β)) := by
  by_cases hlt : l = ⊤
  · subst l
    exact (_root_.KPZ.resolvent_shifted_heat_bounds le_top hs x).1
  let a := l.toReal
  have hap : 0 < a := ENNReal.toReal_pos hl.ne' hlt
  let l' : ℝ≥0∞ := ENNReal.ofReal (a / 2)
  have hl' : l'.toReal = a / 2 := ENNReal.toReal_ofReal (by positivity)
  have hl'₀ : l'.toReal ≠ 0 := by rw [hl']; positivity
  obtain ⟨k, hk⟩ := resolvent_centered_bound hap x
  let e := (Equiv.addRight k).trans (resolvent_latticeEquiv l hap.ne')
  let e' := resolvent_latticeEquiv l' hl'₀
  have hterm (m : Fin 2 → ℤ) :
      heatKernel (2 * s) (x - (e m : Plane)) ≤ heatKernel (2 * s) (0 - (e' m : Plane)) := by
    apply resolvent_heatKernel_radial_le (by positivity)
    rw [zero_sub, norm_neg]
    change ‖resolvent_latticeMap l'.toReal m‖ ≤ ‖x - resolvent_latticeMap a (m + k)‖
    rw [hl']
    exact hk m
  have hsum : Summable (fun m => heatKernel (2 * s) (0 - (e' m : Plane))) := by
    change Summable (fun m => heatKernel (2 * s) (0 - resolvent_latticeMap l'.toReal m))
    simpa only [zero_sub] using
      resolvent_summable_lattice_heat_zero l'.toReal hl'₀ (by positivity : 0 < 2 * s)
  have hsum' := Summable.of_nonneg_of_le (fun m =>
    resolvent_heatKernel_nonneg (by positivity : 0 ≤ 2 * s) (x - (e m : Plane))) hterm hsum
  exact e.summable_iff.mp hsum'

private theorem periodize_heat_nonneg (l : ℝ≥0∞) {s : ℝ} (hs : 0 < s) (x : Plane) :
    0 ≤ periodize l (heatKernel (2 * s)) x :=
  tsum_nonneg fun _ => resolvent_heatKernel_nonneg (by positivity) _

/-- The periodized heat density is largest at the origin, for every side `l > 0`. -/
public theorem periodize_heat_le_zero {l : ℝ≥0∞} (hl : 0 < l) {s : ℝ} (hs : 0 < s) (x : Plane) :
    periodize l (heatKernel (2 * s)) x ≤ periodize l (heatKernel (2 * s)) 0 := by
  have hmax := moments_cellHeat_max hl (by positivity : 0 < 2 * s) x
  have hof (y : Plane) : moments_cellHeat l (2 * s) y =
      ENNReal.ofReal (periodize l (heatKernel (2 * s)) y) :=
    (moments_periodizeENN_ofReal l (resolvent_heatKernel_nonneg (by positivity))
      (summable_lattice_heat hl hs y)).symm
  rw [hof, hof] at hmax
  exact (ENNReal.ofReal_le_ofReal_iff (periodize_heat_nonneg l hs 0)).1 hmax

/-- `KPZ.resolvent_shifted_heat_bounds` for `1 ≤ l` (original paper: `4 ≤ l`), with the same bound
`p^l_{2s}(x) ≤ 1/(4πs) + 1/√(πs) + 1`. -/
public theorem resolvent_shifted_heat_bounds {l : ℝ≥0∞} (hl : 1 ≤ l) {s : ℝ}
    (hs : 0 < s) (x : Plane) :
    Summable (fun β : lattice l => heatKernel (2 * s) (x - β)) ∧
      periodize l (heatKernel (2 * s)) x ≤
        1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 := by
  by_cases hlt : l = ⊤
  · subst l
    exact _root_.KPZ.resolvent_shifted_heat_bounds le_top hs x
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  refine ⟨summable_lattice_heat hl₀ hs x, (periodize_heat_le_zero hl₀ hs x).trans ?_⟩
  have ha : 1 ≤ l.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt hl
  have ha₀ : l.toReal ≠ 0 := by positivity
  refine (resolvent_periodize_heat_zero_le ha₀ hs).trans ?_
  have hu : 0 < Real.sqrt (Real.pi * s) := by positivity
  gcongr
  · rw [← one_mul (Real.sqrt (Real.pi * s))] at *
    exact le_mul_of_one_le_left hu.le ha
  · exact (div_le_one (by positivity)).2 (one_le_pow₀ ha)

/-- `KPZ.resolvent_periodize_heat_decay` for `1 ≤ l` (original paper: `4 ≤ l`). -/
public theorem resolvent_periodize_heat_decay {l : ℝ≥0∞} (hl : 1 ≤ l) {s : ℝ}
    (hs : 0 < s) (x : Plane) :
    periodize l (heatKernel (2 * s)) x ≤
      2 * Real.exp (-(torusNorm l x) ^ 2 / (8 * s)) * periodize l (heatKernel (2 * (2 * s))) x := by
  let c := 2 * Real.exp (-(torusNorm l x) ^ 2 / (8 * s))
  have hsum := (resolvent_shifted_heat_bounds hl (by positivity : 0 < 2 * s) x).1
  unfold periodize
  change _ ≤ c * ∑' β : lattice l, heatKernel (2 * (2 * s)) (x - β)
  rw [← tsum_mul_left]
  refine (resolvent_shifted_heat_bounds hl hs x).1.tsum_le_tsum (fun β => ?_) (hsum.mul_left c)
  have he : heatKernel (2 * s) (x - β) =
      (2 * Real.exp (-‖x - (β : Plane)‖ ^ 2 / (8 * s))) * heatKernel (2 * (2 * s)) (x - β) := by
    let u := ‖x - (β : Plane)‖ ^ 2
    have hc : (2 * Real.pi * (2 * s))⁻¹ = 2 * (2 * Real.pi * (2 * (2 * s)))⁻¹ := by
      field_simp
    have heq : -u / (2 * (2 * s)) = -u / (8 * s) + -u / (2 * (2 * (2 * s))) := by
      field_simp
      ring
    simp only [heatKernel]
    change (2 * Real.pi * (2 * s))⁻¹ * Real.exp (-u / (2 * (2 * s))) = _
    rw [hc, heq, Real.exp_add]
    ac_rfl
  rw [he]
  have hdist : torusNorm l x ≤ ‖x - (β : Plane)‖ :=
    (Metric.infDist_le_dist_of_mem β.property).trans_eq (dist_eq_norm _ _)
  have hnorm : 0 ≤ torusNorm l x := Metric.infDist_nonneg
  dsimp only [c]
  gcongr
  exact resolvent_heatKernel_nonneg (by positivity) _


/-- `KPZ.moments_cellHeat_ofReal` for `1 ≤ l` (original paper: `4 ≤ l`). -/
public theorem moments_cellHeat_ofReal {l : ℝ≥0∞} (hl : 1 ≤ l) {s : ℝ}
    (hs : 0 < s) (x : Plane) :
    moments_cellHeat l s x = ENNReal.ofReal (periodize l (heatKernel s) x) := by
  refine (moments_periodizeENN_ofReal l (resolvent_heatKernel_nonneg hs.le) ?_).symm
  have he : 2 * (s / 2) = s := by ring
  simpa only [he] using (resolvent_shifted_heat_bounds hl (by positivity : 0 < s / 2) x).1

/-- `KPZ.resolvent_periodize_heat_zero_le_cutoff` for `1 ≤ l` (original paper: `4 ≤ l`). -/
public theorem resolvent_periodize_heat_zero_le_cutoff {l : ℝ≥0∞}
    (hl : 1 ≤ l) {s : ℝ} (hs : 0 < s) :
    periodize l (heatKernel (2 * s)) 0 ≤
      1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 :=
  (resolvent_shifted_heat_bounds hl hs 0).2

end KPZ.SmallTorus
