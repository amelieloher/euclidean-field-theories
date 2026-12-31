module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.GaussianSum
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Order.Floor.Ring
import KPZ.Proofs.Common.GaussianKernels

/-!
# Shifted periodized Gaussian bounds

Centering a representative in the lattice cell retains the coefficient of
the leading (s^{-1}) term in the heat kernel bound of Step 2.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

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

public theorem resolvent_heatKernel_radial_le {s : ℝ} (hs : 0 < s) {x y : Plane}
    (hxy : ‖x‖ ≤ ‖y‖) : heatKernel s y ≤ heatKernel s x := by
  unfold heatKernel
  gcongr

public theorem resolvent_shifted_heat_bounds {l : ℝ≥0∞} (hl : 4 ≤ l) {s : ℝ}
    (hs : 0 < s) (x : Plane) :
    Summable (fun β : lattice l => heatKernel (2 * s) (x - β)) ∧
      periodize l (heatKernel (2 * s)) x ≤
        1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 := by
  by_cases hlt : l = ⊤
  · subst l
    have hfin : Finite (lattice (⊤ : ℝ≥0∞)) := by rw [lattice_top]; infer_instance
    refine ⟨Summable.of_finite, ?_⟩
    rw [periodize_top]
    have h := resolvent_heatKernel_radial_le (by positivity : 0 < 2 * s) (x := 0) (y := x)
      (by simp)
    have hzero := resolvent_periodize_heat_zero_top (s := s)
    rw [periodize_top] at hzero
    rw [hzero] at h
    linarith only [h, show 0 ≤ 1 / Real.sqrt (Real.pi * s) by positivity]
  let a := l.toReal
  have ha : 4 ≤ a := by
    exact_mod_cast ENNReal.toReal_mono hlt hl
  have hap : 0 < a := by linarith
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
  refine ⟨e.summable_iff.mp hsum', ?_⟩
  have hp : periodize l (heatKernel (2 * s)) x ≤ periodize l' (heatKernel (2 * s)) 0 := by
    unfold periodize
    rw [← e.tsum_eq, ← e'.tsum_eq]
    exact hsum'.tsum_le_tsum hterm hsum
  refine hp.trans ((resolvent_periodize_heat_zero_le hl'₀ hs).trans ?_)
  rw [hl']
  have hu : 0 < Real.sqrt (Real.pi * s) := by positivity
  have ha' : 1 ≤ a / 2 := by linarith
  gcongr
  · rw [← one_mul (Real.sqrt (Real.pi * s))] at *
    exact le_mul_of_one_le_left hu.le ha'
  · exact (div_le_one (by positivity)).2 (one_le_pow₀ ha')

public theorem resolvent_periodize_heat_decay {l : ℝ≥0∞} (hl : 4 ≤ l) {s : ℝ}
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

end KPZ
