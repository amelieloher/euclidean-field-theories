module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The heat kernel at the origin

The one-dimensional integral comparison gives the periodized Gaussian
estimate in Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

private theorem resolvent_gaussian_int_sum {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℤ => Real.exp (-b * (k : ℝ) ^ 2)) ∧
      (∑' k : ℤ, Real.exp (-b * (k : ℝ) ^ 2)) ≤ 1 + Real.sqrt (Real.pi / b) := by
  let f : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2)
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    apply Real.exp_le_exp.mpr
    change 0 ≤ x at hx
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hb.le)
  have hint : IntegrableOn f (Ioi 0) := (integrable_exp_neg_mul_sq hb).integrableOn
  have hnon (x : ℝ) (_ : x ∈ Ioi 0) : 0 ≤ f x := (Real.exp_pos _).le
  have hnat := hanti.summable_of_integrableOn_Ioi_zero hint hnon
  have hle := hanti.tsum_add_one_le_integral hint hnon
  have heven : Function.Even (fun k : ℤ => f k) := by
    intro k
    simp [f]
  have hintSum : Summable (fun k : ℤ => f k) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat, hnat.congr (fun k => (heven (k : ℤ)).symm)⟩
  refine ⟨hintSum, ?_⟩
  change (∑' k : ℤ, f k) ≤ _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hintSum]
  have hp := tsum_pnat_eq_tsum_succ (f := fun k : ℕ => f k)
  change f (0 : ℤ) + 2 • (∑' n : ℕ+, f (n : ℕ)) ≤ _
  simp only [hp, two_nsmul]
  have hz : f (0 : ℤ) = 1 := by simp [f]
  have hi : (∫ x in Ioi 0, f x) = Real.sqrt (Real.pi / b) / 2 := by
    exact integral_gaussian_Ioi b
  rw [hi] at hle
  rw [hz]
  push_cast at hle ⊢
  linarith only [hle]

private theorem resolvent_lattice_injective {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (fun m : Fin 2 → ℤ => a • (WithLp.toLp 2 fun i => (m i : ℝ)) :
      (Fin 2 → ℤ) → Plane) := by
  intro m n h
  funext i
  have hi := congrArg (fun x : Plane => x i) h
  change a * (m i : ℝ) = a * (n i : ℝ) at hi
  exact_mod_cast mul_left_cancel₀ ha hi

private theorem resolvent_periodize_heat_zero_formula {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    periodize l (heatKernel (2 * s)) 0 =
      (4 * Real.pi * s)⁻¹ *
        (∑' k : ℤ, Real.exp (-(l.toReal ^ 2 / (4 * s)) * (k : ℝ) ^ 2)) ^ 2 := by
  let a := l.toReal
  let b := a ^ 2 / (4 * s)
  let f : ℤ → ℝ := fun k => Real.exp (-b * (k : ℝ) ^ 2)
  let e : (Fin 2 → ℤ) ≃ lattice l := Equiv.ofInjective _ (resolvent_lattice_injective hl)
  have hsum : Summable f :=
    (resolvent_gaussian_int_sum (show 0 < b by dsimp [b, a]; positivity)).1
  unfold periodize
  rw [← e.tsum_eq]
  have hterm (m : Fin 2 → ℤ) :
      heatKernel (2 * s) (0 - (e m : Plane)) =
        (4 * Real.pi * s)⁻¹ * (f (m 0) * f (m 1)) := by
    rw [zero_sub, heatKernel, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hc (i : Fin 2) : (e m : Plane) i = a * (m i : ℝ) := rfl
    rw [hc, hc]
    simp only [f, ← Real.exp_add]
    congr 2
    · ring
    · dsimp [b]
      field_simp
      ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  change _ * (∑' z : ℤ × ℤ, f z.1 * f z.2) = _ * (∑' k : ℤ, f k) ^ 2
  rw [← tsum_mul_tsum_of_summable_norm hsum.norm hsum.norm, sq]

public theorem resolvent_periodize_heat_zero_le {l : ℝ≥0∞} (hl : l.toReal ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    periodize l (heatKernel (2 * s)) 0 ≤
      1 / (4 * Real.pi * s) + 1 / (l.toReal * Real.sqrt (Real.pi * s)) + 1 / l.toReal ^ 2 := by
  let a := l.toReal
  let u := Real.sqrt (Real.pi * s)
  have ha : 0 < a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hl)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = Real.pi * s := Real.sq_sqrt (by positivity)
  have hb : 0 < a ^ 2 / (4 * s) := by positivity
  have hsum := (resolvent_gaussian_int_sum hb).2
  have hn : 0 ≤ ∑' k : ℤ, Real.exp (-(a ^ 2 / (4 * s)) * (k : ℝ) ^ 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hsqrt : Real.sqrt (Real.pi / (a ^ 2 / (4 * s))) = 2 * u / a := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, hu2]
    field_simp
    ring
  rw [hsqrt] at hsum
  rw [resolvent_periodize_heat_zero_formula hl hs]
  change _ ≤ 1 / (4 * Real.pi * s) + 1 / (a * u) + 1 / a ^ 2
  calc
    _ ≤ (4 * Real.pi * s)⁻¹ * (1 + 2 * u / a) ^ 2 := by gcongr
    _ = _ := by
      rw [show 4 * Real.pi * s = 4 * u ^ 2 by rw [hu2]; ring, inv_eq_one_div]
      field_simp
      ring

public theorem resolvent_periodize_heat_zero_top {s : ℝ} :
    periodize ⊤ (heatKernel (2 * s)) 0 = 1 / (4 * Real.pi * s) := by
  rw [periodize_top, heatKernel]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one, one_div]
  ring_nf

end KPZ
