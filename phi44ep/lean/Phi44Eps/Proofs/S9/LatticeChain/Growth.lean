module

public import Phi44Eps.Proofs.S9.LatticeChain.LatticeKernel
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Observations grow at most linearly

Paper `paper/phi44eps.tex`, line 2999: "because `sup_x E[h_r(x)²] < ∞` … `h_r` almost surely grows at most like a power of `|x|`". Section 9 needs linear growth (line 2728). For this the
second moments do not suffice; here the sixth moments are used. Let `k(x) = z(x) + ∑_y D(x - y) f(y)` with `D ≥ 0` summable, where the sixth moments of `f(y)` and of `z(x)` are bounded. Then
the sixth moments of `k(x)` are bounded, so `∑_x k(x)⁶ (1 + |x|)⁻⁶` is almost surely finite, and `|k(x)| ≤ a (1 + |x|)` (`ae_linearSources`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

/-! ### The weight `(1 + |x|)⁻⁶` -/

private noncomputable def lineWeight (m : ℤ) : ℝ := ((1 + ‖m‖) ^ 2)⁻¹

private theorem lineWeight_nonneg (m : ℤ) : 0 ≤ lineWeight m := by unfold lineWeight; positivity

private theorem summable_lineWeight : Summable lineWeight := by
  have h : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  refine Summable.of_norm_bounded_eventually (g := fun m : ℤ => 1 / (m : ℝ) ^ 2) h ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm' : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
  rw [Real.norm_of_nonneg (lineWeight_nonneg m), one_div, ← sq_abs (m : ℝ), lineWeight, Int.norm_eq_abs]
  gcongr
  linarith

private theorem summable_siteWeight : Summable fun x : Site => ((1 + siteNorm x) ^ 6)⁻¹ := by
  have h := (summable_lineWeight.mul_of_nonneg (summable_lineWeight.mul_of_nonneg summable_lineWeight lineWeight_nonneg lineWeight_nonneg) lineWeight_nonneg
    fun p => mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)).comp_injective (i := fun m : Site => (m 0, m 1, m 2)) (by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2)
  have h0 (x : Site) : 0 ≤ siteNorm x := norm_nonneg _
  refine Summable.of_nonneg_of_le (fun x => by have := h0 x; positivity) (fun x => ?_) h
  simp only [Function.comp_apply, lineWeight, ← mul_inv, Int.norm_eq_abs]
  have h1 := KernelBounds.abs_coord_le_siteNorm x
  calc ((1 + siteNorm x) ^ 6)⁻¹ = ((1 + siteNorm x) ^ 2 * ((1 + siteNorm x) ^ 2 * (1 + siteNorm x) ^ 2))⁻¹ := by ring
    _ ≤ _ := by
      gcongr
      · exact h1 0
      · exact h1 1
      · exact h1 2

/-! ### Sixth moments -/

private theorem sum_pow_six_le {ι : Type*} (B : Finset ι) (w a : ι → ℝ≥0∞) : (∑ i ∈ B, w i * a i) ^ 6 ≤ (∑ i ∈ B, w i) ^ 5 * ∑ i ∈ B, w i * a i ^ 6 := by
  have h := ENNReal.inner_le_weight_mul_Lp_of_nonneg B (p := 6) (by norm_num) w a
  have h1 := pow_le_pow_left₀ zero_le h 6
  refine h1.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have e1 : (1 - (6 : ℝ)⁻¹) * ((6 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  have e2 : (6 : ℝ)⁻¹ * ((6 : ℕ) : ℝ) = 1 := by norm_num
  rw [e1, e2, ENNReal.rpow_one, ENNReal.rpow_natCast]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

private theorem tsum_pow_six_le {ι : Type*} (w a : ι → ℝ≥0∞) : (∑' i, w i * a i) ^ 6 ≤ (∑' i, w i) ^ 5 * ∑' i, w i * a i ^ 6 := by
  have h1 : Tendsto (fun B : Finset ι => (∑ i ∈ B, w i * a i) ^ 6) atTop (𝓝 ((∑' i, w i * a i) ^ 6)) :=
    (ENNReal.continuous_pow 6).continuousAt.tendsto.comp ENNReal.summable.hasSum
  refine le_of_tendsto' h1 fun B => (sum_pow_six_le B w a).trans ?_
  gcongr <;> exact ENNReal.sum_le_tsum B

private theorem add_pow_six_le (a b : ℝ≥0∞) : (a + b) ^ 6 ≤ 2 ^ 5 * (a ^ 6 + b ^ 6) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := ((6 : ℕ) : ℝ)) (by norm_num)
  have e : ((6 : ℕ) : ℝ) - 1 = ((5 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simpa only [ENNReal.rpow_natCast] using h

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}

private theorem measurable_ofReal_abs {f : Ω → ℝ} (hf : Measurable f) : Measurable fun x => ENNReal.ofReal |f x| :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)

/-- The sums `∑_y D(x - y) f(y)` converge absolutely, almost surely for all `x`. -/
theorem ae_summable {D : Site → ℝ} (hD : ∀ x, 0 ≤ D x) (hDs : Summable D) {f : Ω → Field} (hf : Measurable f) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hfA : ∀ y, ∫⁻ ω, ENNReal.ofReal |f ω y| ∂Q ≤ A) : ∀ᵐ ω ∂Q, ∀ x, Summable fun y => D (x - y) * f ω y := by
  refine ae_all_iff.2 fun x => ?_
  have hm (y : Site) : Measurable fun ω => ENNReal.ofReal |f ω y| := measurable_ofReal_abs ((measurable_pi_apply y).comp hf)
  have hDx : Summable fun y => D (x - y) := (Equiv.subLeft x).summable_iff.2 hDs
  have h1 : ∫⁻ ω, ∑' y, ENNReal.ofReal (D (x - y)) * ENNReal.ofReal |f ω y| ∂Q ≠ ⊤ := by
    rw [lintegral_tsum fun y => ((hm y).const_mul _).aemeasurable]
    refine ((ENNReal.tsum_le_tsum fun y => (lintegral_const_mul _ (hm y)).trans_le (mul_le_mul_right (hfA y) _)).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hDx.tsum_ofReal_lt_top hA.lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun y => (hm y).const_mul _) h1] with ω hω
  refine Summable.of_abs ((ENNReal.summable_toReal hω.ne).congr fun y => ?_)
  rw [← ENNReal.ofReal_mul (hD _), ENNReal.toReal_ofReal (mul_nonneg (hD _) (abs_nonneg _)), abs_mul, abs_of_nonneg (hD _)]

/-- **Linear growth of the observations** (line 2999). -/
theorem ae_linearSources {D : Site → ℝ} (hD : ∀ x, 0 ≤ D x) (hDs : Summable D) {f z : Ω → Field} (hf : Measurable f) (hz : Measurable z) {A B : ℝ≥0∞} (hA : A ≠ ⊤)
    (hB : B ≠ ⊤) (hfA : ∀ y, ∫⁻ ω, ENNReal.ofReal |f ω y| ^ 6 ∂Q ≤ A) (hzB : ∀ x, ∫⁻ ω, ENNReal.ofReal |z ω x| ^ 6 ∂Q ≤ B) :
    ∀ᵐ ω ∂Q, (fun x => z ω x + ∑' y, D (x - y) * f ω y) ∈ linearSources := by
  have hmf (y : Site) : Measurable fun ω => ENNReal.ofReal |f ω y| := measurable_ofReal_abs ((measurable_pi_apply y).comp hf)
  have hmz (x : Site) : Measurable fun ω => ENNReal.ofReal |z ω x| := measurable_ofReal_abs ((measurable_pi_apply x).comp hz)
  let m : ℝ≥0∞ := ∑' y, ENNReal.ofReal (D y)
  have hm : m ≠ ⊤ := hDs.tsum_ofReal_lt_top.ne
  have hmx (x : Site) : ∑' y, ENNReal.ofReal (D (x - y)) = m := (Equiv.subLeft x).tsum_eq fun y => ENNReal.ofReal (D y)
  -- a bound for the sixth power, whose mean is bounded uniformly in `x`
  let u : Site → Ω → ℝ≥0∞ := fun x ω => 2 ^ 5 * (ENNReal.ofReal |z ω x| ^ 6 + m ^ 5 * ∑' y, ENNReal.ofReal (D (x - y)) * ENNReal.ofReal |f ω y| ^ 6)
  have hu (x : Site) (ω : Ω) : ENNReal.ofReal |z ω x + ∑' y, D (x - y) * f ω y| ^ 6 ≤ u x ω := by
    have h1 : ENNReal.ofReal |z ω x + ∑' y, D (x - y) * f ω y| ≤ ENNReal.ofReal |z ω x| + ∑' y, ENNReal.ofReal (D (x - y)) * ENNReal.ofReal |f ω y| := by
      refine ((ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))).trans ?_
      gcongr
      have h2 := enorm_tsum_le_tsum_enorm (f := fun y => D (x - y) * f ω y)
      simp only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hD _), ENNReal.ofReal_mul (hD _)] at h2
      exact h2
    refine (pow_le_pow_left₀ zero_le h1 6).trans ((add_pow_six_le _ _).trans (mul_le_mul_right (add_le_add le_rfl ?_) _))
    rw [← hmx x]
    exact tsum_pow_six_le _ _
  have hum (x : Site) : Measurable (u x) := (((hmz x).pow_const 6).add ((Measurable.tsum fun y => ((hmf y).pow_const 6).const_mul _).const_mul _)).const_mul _
  let K : ℝ≥0∞ := 2 ^ 5 * (B + m ^ 5 * (m * A))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hB, ENNReal.mul_ne_top (ENNReal.pow_ne_top hm) (ENNReal.mul_ne_top hm hA)⟩)
  have huK (x : Site) : ∫⁻ ω, u x ω ∂Q ≤ K := by
    have h1 : Measurable fun ω => ∑' y, ENNReal.ofReal (D (x - y)) * ENNReal.ofReal |f ω y| ^ 6 := Measurable.tsum fun y => ((hmf y).pow_const 6).const_mul _
    simp only [u]
    rw [lintegral_const_mul _ (((hmz x).pow_const 6).fun_add (h1.const_mul _)), lintegral_add_left ((hmz x).pow_const 6), lintegral_const_mul _ h1,
      lintegral_tsum fun y => (((hmf y).pow_const 6).const_mul _).aemeasurable]
    refine mul_le_mul_right (add_le_add (hzB x) (mul_le_mul_right ?_ _)) _
    rw [← hmx x, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun y => (lintegral_const_mul _ ((hmf y).pow_const 6)).trans_le (mul_le_mul_right (hfA y) _)
  have hc : ∑' x : Site, ENNReal.ofReal ((1 + siteNorm x) ^ 6)⁻¹ ≠ ⊤ := summable_siteWeight.tsum_ofReal_lt_top.ne
  have hS : ∫⁻ ω, ∑' x : Site, ENNReal.ofReal ((1 + siteNorm x) ^ 6)⁻¹ * u x ω ∂Q ≠ ⊤ := by
    rw [lintegral_tsum fun x => ((hum x).const_mul _).aemeasurable]
    refine ((ENNReal.tsum_le_tsum fun x => (lintegral_const_mul _ (hum x)).trans_le (mul_le_mul_right (huK x) _)).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hc.lt_top hK.lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun x => (hum x).const_mul _) hS] with ω hω
  set S := ∑' x : Site, ENNReal.ofReal ((1 + siteNorm x) ^ 6)⁻¹ * u x ω
  refine ⟨1 + S.toReal, fun x => ?_⟩
  set k := z ω x + ∑' y, D (x - y) * f ω y with hk
  have hw : 0 < 1 + siteNorm x := by have : 0 ≤ siteNorm x := norm_nonneg _; linarith
  have h1 : ENNReal.ofReal (((1 + siteNorm x) ^ 6)⁻¹ * |k| ^ 6) ≤ S := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (abs_nonneg _)]
    exact (mul_le_mul_right (hu x ω) _).trans (ENNReal.le_tsum (f := fun x : Site => ENNReal.ofReal ((1 + siteNorm x) ^ 6)⁻¹ * u x ω) x)
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 h1
  have h3 : (|k| / (1 + siteNorm x)) ^ 6 ≤ S.toReal := by
    rw [div_pow, div_eq_inv_mul]
    exact h2
  have h4 : |k| / (1 + siteNorm x) ≤ 1 + S.toReal := by
    by_contra h
    push Not at h
    have h5 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
    have h6 : |k| / (1 + siteNorm x) ≤ (|k| / (1 + siteNorm x)) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  rw [pow_one]
  exact (div_le_iff₀ hw).1 h4

end Phi44Eps.Proofs.LatticeChain
