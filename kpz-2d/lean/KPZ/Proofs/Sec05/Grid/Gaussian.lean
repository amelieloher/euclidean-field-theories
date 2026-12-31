module

public import KPZ.Proofs.Sec05.Grid.Cyclic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import KPZ.Proofs.Common.GaussianKernels

/-!
# The Gaussian cell estimate

A pair close on the torus admits a short integer offset of its cyclic
cell labels. Bound the Gaussian by a summable family of weights indexed
by these offsets, and apply Cauchy–Schwarz to each translated sum.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace KPZ

public theorem grid_gaussian_le_energy {a : ℝ} (ha : 0 < a) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {l : ℝ≥0∞}, 0 < l.toReal → ∀ {h : ℝ}, 0 < h →
      ∀ {N : ℕ} [NeZero N], a * h ≤ l.toReal / N →
      ∀ A : Measure Plane, IsFiniteMeasure A →
      (∫ y, ∫ z, Real.exp (-torusNorm l (y - z) ^ 2 / (16 * h ^ 2)) ∂A ∂A) ≤
        G * ∑ i : Fin 2 → ZMod N, (A.real (gridCell l N i)) ^ 2 := by
  let f (k : ℤ) := Real.exp (-(a ^ 2 / 64) * (k : ℝ) ^ 2)
  have hf : Summable f := KPZ.summable_int_gaussian (by positivity)
  let w (v : Fin 2 → ℤ) := Real.exp (a ^ 2 / 4) * (f (v 0) * f (v 1))
  have hw : Summable w := ((finTwoArrowEquiv ℤ).summable_iff.mpr
    (summable_mul_of_summable_norm hf.norm hf.norm)).mul_left _
  have hw₀ (v) : 0 ≤ w v := by positivity
  refine ⟨∑' v, w v, tsum_nonneg hw₀, ?_⟩
  intro l hl h hh N hN hs A hA
  let s := l.toReal / N
  have hs₀ : 0 < s := div_pos hl (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  let T := Fin 2 → ZMod N
  let e (v : Fin 2 → ℤ) : T := fun i => v i
  let S (v : Fin 2 → ℤ) :=
    ⋃ i : T, gridCell l N (i + e v) ×ˢ gridCell l N i
  let Q : ℝ := ∑ i : T, (A.real (gridCell l N i)) ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let F (p : Plane × Plane) := Real.exp (-torusNorm l (p.1 - p.2) ^ 2 / (16 * h ^ 2))
  have hS (v) : MeasurableSet (S v) :=
    MeasurableSet.iUnion fun i => (gridCell_measurable l N _).prod (gridCell_measurable l N i)
  have hterm (v : Fin 2 → ℤ) : (A.prod A).real (S v) ≤ Q := by
    let m (i : T) := A.real (gridCell l N i)
    have heq : (∑ i : T, m (i + e v) ^ 2) = Q :=
      Equiv.sum_comp (Equiv.addRight (e v)) (fun i => m i ^ 2)
    calc
      _ ≤ ∑ i : T, (A.prod A).real (gridCell l N (i + e v) ×ˢ gridCell l N i) := by
        simpa only [S, Finset.mem_univ, Set.iUnion_true] using
          measureReal_biUnion_finset_le (μ := A.prod A) (Finset.univ : Finset T)
            (fun i => gridCell l N (i + e v) ×ˢ gridCell l N i)
      _ = ∑ i : T, m (i + e v) * m i := by simp only [m, measureReal_prod_prod]
      _ ≤ Q := by
        apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg) hQ).mp
        calc
          _ ≤ (∑ i : T, m (i + e v) ^ 2) * Q :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = Q ^ 2 := by rw [heq, sq]
  let W (v : Fin 2 → ℤ) : Plane × Plane → ℝ≥0∞ :=
    (S v).indicator fun _ => ENNReal.ofReal (w v)
  have hW (v) : Measurable (W v) := measurable_const.indicator (hS v)
  have hdom (p : Plane × Plane) : ENNReal.ofReal (F p) ≤ ∑' v, W v p := by
    let d := torusNorm l (p.1 - p.2)
    have hd : 0 ≤ d := Metric.infDist_nonneg
    obtain ⟨m, hm⟩ := gridIndex_near hl (Nat.pos_of_ne_zero (NeZero.ne N))
      (show d < d + s from lt_add_of_pos_right d hs₀)
    let v : Fin 2 → ℤ := fun i => gridIndex l N p.1 i - gridIndex l N p.2 i - (N : ℤ) * m i
    have hv (i : Fin 2) : |(v i : ℝ)| < d / s + 2 := by
      have hh := hm i
      change |(v i : ℝ)| < (d + s) / s + 1 at hh
      rwa [add_div, div_self hs₀.ne', add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] at hh
    have hmem : p ∈ S v := by
      refine Set.mem_iUnion.mpr ⟨gridCyclic l N p.2, ?_, rfl⟩
      change gridCyclic l N p.1 = gridCyclic l N p.2 + e v
      ext i
      change (gridIndex l N p.1 i : ZMod N) =
        (gridIndex l N p.2 i : ZMod N) + (v i : ZMod N)
      push_cast [v]
      rw [ZMod.natCast_self, zero_mul, sub_zero]
      abel
    refine (ENNReal.ofReal_le_ofReal ?_).trans (show ENNReal.ofReal (w v) ≤ ∑' v, W v p by
      rw [← Set.indicator_of_mem hmem (fun _ => ENNReal.ofReal (w v))]
      exact ENNReal.le_tsum (f := fun u => W u p) v)
    dsimp only [F, w, f]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht : 0 ≤ d / s := div_nonneg hd hs₀.le
    have hi (i : Fin 2) : (v i : ℝ) ^ 2 ≤ 2 * (d / s) ^ 2 + 8 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hv i).le 2
      rw [sq_abs] at hh
      nlinarith only [hh, sq_nonneg (d / s - 2)]
    have hratio : a * (d / s) ≤ d / h := by
      rw [← mul_div_assoc, div_le_div_iff₀ hs₀ hh]
      simpa only [mul_assoc, mul_comm a d] using mul_le_mul_of_nonneg_left hs hd
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ a * (d / s)) hratio 2
    rw [mul_pow] at hsq
    change -d ^ 2 / (16 * h ^ 2) ≤ _
    rw [show -d ^ 2 / (16 * h ^ 2) = -(d / h) ^ 2 / 16 by
      rw [div_pow]; ring]
    nlinarith only [hsq, mul_le_mul_of_nonneg_left (hi 0) (sq_nonneg a),
      mul_le_mul_of_nonneg_left (hi 1) (sq_nonneg a)]
  have hF : Integrable F (A.prod A) := by
    have hc : Continuous (torusNorm l) := Metric.continuous_infDist_pt (lattice l)
    have hm : Continuous F := by
      dsimp only [F]
      exact Real.continuous_exp.comp (((hc.comp (continuous_fst.sub continuous_snd)).pow 2).neg.div_const _)
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hb : (∫⁻ p, ENNReal.ofReal (F p) ∂A.prod A) ≤ ENNReal.ofReal ((∑' v, w v) * Q) := by
    refine (lintegral_mono hdom).trans ?_
    rw [lintegral_tsum (fun v => (hW v).aemeasurable)]
    calc
      _ ≤ ∑' v, ENNReal.ofReal (w v * Q) := by
        apply ENNReal.tsum_le_tsum
        intro v
        dsimp only [W]
        rw [lintegral_indicator_const (hS v), ENNReal.ofReal_mul (hw₀ v),
          ofReal_measureReal (measure_ne_top (A.prod A) (S v)) |>.symm]
        gcongr
        exact hterm v
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => mul_nonneg (hw₀ v) hQ)
          (hw.mul_right Q), tsum_mul_right]
  rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun _ => (Real.exp_pos _).le),
    integral_prod F hF] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg hw₀) hQ)).mp hb

end KPZ
