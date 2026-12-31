module

public import Phi44.Statements.Foundations.P1.LatticeGreen
import Phi44.Proofs.Foundations.Fnd.Walk.Green
import Phi44.Proofs.Foundations.Fnd.Walk.Symbol
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The lattice Green function

The Fourier integral defines the Green function of `−Δ` from paper line 79,
with symbol `ω` from line 171. Decay follows from `e.G0asym` (line 795).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs.BlockGreen

private theorem abs_coord_le_sqrt_sum_sq (p : Fin 4 → ℝ) (i : Fin 4) :
    |p i| ≤ √(∑ j, p j ^ 2) := by
  have hi := Finset.single_le_sum (f := fun j => p j ^ 2)
    (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi

private theorem symbol_eq_dispersion (p : Fin 4 → ℝ) :
    latticeSymbol p = walkDispersion p :=
  (walkDispersion_eq_sum_cos p).symm

private theorem continuous_symbol : Continuous latticeSymbol := by
  unfold latticeSymbol
  fun_prop

private theorem abs_coord_le_pi {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) (i : Fin 4) :
    |p i| ≤ Real.pi :=
  abs_le.mpr ⟨hp.1 i, hp.2 i⟩

private theorem integrable_symbol_inv :
    IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone := by
  have hb : MeasurableSet brillouinZone := measurableSet_Icc
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  have hsub : brillouinZone ⊆ Metric.ball 0 (Real.pi + 1) := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i => ?_) (by linarith)
    simpa only [Real.norm_eq_abs] using abs_coord_le_pi hp i
  have hmodel : IntegrableOn (fun p : Fin 4 → ℝ => (Real.pi ^ 2 / 4) * ‖p‖ ^ (-(2 : ℝ)))
      (Metric.ball 0 (Real.pi + 1)) := by
    apply integrableOn_ball_of_norm_le_rpow (α := (2 : ℝ)) (by simp [hdim]) (by norm_num [hdim])
    · filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity)]
    · exact (by fun_prop : Measurable (fun p : Fin 4 → ℝ =>
        (Real.pi ^ 2 / 4) * ‖p‖ ^ (-(2 : ℝ)))).aestronglyMeasurable
  apply (hmodel.mono_set hsub).mono' continuous_symbol.measurable.inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hb,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : Fin 4 → ℝ))] with p hp hp0
  have hn : ‖p‖ ≤ √(∑ j, p j ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
      simpa only [Real.norm_eq_abs] using abs_coord_le_sqrt_sum_sq p i
  have hsq : ‖p‖ ^ 2 ≤ ∑ j, p j ^ 2 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (p j))]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hc : 0 < 4 / Real.pi ^ 2 := by positivity
  have hl := (mul_le_mul_of_nonneg_left hsq hc.le).trans
    (mul_sum_sq_le_walkDispersion p (abs_coord_le_pi hp))
  change ‖(latticeSymbol p)⁻¹‖ ≤ _
  rw [symbol_eq_dispersion, Real.norm_of_nonneg (inv_nonneg.mpr (walkDispersion_nonneg p))]
  calc
    _ ≤ ((4 / Real.pi ^ 2) * ‖p‖ ^ 2)⁻¹ :=
      inv_anti₀ (mul_pos hc (pow_pos (norm_pos_iff.mpr hp0) _)) hl
    _ = _ := by
      rw [Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, mul_inv, inv_div]

private theorem integrable_green_integrand (x : Site) :
    IntegrableOn (fun p => Real.cos (momentumDot p x) / latticeSymbol p) brillouinZone := by
  have hc : Continuous (fun p => Real.cos (momentumDot p x)) := by
    unfold momentumDot
    fun_prop
  refine integrable_symbol_inv.mono'
    (hc.measurable.div continuous_symbol.measurable).aestronglyMeasurable ?_
  filter_upwards with p
  have hp := inv_nonneg.mpr (symbol_eq_dispersion p ▸ walkDispersion_nonneg p)
  rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_left hp (Real.abs_cos_le_one _)

private theorem momentumDot_add_unit (p : Fin 4 → ℝ) (x : Site) (i : Fin 4) :
    momentumDot p (x + unitVec i) = momentumDot p x + p i := by
  classical
  simp [momentumDot, unitVec, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite]

private theorem momentumDot_sub_unit (p : Fin 4 → ℝ) (x : Site) (i : Fin 4) :
    momentumDot p (x - unitVec i) = momentumDot p x - p i := by
  classical
  simp [momentumDot, unitVec, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
    Pi.single_apply, mul_ite]

private theorem green_laplacian_integral (x : Site) :
    -latticeLaplacian latticeGreen x =
      (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, Real.cos (momentumDot p x) := by
  let f (z : Site) (p : Fin 4 → ℝ) := Real.cos (momentumDot p z) / latticeSymbol p
  let g (i : Fin 4) (p : Fin 4 → ℝ) := 2 * f x p - (f (x + unitVec i) p + f (x - unitVec i) p)
  have hf (z : Site) : IntegrableOn (f z) brillouinZone := integrable_green_integrand z
  have hg (i : Fin 4) : IntegrableOn (g i) brillouinZone :=
    ((hf x).const_mul 2).sub ((hf _).add (hf _))
  rw [latticeLaplacian, ← Finset.sum_neg_distrib]
  calc
    _ = ∑ i : Fin 4, (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, g i p := by
      apply Finset.sum_congr rfl
      intro i _
      have hlin : (∫ p in brillouinZone, g i p) =
          2 * (∫ p in brillouinZone, f x p) -
            ((∫ p in brillouinZone, f (x + unitVec i) p) +
              ∫ p in brillouinZone, f (x - unitVec i) p) :=
        (integral_sub ((hf x).const_mul 2)
          ((hf (x + unitVec i)).add (hf (x - unitVec i)))).trans
            (congrArg₂ (· - ·) (integral_const_mul 2 (f x))
              (integral_add (hf (x + unitVec i)) (hf (x - unitVec i))))
      rw [hlin]
      unfold latticeGreen
      change -((2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, f (x + unitVec i) p) +
        (2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, f (x - unitVec i) p) -
        2 * ((2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, f x p))) = _
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hg i)]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet brillouinZone from measurableSet_Icc),
        ae_restrict_of_ae (Measure.ae_ne volume (0 : Fin 4 → ℝ))] with p hp hp0
      have hw : latticeSymbol p ≠ 0 := by
        rw [symbol_eq_dispersion]
        exact (walkDispersion_pos p (abs_coord_le_pi hp) hp0).ne'
      have hs (i : Fin 4) : g i p = (2 * (1 - Real.cos (p i))) * f x p := by
        simp only [g, f, momentumDot_add_unit, momentumDot_sub_unit, Real.cos_add, Real.cos_sub,
          div_eq_mul_inv]
        ring
      change ∑ i : Fin 4, g i p = _
      simp_rw [hs]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← latticeSymbol]
      exact mul_div_cancel₀ _ hw

private theorem integral_character (n : ℤ) :
    (∫ t in Icc (-Real.pi) Real.pi, Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hn : n = 0
  · subst n
    simp [two_mul]
  · have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [ite_eq_right hn, integral_exp_mul_complex (mul_ne_zero hn' Complex.I_ne_zero)]
    have he : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : (n : ℂ) * Complex.I * (Real.pi : ℂ) =
          (n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) +
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he, sub_self, zero_div]

private theorem integral_cos_momentumDot (x : Site) :
    (∫ p in brillouinZone, Real.cos (momentumDot p x)) =
      if x = 0 then (2 * Real.pi) ^ 4 else 0 := by
  classical
  let f (i : Fin 4) (t : ℝ) := Complex.exp ((x i : ℂ) * Complex.I * (t : ℂ))
  let μ : Measure ℝ := volume.restrict (Icc (-Real.pi) Real.pi)
  have hz : volume.restrict brillouinZone = Measure.pi (fun _ : Fin 4 => μ) := by
    change (Measure.pi fun _ : Fin 4 => volume).restrict brillouinZone = _
    rw [brillouinZone, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  have hf : ∀ i, Integrable (f i) μ := fun i =>
    (show Continuous (f i) by unfold f; fun_prop).continuousOn.integrableOn_Icc
  have hprod (p : Fin 4 → ℝ) :
      ∏ i, f i (p i) = Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
    dsimp only [f]
    rw [← Complex.exp_sum]
    congr 1
    simp only [momentumDot, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hre (p : Fin 4 → ℝ) : RCLike.re (∏ i, f i (p i)) = Real.cos (momentumDot p x) := by
    rw [hprod, RCLike.re_to_complex, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos]
  simp_rw [← hre]
  rw [hz, integral_re (Integrable.fintype_prod hf), integral_fintype_prod_eq_prod]
  simp_rw [show ∀ i, (∫ t, f i t ∂μ) = if x i = 0 then (2 * Real.pi : ℂ) else 0
    from fun i => integral_character (x i)]
  by_cases hx : x = 0
  · subst x
    simp only [Pi.zero_apply, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      RCLike.re_to_complex]
    have hc : (((2 * Real.pi) ^ 4 : ℝ) : ℂ) = (2 * (Real.pi : ℂ)) ^ 4 := by push_cast; rfl
    rw [← hc, Complex.ofReal_re]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi0 : x i ≠ 0 := hi
    rw [ite_eq_right hx, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi0)]
    simp

/-- The Euclidean norm tends to infinity outside finite lattice sets. -/
public theorem block_siteNorm_tendsto_cofinite : Tendsto siteNorm cofinite atTop := by
  refine tendsto_atTop.2 fun R => eventually_cofinite.2 ?_
  let B : ℤ := ⌈R⌉
  have hBox : (univ.pi (fun _ : Fin 4 => Icc (-B) B)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hBox.subset fun x hx i _ => ?_
  have hi : |(x i : ℝ)| ≤ (B : ℝ) :=
    (abs_coord_le_sqrt_sum_sq (fun j => (x j : ℝ)) i).trans
      ((lt_of_not_ge hx).le.trans (Int.le_ceil R))
  have hl : (-B : ℤ) ≤ x i := by exact_mod_cast (abs_le.mp hi).1
  have hu : x i ≤ B := by exact_mod_cast (abs_le.mp hi).2
  exact ⟨hl, hu⟩

private theorem green_tendsto_cofinite : Tendsto latticeGreen cofinite (𝓝 0) := by
  obtain ⟨C, hC⟩ := latticeGreenAsymptotics
  have hInv : Tendsto (fun x : Site => (siteNorm x)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp block_siteNorm_tendsto_cofinite
  have hbound : Tendsto
      (fun x : Site => (4 * Real.pi ^ 2)⁻¹ * ((siteNorm x)⁻¹) ^ 2 +
        C * ((siteNorm x)⁻¹) ^ 4) cofinite (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), mul_zero,
      add_zero] using ((hInv.pow 2).const_mul (4 * Real.pi ^ 2)⁻¹).add ((hInv.pow 4).const_mul C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun x => abs_nonneg (latticeGreen x)) ?_
  filter_upwards [eventually_cofinite_ne (0 : Site)] with x hx
  let a := (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have htri : |latticeGreen x - a + a| ≤ |latticeGreen x - a| + |a| :=
    abs_add_le (latticeGreen x - a) a
  rw [sub_add_cancel, abs_of_nonneg ha] at htri
  calc
    |latticeGreen x| ≤ |latticeGreen x - a| + a := htri
    _ ≤ C / siteNorm x ^ 4 + a := add_le_add_left (hC x hx) a
    _ = _ := by
      dsimp only [a]
      rw [div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow, add_comm]

/-- The reciprocal symbol is integrable, the Green equation holds, and `G₀` decays at infinity. -/
public theorem block_latticeGreenFunction : LatticeGreenFunction.Stmt := by
  refine ⟨integrable_symbol_inv, fun x => ?_, green_tendsto_cofinite⟩
  rw [green_laplacian_integral, integral_cos_momentumDot]
  split_ifs
  · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (by positivity))]
  · rw [mul_zero]

end Phi44.Proofs.BlockGreen
