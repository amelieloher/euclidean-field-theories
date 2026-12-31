module

public import Phi44.Proofs.S9.Extremal.Order
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! Moment bounds for the clipped finite-volume comparison of Lemma 9.2. -/

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44.Proofs.Extremal

open GPPSLimit

/-- Finiteness of the nonnegative exponential integral gives Bochner integrability. -/
public theorem integrable_exp_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ ENNReal.ofReal (Real.exp C)) :
    Integrable (fun x => Real.exp (f x)) μ := by
  have he := (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)).aemeasurable (μ := μ)
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    integrable_toReal_of_lintegral_ne_top he (h.trans_lt ENNReal.ofReal_lt_top).ne

private theorem square_bound {μ : Measure Field} [IsProbabilityMeasure μ] {x : Site} {C : ℝ}
    (h : (∫⁻ φ, ENNReal.ofReal (Real.exp (φ x ^ 2)) ∂μ) ≤ ENNReal.ofReal (Real.exp C)) :
    Integrable (fun φ => φ x ^ 2) μ ∧ (∫ φ, φ x ^ 2 ∂μ) ≤ C := by
  have hm : Measurable (fun φ : Field => φ x ^ 2) := (measurable_pi_apply x).pow_const _
  have he := integrable_exp_of_bound hm h
  have hi : Integrable (fun φ => φ x ^ 2) μ :=
    he.mono' hm.aestronglyMeasurable (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith only [Real.add_one_le_exp (φ x ^ 2)])
  refine ⟨hi, Real.exp_le_exp.mp ?_⟩
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun φ : Field => Set.mem_univ (φ x ^ 2)) hi he
  refine hj.trans ?_
  have hh := ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun _ => Real.exp_nonneg _)
  rw [← hh] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h

/-- The uniform sitewise second-moment bound for tempered Gibbs laws. -/
public theorem tempered_square_bound (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure Field}, IsTemperedGibbs g m 0 μ → ∀ x : Site,
      Integrable (fun φ => φ x ^ 2) μ ∧ (∫ φ, φ x ^ 2 ∂μ) ≤ C := by
  obtain ⟨B, hB, hbound⟩ := tempered_quadratic_exponential hm hg m
  let C := Real.log (B.toReal + 1)
  have hc : 0 ≤ C := Real.log_nonneg (by linarith only [ENNReal.toReal_nonneg (a := B)])
  refine ⟨C, hc, fun {μ} hμ x => ?_⟩
  let : IsProbabilityMeasure μ := hμ.1.1
  apply square_bound ((hbound hμ x).trans ?_)
  rw [show Real.exp C = B.toReal + 1 from Real.exp_log (by positivity)]
  conv_lhs => rw [← ENNReal.ofReal_toReal hB.ne]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

/-- Square integrability gives first-moment integrability. -/
public theorem coordinate_integrable {μ : Measure Field} [IsFiniteMeasure μ] (x : Site)
    (h : Integrable (fun φ => φ x ^ 2) μ) : Integrable (fun φ => φ x) μ :=
  ((integrable_const (1 : ℝ)).add h).mono' (measurable_pi_apply x).aestronglyMeasurable
    (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs]
      change |φ x| ≤ 1 + φ x ^ 2
      nlinarith only [sq_nonneg (|φ x| - 1), sq_abs (φ x)])

private theorem abs_sub_clip_le {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |t - clip R t| ≤ t ^ 2 / R := by
  rw [le_div_iff₀ hR]
  rcases le_or_gt t (-R) with ht | ht
  · have hh : t ≤ R := by linarith only [ht, hR]
    rw [clip, min_eq_right hh, max_eq_left ht, abs_of_nonpos (sub_nonpos.mpr ht)]
    nlinarith only [sq_nonneg (t + R), mul_nonpos_of_nonpos_of_nonneg (show t + R ≤ 0 by linarith) hR.le]
  · rcases le_or_gt R t with ht' | ht'
    · rw [clip, min_eq_left ht', max_eq_right (by linarith only [hR] : -R ≤ R),
        abs_of_nonneg (sub_nonneg.mpr ht')]
      nlinarith only [sq_nonneg (t - R), mul_nonneg (sub_nonneg.mpr ht') hR.le]
    · rw [clip, min_eq_right ht'.le, max_eq_right ht.le, sub_self, abs_zero, zero_mul]
      exact sq_nonneg _

private theorem clip_mean_error {μ : Measure Field} [IsFiniteMeasure μ] (x : Site)
    (hi : Integrable (fun φ => φ x ^ 2) μ) {R : ℝ} (hR : 0 < R) :
    |(∫ φ, φ x ∂μ) - (∫ φ, clip R (φ x) ∂μ)| ≤ (∫ φ, φ x ^ 2 ∂μ) / R := by
  have hc : Integrable (fun φ => clip R (φ x)) μ :=
    Integrable.of_bound ((clip_continuous R).measurable.comp
      (measurable_pi_apply x)).aestronglyMeasurable R
      (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact abs_clip_le hR.le _)
  have h := (coordinate_integrable x hi).sub hc
  rw [← integral_sub (coordinate_integrable x hi) hc, ← integral_div]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono h.abs (hi.div_const _) (fun φ => abs_sub_clip_le hR (φ x))

private theorem plus_square_bound (hm : GibbsMoments.Stmt) {g : ℝ} (hg : 0 < g) (m : ℝ) :
    ∃ C : ℝ, ∀ (r : ℕ) (x : Site), x ∈ box r →
      Integrable (fun φ => φ x ^ 2) (specification g m 0 (box r) (GPPS.plusBoundary r)) ∧
      (∫ φ, φ x ^ 2 ∂specification g m 0 (box r) (GPPS.plusBoundary r)) ≤
        C + (GPPS.plusBoundary r 0) ^ 2 := by
  let Ω : Set (ℝ × ℝ) := {(m, 0)}
  obtain ⟨C, hfin, -⟩ := hm g hg Ω isCompact_singleton
  refine ⟨C, fun r x hx => ?_⟩
  let ρ := GPPS.plusBoundary r 0
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : ExteriorBoundedBy (box r) (GPPS.plusBoundary r) ρ := fun y _ =>
    (abs_of_nonneg (show 0 ≤ GPPS.plusBoundary r y from hρ)).le
  have hD : (SiteData.uniform m 0 : SiteData Site).IsIn Ω :=
    ⟨fun _ => Set.mem_singleton _, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hh := hfin _ hD (box r) {x} (singleton_subset_iff.mpr hx) ρ _ hb
  rw [dataSpecification_uniform] at hh
  let : IsProbabilityMeasure (specification g m 0 (box r) (GPPS.plusBoundary r)) := hh.1
  have hb := hh.2
  simp only [Finset.sum_singleton] at hb
  apply square_bound (hb.trans ?_)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one]
  have hpow : (2⁻¹ : ℝ) ^ distToExterior (box r) x ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_of_le_one_right (sq_nonneg ρ) hpow) C))

private theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp only [box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

private theorem weighted_boundary_tail
    (hm : GibbsMoments.Stmt) {g : ℝ} (hg : 0 < g) {lam : ℝ} {μ : Measure Field}
    (hμ : IsTemperedGibbs g lam 0 μ) :
    Tendsto (fun r : ℕ => (2 * (r : ℝ)) * μ.real (badBoundary r)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := tempered_quadratic_exponential hm hg lam
  have hone (r : ℕ) (x : Site) :
      μ {φ : Field | (r : ℝ) ^ (1 / 4 : ℝ) < |φ x|} ≤
        B * ENNReal.ofReal (Real.exp (-Real.sqrt r)) := by
    let f (φ : Field) := ENNReal.ofReal (Real.exp (φ x ^ 2))
    let a := ENNReal.ofReal (Real.exp (Real.sqrt r))
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hsq : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt r := by
      rw [← Real.rpow_natCast ((r : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
        Real.sqrt_eq_rpow]
      norm_num
    have hs : {φ : Field | (r : ℝ) ^ (1 / 4 : ℝ) < |φ x|} ⊆ {φ | a ≤ f φ} := by
      intro φ hφ
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [← hsq, ← sq_abs (φ x)]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hφ.le _
    have hf : Measurable f := by unfold f; fun_prop
    have hb := meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable ha0 ENNReal.ofReal_ne_top
    refine (measure_mono hs).trans (hb.trans ?_)
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    gcongr
    exact hbound hμ x
  have htail (r : ℕ) : μ.real (badBoundary r) ≤
      ((box (r + 1)).card : ℝ) * B.toReal * Real.exp (-Real.sqrt r) := by
    have hu := (measure_biUnion_finset_le (μ := μ) (box (r + 1))
      (fun x => {φ : Field | (r : ℝ) ^ (1 / 4 : ℝ) < |φ x|})).trans
        (Finset.sum_le_sum fun x _ => hone r x)
    change μ (badBoundary r) ≤ _ at hu
    rw [Finset.sum_const, nsmul_eq_mul] at hu
    have ht : ((box (r + 1)).card : ℝ≥0∞) * (B * ENNReal.ofReal (Real.exp (-Real.sqrt r))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hB.ne ENNReal.ofReal_ne_top)
    have h := ENNReal.toReal_mono ht hu
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have hsqrt := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 10 1 zero_lt_one).comp hsqrt).const_mul
    (2 * 5 ^ 4 * B.toReal)
  simp only [Function.comp_apply, neg_mul, one_mul, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
    ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hc : ((box (r + 1)).card : ℝ) ≤ (5 * (r : ℝ)) ^ 4 := by
    rw [box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hs : (Real.sqrt r) ^ (10 : ℝ) = (r : ℝ) ^ 5 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ (2 * (r : ℝ)) * ((5 * (r : ℝ)) ^ 4 * B.toReal * Real.exp (-Real.sqrt r)) :=
      mul_le_mul_of_nonneg_left ((htail r).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg)
          (Real.exp_nonneg _))) (by positivity)
    _ = _ := by rw [hs, mul_pow]; ring

/-- Uniform in the coordinate, clipping at radius r yields an error tending to zero. -/
public theorem uniform_mean_sandwich (hm : GibbsMoments.Stmt) (hd : DataGibbsIsProbability.Stmt)
    (hfkg : FKGContinuous.Stmt) {g : ℝ} (hg : 0 < g) {m : ℝ}
    {μ : Measure Field} (hμ : IsTemperedGibbs g m 0 μ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop, ∀ x ∈ box r,
      (∫ φ, φ x ∂μ) ≤ (∫ φ, φ x ∂specification g m 0 (box r) (GPPS.plusBoundary r)) + e r := by
  obtain ⟨C, _, hC⟩ := tempered_square_bound hm hg m
  obtain ⟨D, hD⟩ := plus_square_bound hm hg m
  let e (r : ℕ) := (C + D + (GPPS.plusBoundary r 0) ^ 2) / (r : ℝ) +
    (2 * (r : ℝ)) * μ.real (badBoundary r)
  refine ⟨e, ?_, ?_⟩
  · have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hCinv : Tendsto (fun r : ℕ => (C + D) / (r : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hinv.const_mul (C + D)
    have hρinv : Tendsto (fun r : ℕ => (GPPS.plusBoundary r 0) ^ 2 / (r : ℝ)) atTop (𝓝 0) := by
      have hh := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine hh.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs : (GPPS.plusBoundary r 0) ^ 2 = Real.sqrt r := by
        unfold GPPS.plusBoundary
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr'.le, Real.sqrt_eq_rpow]
        norm_num
      change (Real.sqrt r)⁻¹ = _
      rw [hs, inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.2 hr').ne' hr'.ne', one_mul]
      exact (Real.mul_self_sqrt hr'.le).symm
    simpa only [e, add_div, add_zero] using (hCinv.add hρinv).add (weighted_boundary_tail hm hg hμ)
  · let : IsProbabilityMeasure μ := hμ.1.1
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr x hx
    have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    let S : Finset Site := {x}
    let y : S := ⟨x, Finset.mem_singleton_self x⟩
    let F (z : S → ℝ) := clip r (z y)
    have h := upper_sandwich hd hfkg hg m hμ.1 S F ((clip_continuous r).comp (continuous_apply y))
      (fun _ _ hxy => clip_monotone r (hxy y)) (fun _ => abs_clip_le hr'.le _) r
      (singleton_subset_iff.mpr hx)
    let ν := specification g m 0 (box r) (GPPS.plusBoundary r)
    let : IsProbabilityMeasure ν := by
      change IsProbabilityMeasure (specification g m 0 (box r) (GPPS.plusBoundary r))
      rw [← dataSpecification_uniform]
      exact ((hd g hg).1 (SiteData.uniform m 0) _ _).1
    have hμerr := (abs_le.mp (clip_mean_error x (hC hμ x).1 hr')).2
    have hνerr := (abs_le.mp (clip_mean_error x (hD r x hx).1 hr')).1
    change (∫ φ, clip r (φ x) ∂μ) ≤
      (∫ φ, clip r (φ x) ∂ν) + (2 * (r : ℝ)) * μ.real (badBoundary r) at h
    unfold e
    rw [add_div, add_div]
    linarith only [h, hμerr, hνerr, div_le_div_of_nonneg_right (hC hμ x).2 hr'.le,
      div_le_div_of_nonneg_right (hD r x hx).2 hr'.le,
      add_div D ((GPPS.plusBoundary r 0) ^ 2) (r : ℝ)]

end Phi44.Proofs.Extremal
