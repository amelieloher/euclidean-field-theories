module

public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.Foundations.Fnd.Contour
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Absolute convergence of periodic row symbols

An entire periodic numerator divided by an entire periodic denominator
nonzero on the real box gives a holomorphic quotient in a strip.
The contour shift of lines 660–663 gives summable Fourier coefficients.
-/

open Complex MeasureTheory Set
open scoped Pointwise Topology

namespace Phi44.Proofs

private noncomputable def circleProjection (t : Fin 4 → ℝ) : UnitAddTorus (Fin 4) :=
  fun i => (t i : UnitAddCircle)

private theorem circleProjection_quotient : Topology.IsQuotientMap circleProjection := by
  let f : Fin 4 → ℝ → UnitAddCircle := fun _ t => (t : UnitAddCircle)
  have hf (i : Fin 4) : IsOpenQuotientMap (f i) :=
    ⟨Quotient.mk_surjective, AddCircle.continuous_mk' 1, QuotientAddGroup.isOpenMap_coe⟩
  exact (IsOpenQuotientMap.piMap hf).isQuotientMap

private theorem periodic_translate (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (t : Fin 4 → ℝ) (v : Site) :
    h (fun i => 2 * Real.pi * (t i + v i)) = h (fun i => 2 * Real.pi * t i) := by
  classical
  have hp' (q : Fin 4 → ℝ) (i : Fin 4) (m : ℤ) :
      h (Function.update q i (q i + (m : ℝ) * (2 * Real.pi))) = h q := by
    have H : Function.Periodic (fun u => h (Function.update q i u)) (2 * Real.pi) := by
      intro u
      simpa only [Function.update_self, Function.update_idem] using hp (Function.update q i u) i
    simpa only [Function.update_eq_self] using (H.int_mul m) (q i)
  have H (s : Finset (Fin 4)) :
      h (fun i => if i ∈ s then 2 * Real.pi * (t i + v i) else 2 * Real.pi * t i) =
        h (fun i => 2 * Real.pi * t i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert i s hi ih =>
      rw [← ih]
      convert hp' (fun k => if k ∈ s then 2 * Real.pi * (t k + v k) else 2 * Real.pi * t k) i (v i) using 2
      ext k
      by_cases hk : k = i
      · subst k
        simp only [Finset.mem_insert, true_or, ite_true, Function.update_self, hi, ite_false]
        ring
      · simp only [Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using H Finset.univ

private noncomputable def periodicOnCircle (h : (Fin 4 → ℝ) → ℂ) : UnitAddTorus (Fin 4) → ℂ :=
  fun x => h ((2 * Real.pi) • (circleProjection_quotient.surjective.hasRightInverse.choose x))

private theorem periodicOnCircle_apply (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) (t : Fin 4 → ℝ) :
    periodicOnCircle h (circleProjection t) = h ((2 * Real.pi) • t) := by
  let u := circleProjection_quotient.surjective.hasRightInverse.choose (circleProjection t)
  have hu : circleProjection u = circleProjection t :=
    circleProjection_quotient.surjective.hasRightInverse.choose_spec _
  have hx (i : Fin 4) : ∃ n : ℤ, (n : ℝ) = u i - t i := by
    have hi : ((u i - t i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, show (u i : UnitAddCircle) = (t i : UnitAddCircle) from congrFun hu i, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hi
  choose v hv using hx
  have hu' : u = fun i => t i + v i := by ext i; rw [hv]; ring
  change h ((2 * Real.pi) • u) = _
  rw [hu']
  exact periodic_translate h hp t v

private theorem continuous_periodicOnCircle (h : (Fin 4 → ℝ) → ℂ) (hc : Continuous h)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) :
    Continuous (periodicOnCircle h) := by
  apply circleProjection_quotient.continuous_iff.mpr
  simpa only [Function.comp_def, periodicOnCircle_apply h hp, Pi.smul_apply, id_eq] using hc.comp
    (continuous_id.const_smul (2 * Real.pi) : Continuous (fun t : Fin 4 → ℝ => (2 * Real.pi) • t))

private theorem mFourier_at_projection (w : Site) (t : Fin 4 → ℝ) :
    UnitAddTorus.mFourier w (circleProjection t) =
      exp (momentumDot ((2 * Real.pi) • t) w * I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, circleProjection, fourier_coe_apply,
    Complex.exp_sum, momentumDot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem periodicCoeff (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (z : Site) : UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z) = fourierCoeff4 h z := by
  let a : Fin 4 → ℝ := fun _ => -(1 / 2)
  let F : (Fin 4 → ℝ) → ℂ := fun q => h q * exp (momentumDot q z * I)
  have hbox : {x : Fin 4 → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)} = Set.univ.pi
      (fun i => Ioc (a i) (-a i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioc, a]
    have ha' : -(1 / 2 : ℝ) + 1 = -(-(1 / 2)) := by norm_num
    simp only [ha']
  have hscale : (2 * Real.pi) • Icc a (-a) = brillouinZone := by
    have hp' : 0 < 2 * Real.pi := by positivity
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hp'.ne']
    change (a ≤ (2 * Real.pi)⁻¹ • x ∧ (2 * Real.pi)⁻¹ • x ≤ -a) ↔
      (∀ i, -Real.pi ≤ x i) ∧ (∀ i, x i ≤ Real.pi)
    simp only [Pi.le_def, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, a, inv_mul_eq_div]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨fun i => by have hi := (le_div_iff₀ hp').mp (hl i); linarith,
        fun i => by have hi := (div_le_iff₀ hp').mp (hu i); linarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨fun i => (le_div_iff₀ hp').mpr (by linarith [hl i]),
        fun i => (div_le_iff₀ hp').mpr (by linarith [hu i])⟩
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ a]
  simp only [neg_neg]
  change (∫ x in _, UnitAddTorus.mFourier z (circleProjection x) • periodicOnCircle h (circleProjection x)) = _
  simp_rw [mFourier_at_projection, periodicOnCircle_apply h hp, smul_eq_mul, mul_comm (exp _)]
  change (∫ x in _, F ((2 * Real.pi) • x)) = _
  have hbox' : Set.univ.pi (fun i => Ioc (a i) (-a i)) =ᵐ[volume] Icc a (-a) :=
    Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)
  rw [hbox, setIntegral_congr_set hbox',
    Measure.setIntegral_comp_smul_of_pos volume F _ (by positivity), hscale]
  simp only [Module.finrank_pi, Fintype.card_fin, fourierCoeff4, F, Complex.real_smul, inv_pow]

private theorem periodicFourier_inversion (h : (Fin 4 → ℝ) → ℂ) (hc : Continuous h)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (hs : Summable (fun z : Site => ‖fourierCoeff4 h z‖)) (t : Fin 4 → ℝ) :
    HasSum (fun z : Site => fourierCoeff4 h z * exp (-(momentumDot ((2 * Real.pi) • t) z * I)))
      (h ((2 * Real.pi) • t)) := by
  let f : C(UnitAddTorus (Fin 4), ℂ) := ⟨periodicOnCircle h, continuous_periodicOnCircle h hc hp⟩
  have hs' : Summable (UnitAddTorus.mFourierCoeff f) := by
    apply (Equiv.neg Site).summable_iff.mp
    change Summable (fun z : Site => UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z))
    simpa only [periodicCoeff h hp] using hs.of_norm
  have H := ((Equiv.neg Site).hasSum_iff).mpr
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (circleProjection t))
  change HasSum (fun z : Site => UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z) •
    UnitAddTorus.mFourier (-z) (circleProjection t)) (periodicOnCircle h (circleProjection t)) at H
  rw [periodicOnCircle_apply h hp] at H
  refine H.congr_fun fun z => ?_
  rw [periodicCoeff h hp, mFourier_at_projection, smul_eq_mul]
  congr 2
  simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, neg_mul]

private theorem ref_exp_int_summable {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℤ => Real.exp (-r * |(k : ℝ)|) := by
  have he : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hn := summable_geometric_of_lt_one (Real.exp_pos _).le he
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hn.congr fun k => ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_nat_mul, mul_comm]
  · refine hn.congr fun k => ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      ← Real.exp_nat_mul, mul_comm]

private theorem ref_exp_pi_summable {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Summable fun z : Fin d → ℤ => Real.exp (-r * ∑ k, |(z k : ℝ)|) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have h := (ref_exp_int_summable hr).mul_of_nonneg ih
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine e.summable_iff.mp (h.congr ?_)
    intro z
    have he (k : Fin (d + 1)) : e z k = Fin.cons (α := fun _ : Fin (d + 1) => ℤ) z.1 z.2 k := rfl
    simp only [Function.comp_apply, he, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_add, Real.exp_add]

/-- An exponential in the four-dimensional graph norm is summable. -/
private theorem l1_exp_summable {r : ℝ} (hr : 0 < r) :
    Summable (fun z : Site => Real.exp (-r * l1Site z)) :=
  ref_exp_pi_summable hr 4


private theorem embedBox : momentumBox = brillouinZone := by
  rw [momentumBox, brillouinZone, Set.pi_univ_Icc]

private theorem reduce_complex (q : Fin 4 → ℂ) :
    ∃ p ∈ momentumBox, ∃ v : Site,
      q = fun j => shiftedMomentum p (fun i => (q i).im) j + (v j : ℂ) * (2 * Real.pi) := by
  have hh : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  let p (j : Fin 4) := toIcoMod hh (-Real.pi) (q j).re
  let v (j : Fin 4) := toIcoDiv hh (-Real.pi) (q j).re
  refine ⟨p, fun j _ => ?_, v, funext fun j => ?_⟩
  · have hq := toIcoMod_mem_Ico hh (-Real.pi) (q j).re
    exact ⟨hq.1, hq.2.le.trans_eq (by ring)⟩
  · apply Complex.ext
    · simp [shiftedMomentum, Complex.mul_re]
      simpa only [p, v, zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hh (-Real.pi) (q j).re).symm
    · simp [shiftedMomentum, Complex.mul_im]

private theorem translate_complex (H : (Fin 4 → ℂ) → ℂ)
    (hH : ∀ q j, H (Function.update q j (q j + 2 * Real.pi)) = H q)
    (q : Fin 4 → ℂ) (v : Site) :
    H (fun j => q j + (v j : ℂ) * (2 * Real.pi)) = H q := by
  classical
  have hp (p : Fin 4 → ℂ) (j : Fin 4) :
      Function.Periodic (fun w => H (Function.update p j w)) (2 * Real.pi : ℂ) := by
    intro w
    simpa only [Function.update_idem, Function.update_self] using hH (Function.update p j w) j
  have h (s : Finset (Fin 4)) :
      H (fun j => if j ∈ s then q j + (v j : ℂ) * (2 * Real.pi) else q j) = H q := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert j s hj ih =>
      rw [← ih]
      convert (hp (fun k => if k ∈ s then q k + (v k : ℂ) * (2 * Real.pi) else q k) j).int_mul
        (v j) (q j) using 2
      · funext k
        by_cases hk : k = j
        · subst k
          simp
        · simp [Finset.mem_insert, hk]
      · funext k
        by_cases hk : k = j
        · subst k
          simp [hj]
        · simp [Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using h Finset.univ

private theorem abs_summable_and_reconstruct (H N : (Fin 4 → ℂ) → ℂ)
    (hdH : Differentiable ℂ H) (hdN : Differentiable ℂ N)
    (hpH : ∀ q j, H (Function.update q j (q j + 2 * Real.pi)) = H q)
    (hpN : ∀ q j, N (Function.update q j (q j + 2 * Real.pi)) = N q)
    (hH : ∀ q ∈ momentumBox, H (fun j => (q j : ℂ)) ≠ 0) :
    let F (q : Fin 4 → ℝ) := N (fun j => (q j : ℂ)) / H (fun j => (q j : ℂ))
    Summable (fun z : Site => ‖fourierCoeff4 F z‖) ∧
      ∀ q : Fin 4 → ℝ, HasSum (fun z : Site => fourierCoeff4 F z *
        exp (-(momentumDot q z * I))) (F q) := by
  dsimp only
  let e (q : Fin 4 → ℝ) : Fin 4 → ℂ := fun j => q j
  let Z := e '' momentumBox
  let G (q : Fin 4 → ℂ) := N q / H q
  let F (q : Fin 4 → ℝ) := G (e q)
  have he : Continuous e := continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)
  have hZ : IsCompact Z := (isCompact_univ_pi fun _ => isCompact_Icc).image he
  let U := {q : Fin 4 → ℂ | H q ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hdH.continuous continuous_const
  have hZU : Z ⊆ U := by rintro _ ⟨q, hq, rfl⟩; exact hH q hq
  obtain ⟨δ, hδ, hnear⟩ := hZ.exists_thickening_subset_open hU hZU
  let ρ := δ / 4
  have hρ : 0 < ρ := by positivity
  have hρδ : 2 * ρ < δ := by dsimp [ρ]; linarith
  have hdist (q q' : Fin 4 → ℝ) (hq : q ∈ momentumBox) (hq' : ∀ j, |q' j| ≤ 2 * ρ) :
      shiftedMomentum q q' ∈ Metric.thickening δ Z := by
    refine Metric.mem_thickening_iff.mpr ⟨e q, ⟨q, hq, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr _) hρδ
    intro j
    simp only [Pi.sub_apply, shiftedMomentum, e, add_sub_cancel_left, norm_mul, norm_real, norm_I,
      mul_one, Real.norm_eq_abs]
    exact hq' j
  have hnz (q) (hq : q ∈ complexStrip (2 * ρ)) : H q ≠ 0 := by
    obtain ⟨p, hp, v, hv⟩ := reduce_complex q
    conv_lhs => rw [hv, translate_complex H hpH]
    exact hnear (hdist _ _ hp fun j => (hq j).le)
  have hdG : DifferentiableOn ℂ G (complexStrip (2 * ρ)) := by
    unfold G
    simp only [div_eq_mul_inv]
    exact hdN.differentiableOn.mul (hdH.differentiableOn.inv hnz)
  have hpG (q j) : G (Function.update q j (q j + 2 * Real.pi)) = G q := by
    unfold G
    rw [hpH, hpN]
  let K := (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => shiftedMomentum z.1 z.2)
    '' (brillouinZone ×ˢ Set.pi Set.univ (fun _ : Fin 4 => Icc (-ρ) ρ))
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).image
    (continuous_pi fun j => by
      unfold shiftedMomentum
      fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨q, q'⟩, ⟨hq, hq'⟩, rfl⟩
    refine hnear (hdist _ _ (by rwa [embedBox]) fun j => ?_)
    exact (abs_le.mpr (hq' j (Set.mem_univ _))).trans (by linarith)
  have hcG : ContinuousOn G U := hdN.continuous.continuousOn.div hdH.continuous.continuousOn fun _ h => h
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hcG.mono hKU)
  let A := (2 * Real.pi)⁻¹ ^ 4 * (volume.real brillouinZone * B)
  have hA (q' : Fin 4 → ℝ) (hq' : ∀ j, |q' j| ≤ ρ) :
      (2 * Real.pi)⁻¹ ^ 4 * (∫ q in brillouinZone, ‖G (shiftedMomentum q q')‖) ≤ A := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hC : ContinuousOn (fun q => G (shiftedMomentum q q')) brillouinZone := by
      apply hcG.comp (continuous_pi fun j => by unfold shiftedMomentum; fun_prop).continuousOn
      intro q hq
      exact hKU ⟨(q, q'), ⟨hq, fun j _ => abs_le.mp (hq' j)⟩, rfl⟩
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (hC.norm.integrableOn_compact isCompact_Icc)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      (fun q hq => hB _ ⟨(q, q'), ⟨hq, fun j _ => abs_le.mp (hq' j)⟩, rfl⟩)
  have hdecay := (contourShiftPeriodic ρ G hρ hdG (fun q _ j => hpG q j)).2 A hA
  have hs : Summable (fun z : Site => ‖fourierCoeff4 F z‖) := by
    apply ((l1_exp_summable hρ).mul_right A).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    simpa only [neg_mul] using hdecay z
  have hcF : Continuous F := by
    refine (hdN.continuous.comp he).div (hdH.continuous.comp he) fun q => ?_
    have hq : e q ∈ complexStrip (2 * ρ) := by
      intro j
      simp only [e, ofReal_im, abs_zero]
      positivity
    exact hnz _ hq
  have hpF (q : Fin 4 → ℝ) (j : Fin 4) : F (Function.update q j (q j + 2 * Real.pi)) = F q := by
    have hu : e (Function.update q j (q j + 2 * Real.pi)) =
        Function.update (e q) j (e q j + 2 * Real.pi) := by
      funext i
      by_cases hi : i = j <;> simp [e, hi]
    exact congrArg G hu |>.trans (hpG _ _)
  refine ⟨hs, fun q => ?_⟩
  let u := (2 * Real.pi)⁻¹ • q
  have hu : (2 * Real.pi) • u = q :=
    smul_inv_smul₀ (by positivity [Real.pi_pos]) q
  simpa only [hu] using periodicFourier_inversion F hcF hpF hs u

/-- A periodic quotient with no real poles has an absolutely convergent
Fourier series on the momentum torus. -/
public theorem referenceChain_fourierOfQuotient (H N : (Fin 4 → ℂ) → ℂ)
    (hdH : Differentiable ℂ H) (hdN : Differentiable ℂ N)
    (hpH : ∀ q j, H (Function.update q j (q j + 2 * Real.pi)) = H q)
    (hpN : ∀ q j, N (Function.update q j (q j + 2 * Real.pi)) = N q)
    (hH : ∀ q ∈ momentumBox, H (fun j => (q j : ℂ)) ≠ 0) :
    let F (q : Fin 4 → ℝ) := N (fun j => (q j : ℂ)) / H (fun j => (q j : ℂ))
    Summable (fun z : Site => ‖fourierCoeff4 F z‖) ∧
      ∀ q : Fin 4 → ℝ, HasSum (fun z : Site => fourierCoeff4 F z *
        exp (-(momentumDot q z * I))) (F q) :=
  abs_summable_and_reconstruct H N hdH hdN hpH hpN hH

private theorem negativeWave_periodic (z : Site) (q : Fin 4 → ℝ) (j : Fin 4) :
    exp (-(momentumDot (Function.update q j (q j + 2 * Real.pi)) z * I)) =
      exp (-(momentumDot q z * I)) := by
  have h : momentumDot (Function.update q j (q j + 2 * Real.pi)) z =
      momentumDot q z + (z j : ℝ) * (2 * Real.pi) := by
    unfold momentumDot
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add
      (f := fun i => q i * (z i : ℝ)) _ (Finset.mem_univ j), Function.update_self]
    have he : (∑ i ∈ Finset.univ.erase j, Function.update q j (q j + 2 * Real.pi) i * (z i : ℝ)) =
        ∑ i ∈ Finset.univ.erase j, q i * (z i : ℝ) := by
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [he]
    ring
  rw [h, ofReal_add, ofReal_mul, ofReal_intCast]
  rw [show -(((momentumDot q z : ℂ) + (z j : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * I) =
    -(momentumDot q z * I) + ((-z j : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem fourierCoeff_negativeWave (w z : Site) :
    fourierCoeff4 (fun q => exp (-(momentumDot q w * I))) z = if w = z then 1 else 0 := by
  classical
  let F (q : Fin 4 → ℝ) := exp (-(momentumDot q w * I))
  have hF : periodicOnCircle F = UnitAddTorus.mFourier (-w) := by
    funext p
    obtain ⟨q, rfl⟩ := circleProjection_quotient.surjective p
    rw [periodicOnCircle_apply _ (negativeWave_periodic w), mFourier_at_projection]
    simp only [F, momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib, ofReal_neg, neg_mul]
  rw [← periodicCoeff F (negativeWave_periodic w), hF]
  have hcoe := UnitAddTorus.coeFn_mFourierLp (d := Fin 4) 2 (-w)
  have hc : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier (-w)) (-z) =
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp 2 (-w)) (-z) := by
    exact integral_congr_ae (hcoe.mono fun x h =>
      congrArg ((UnitAddTorus.mFourier (-(-z)) x) • ·) h.symm)
  rw [hc, ← UnitAddTorus.mFourierBasis_repr, ← UnitAddTorus.coe_mFourierBasis,
    HilbertBasis.repr_self, lp.single_apply]
  simp [Pi.single_apply, eq_comm]

/-- Extraction of a Fourier coefficient from an absolutely convergent row.
The choice of the positive sign in `fourierCoeff4` reads the coefficient
at `-y` when the row uses positive exponentials. -/
public theorem referenceChain_readRowCoeff (K : Site → ℂ) (F : (Fin 4 → ℝ) → ℂ)
    (hK : Summable (fun z => ‖K z‖))
    (hF : ∀ᵐ q ∂volume.restrict brillouinZone,
      HasSum (fun z : Site => K z * exp (momentumDot q z * I)) (F q)) (y : Site) :
    fourierCoeff4 F (-y) = K y := by
  classical
  let E (z : Site) (q : Fin 4 → ℝ) := exp (momentumDot q z * I)
  let μ := volume.restrict brillouinZone
  have hn (z q) : ‖E z q‖ = 1 := norm_exp_ofReal_mul_I _
  have hm (z) : Measurable (E z) := by unfold E momentumDot; fun_prop
  have hsum : HasSum (fun z => ∫ q, K z * E z q * E (-y) q ∂μ) (∫ q, F q * E (-y) q ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (fun z _ => ‖K z‖)
    · exact fun z => ((hm z).const_mul _ |>.mul (hm _)).aestronglyMeasurable
    · exact fun z => Filter.Eventually.of_forall fun q => by simp only [norm_mul, hn, mul_one, le_refl]
    · exact Filter.Eventually.of_forall fun _ => hK
    · have : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ, brillouinZone]
        using (isCompact_Icc.measure_lt_top (μ := (volume : Measure (Fin 4 → ℝ))))⟩
      exact integrable_const _
    · exact hF.mono fun _ hq => hq.mul_right _
  have hs := hsum.mul_left ((((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ))
  have he (z : Site) :
      (((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) * (∫ q, K z * E z q * E (-y) q ∂μ) =
        if z = y then K y else 0 := by
    simp_rw [mul_assoc, integral_const_mul]
    rw [mul_left_comm]
    have hE : E z = fun q => exp (-(momentumDot q (-z) * I)) := by
      funext q
      simp only [E, momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
        ofReal_neg, neg_mul, neg_neg]
    change K z * fourierCoeff4 (E z) (-y) = _
    rw [hE, fourierCoeff_negativeWave]
    simp only [neg_inj]
    split_ifs with h
    · rw [mul_one, h]
    · rw [mul_zero]
  have hh : HasSum (fun z : Site => if z = y then K y else 0) (K y) := hasSum_ite_eq _ _
  exact (hs.congr_fun fun z => (he z).symm).unique hh

end Phi44.Proofs
