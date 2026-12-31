module

public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Periodisation of absolutely summable Fourier coefficients (paper lines 660 and 775). -/

namespace Phi44.Proofs

open Complex MeasureTheory Set
open scoped Pointwise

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

private theorem gridExp {N : ℕ} [NeZero N] (j : TorusSite N) (z : Site) :
    exp (momentumDot (torusMomentum j) z * I) =
      ∏ i, ZMod.stdAddChar ((z i : ZMod N) * j i) := by
  rw [momentumDot, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hv : ((((j i).val : ℕ) : ℤ) : ZMod N) = j i := by simp
  rw [← hv, ← Int.cast_mul, ZMod.stdAddChar_coe]
  simp only [torusMomentum]
  push_cast
  congr 1
  ring

private theorem gridAverage {N : ℕ} [NeZero N] (z w : Site) :
    ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
      exp (-(momentumDot (torusMomentum j) w * I)) *
        exp (momentumDot (torusMomentum j) z * I) =
      if ∀ i, (N : ℤ) ∣ w i - z i then 1 else 0 := by
  classical
  let a : TorusSite N := fun i => ((z i - w i : ℤ) : ZMod N)
  have ha : a = 0 ↔ ∀ i, (N : ℤ) ∣ w i - z i := by
    rw [funext_iff]
    simp only [a, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, ← neg_sub (w _)]
    simp only [dvd_neg]
  have H (j : TorusSite N) :
      exp (-(momentumDot (torusMomentum j) w * I)) *
        exp (momentumDot (torusMomentum j) z * I) =
      ∏ i, ZMod.stdAddChar (a i * j i) := by
    change _ = ∏ i, ZMod.stdAddChar ((((z - w) i : ℤ) : ZMod N) * j i)
    rw [← Complex.exp_add, ← gridExp j (z - w)]
    congr 1
    simp only [momentumDot, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
      Complex.ofReal_sub, sub_mul]
    ring
  simp_rw [H, fourierSumCharacter a, ha]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split_ifs <;> simp [hN]

private noncomputable def congruenceClassEquiv (N : ℕ) [NeZero N] (z : Site) :
    Site ≃ {w : Site // ∀ i, (N : ℤ) ∣ w i - z i} := by
  refine Equiv.ofBijective (fun v => ⟨z + (N : ℤ) • v, fun i => ⟨v i, by simp [zsmul_eq_mul]⟩⟩) ?_
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  constructor
  · intro u v huv
    ext i
    have hi := congrFun (congrArg Subtype.val huv) i
    simp only [Pi.add_apply, zsmul_eq_mul, add_right_inj] at hi
    exact mul_left_cancel₀ hN hi
  · rintro ⟨w, hw⟩
    have hw' := hw
    choose v hv using hw'
    refine ⟨v, Subtype.ext (funext fun i => ?_)⟩
    change z i + (N : ℤ) * v i = w i
    linarith only [hv i]

/-- Sampling the absolutely convergent Fourier series retains one congruence class. -/
public theorem torusPoissonSummation : TorusPoissonSummation.Stmt := by
  intro h hc hp hs N hN z
  classical
  let E (j : TorusSite N) (w : Site) := exp (momentumDot (torusMomentum j) w * I)
  have H (j : TorusSite N) : HasSum (fun w : Site => fourierCoeff4 h w *
      exp (-(momentumDot (torusMomentum j) w * I))) (h (torusMomentum j)) := by
    have ht : (2 * Real.pi) • (fun i => ((j i).val : ℝ) / N) = torusMomentum j := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, torusMomentum, mul_div_assoc]
    simpa only [ht] using periodicFourier_inversion h hc hp hs (fun i => ((j i).val : ℝ) / N)
  have hsum := (hasSum_sum (s := Finset.univ) fun j _ => (H j).mul_right (E j z)).mul_left
    (((N : ℂ) ^ 4)⁻¹)
  have hvalue (w : Site) :
      ((N : ℂ) ^ 4)⁻¹ * (∑ j : TorusSite N,
        (fourierCoeff4 h w * exp (-(momentumDot (torusMomentum j) w * I))) * E j z) =
      if ∀ i, (N : ℤ) ∣ w i - z i then fourierCoeff4 h w else 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_left_comm (((N : ℂ) ^ 4)⁻¹)]
    unfold E
    rw [gridAverage]
    split_ifs <;> simp
  rw [← hsum.tsum_eq]
  simp_rw [hvalue]
  have hi (w : Site) : (if ∀ i, (N : ℤ) ∣ w i - z i then fourierCoeff4 h w else 0) =
      ({w | ∀ i, (N : ℤ) ∣ w i - z i} : Set Site).indicator (fourierCoeff4 h) w := by
    by_cases hw : ∀ i, (N : ℤ) ∣ w i - z i
    · simpa only [ite_eq_left hw] using (Set.indicator_of_mem (s := {w : Site | ∀ i, (N : ℤ) ∣ w i - z i}) hw (fourierCoeff4 h)).symm
    · simpa only [ite_eq_right hw] using (Set.indicator_of_notMem (s := {w : Site | ∀ i, (N : ℤ) ∣ w i - z i}) hw (fourierCoeff4 h)).symm
  simp_rw [hi]
  rw [← tsum_subtype]
  exact ((congruenceClassEquiv N z).tsum_eq _).symm

end Phi44.Proofs
