module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Defs.S1112.CutoffFixedPoint
public import Phi44Eps.Proofs.S1112.Fourth.Vertex
import Phi44Eps.Proofs.S1112.Covariance.FixedCov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The second and the fourth derivative of `W_*` at zero, by averages against `P_*`

Paper `paper/phi44eps.tex`, lines 4222–4243. With `average ε ℓ q x = χ̄_* ℓ^α ∫ q(x + ℓw) dP_*(w)`:

* `second_eq`: `d²W_*(0)[f^{1/ℓ}, q^{1/ℓ}] = ∫ f · average q`, by (e.fix.cumulants) with `n = 1` and `μ_{1,*} = P_*/χ̄_*`.
* `fourth_near`: `-d⁴W_*(0)[q₁^{1/ℓ},…,q₄^{1/ℓ}]` is `6 g_* ℓ^{-ε} ∫ ∏ᵢ average qᵢ`, up to `o(ε)` as `ε ↓ 0` for a fixed `ℓ`. This is (e.fix.cumulants) with `n = 2`, and the leading term of `μ_{2,*}`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingFour

/-- `χ̄_* ℓ^α ∫ q(x + ℓw) dP_*(w)`, the average of `q` against `𝒫_ℓ`. -/
@[expose] noncomputable def average (ε ℓ : ℝ) (q : Space → ℝ) (x : Space) : ℝ := fixedScaledChi ε * ℓ ^ alphaExp ε * ∫ w, q (x + ℓ • w) ∂fixedProfile ε

variable {ε ℓ : ℝ} {f q p : Space → ℝ}

theorem integrable_shift [IsProbabilityMeasure (fixedProfile ε)] (hq : IsCc q) (ℓ : ℝ) (x : Space) : Integrable (fun w => q (x + ℓ • w)) (fixedProfile ε) := by
  obtain ⟨M, hM⟩ := hq.1.bounded_above_of_compact_support hq.2
  exact Integrable.of_bound (hq.1.comp (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun w => hM _)

theorem average_add [IsProbabilityMeasure (fixedProfile ε)] (hf : IsCc f) (hq : IsCc q) (x : Space) : average ε ℓ (fun y => f y + q y) x = average ε ℓ f x + average ε ℓ q x := by
  rw [average, integral_add (integrable_shift hf ℓ x) (integrable_shift hq ℓ x), mul_add]
  rfl

theorem average_sub [IsProbabilityMeasure (fixedProfile ε)] (hf : IsCc f) (hq : IsCc q) (x : Space) : average ε ℓ (fun y => f y - q y) x = average ε ℓ f x - average ε ℓ q x := by
  rw [average, integral_sub (integrable_shift hf ℓ x) (integrable_shift hq ℓ x), mul_sub]
  rfl

theorem average_nonneg (hχ : 0 < fixedScaledChi ε) (hℓ : 0 < ℓ) (hq : ∀ x, 0 ≤ q x) (x : Space) : 0 ≤ average ε ℓ q x :=
  mul_nonneg (mul_nonneg hχ.le (Real.rpow_nonneg hℓ.le _)) (integral_nonneg fun _ => hq _)

theorem continuous_average [IsProbabilityMeasure (fixedProfile ε)] (hq : IsCc q) (ℓ : ℝ) : Continuous (average ε ℓ q) := by
  obtain ⟨M, hM⟩ := hq.1.bounded_above_of_compact_support hq.2
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ => M) (fun x => (hq.1.comp (by fun_prop)).aestronglyMeasurable) (fun x => ae_of_all _ fun w => hM _)
    (integrable_const M) (ae_of_all _ fun w => hq.1.comp (by fun_prop)))

/-- `d²W_*(0)[f^{1/ℓ}, q^{1/ℓ}] = ∫ f · average q`. -/
theorem second_eq (hP : IsProbabilityMeasure (fixedProfile ε)) (hχ : 0 < fixedScaledChi ε)
    (hshape : fixedShape ε 1 = ENNReal.ofReal (fixedScaledChi ε)⁻¹ • (fixedProfile ε).map displacementConfig)
    (H : ∀ q : Fin (2 * 1) → Space → ℝ, (∀ i, IsCc (q i)) →
      fixedWDeriv ε 0 q = (-1) ^ (1 - 1) * fixedScaledChi ε ^ (2 * 1) * ∫ z, (∫ a : Space, ∏ i, q i (a + z i)) ∂fixedShape ε 1)
    (hf : IsCc f) (hq : IsCc q) (hℓ : 0 < ℓ) :
    fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q] = ∫ x, f x * average ε ℓ q x := by
  have hF := LimitCov.isCc_dilate ε hf (inv_pos.2 hℓ)
  have hQ := LimitCov.isCc_dilate ε hq (inv_pos.2 hℓ)
  have hc := LimitCov.corr_dilate ε f q hℓ
  set F := dilateTest ε ℓ⁻¹ f
  set Q := dilateTest ε ℓ⁻¹ q
  have hFQ := LimitCov.isCc_corr hF hQ
  have e1 : fixedWDeriv ε 0 ![F, Q] = (-1) ^ (1 - 1) * fixedScaledChi ε ^ (2 * 1) * ∫ z, (∫ a : Space, ∏ i, (![F, Q] : Fin 2 → Space → ℝ) i (a + z i)) ∂(fixedShape ε 1 : Measure (Fin 2 → Space)) :=
    H ![F, Q] fun i => by
      change Fin 2 at i
      fin_cases i
      · exact hF
      · exact hQ
  have e2 (z : Fin 2 → Space) : ∫ a : Space, ∏ i, (![F, Q] : Fin 2 → Space → ℝ) i (a + z i) = LimitCov.corr F Q (z 1 - z 0) := by
    refine (integral_congr_ae (ae_of_all _ fun a => ?_)).trans (integral_add_right_eq_self (μ := (volume : Measure Space)) (fun a => F a * Q (a + (z 1 - z 0))) (z 0))
    simp [Fin.prod_univ_two, add_assoc]
  have hd : Measurable displacementConfig := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i <;> simp only [displacementConfig] <;> fun_prop
  have hm : Continuous fun z : Fin 2 → Space => LimitCov.corr F Q (z 1 - z 0) := hFQ.1.comp (by fun_prop)
  have e3 (v : Space) : LimitCov.corr F Q (displacementConfig v 1 - displacementConfig v 0) = ℓ ^ alphaExp ε * LimitCov.corr f q (ℓ • v) := by
    rw [← hc]
    simp [displacementConfig]
  simp only [e2] at e1
  rw [hshape, integral_smul_measure, integral_map hd.aemeasurable hm.aestronglyMeasurable, ENNReal.toReal_ofReal (inv_nonneg.2 hχ.le), smul_eq_mul] at e1
  simp only [e3, integral_const_mul] at e1
  -- the order of the integrals
  obtain ⟨M, hM⟩ := hq.1.bounded_above_of_compact_support hq.2
  have hi : Integrable (fun y : Space × Space => f y.2 * q (y.2 + ℓ • y.1)) ((fixedProfile ε).prod volume) := by
    have h1 : Integrable (fun y : Space × Space => M * |f y.2|) ((fixedProfile ε).prod volume) := ((hf.1.integrable_of_hasCompactSupport hf.2).abs.comp_snd (fixedProfile ε)).const_mul M
    refine h1.mono' (Continuous.aestronglyMeasurable ((hf.1.comp continuous_snd).mul (hq.1.comp (by fun_prop)))) (ae_of_all _ fun y => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have h2 := integral_integral_swap (f := fun (v x : Space) => f x * q (x + ℓ • v)) hi
  have h3 : ∫ v, LimitCov.corr f q (ℓ • v) ∂fixedProfile ε = ∫ x, f x * ∫ v, q (x + ℓ • v) ∂fixedProfile ε := by
    simp only [integral_const_mul] at h2
    exact h2
  rw [e1, h3, Nat.sub_self, pow_zero, one_mul, mul_one, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [average]
  field_simp

/-! ### The fourth derivative -/

variable {Q : Fin 4 → Space → ℝ}

theorem prod_dilate (ε : ℝ) (Q : Fin 4 → Space → ℝ) (hℓ : 0 < ℓ) (z : Fin 4 → Space) :
    ∫ a : Space, ∏ i, dilateTest ε ℓ⁻¹ (Q i) (a + z i) = ℓ ^ (2 * (3 + alphaExp ε)) * vertexForm ℓ Q z := by
  rw [vertexForm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [dilateTest, inv_inv]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Real.inv_rpow hℓ.le, ← Real.rpow_neg hℓ.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
  congr 2
  push_cast
  ring

/-- The vertex against four independent points, by the averages. -/
theorem star_eq_average [IsProbabilityMeasure (fixedProfile ε)] (hQ : ∀ i, IsCc (Q i)) (hℓ : 0 < ℓ) :
    fixedScaledChi ε ^ 4 * ℓ ^ (2 * (3 + alphaExp ε)) * ∫ z, vertexForm ℓ Q z ∂starConfig (fun _ : Fin 4 => fixedProfile ε) = ℓ ^ (-ε) * ∫ x, ∏ i, average ε ℓ (Q i) x := by
  have h1 := Measure.integral_comp_smul (volume : Measure Space) (fun x => ∏ i, ∫ w, Q i (x + ℓ • w) ∂fixedProfile ε) ℓ
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul] at h1
  have hp : ℓ ^ (2 * (3 + alphaExp ε)) * (ℓ ^ 3)⁻¹ = ℓ ^ (-ε) * (ℓ ^ alphaExp ε) ^ 4 := by
    rw [← Real.rpow_natCast ℓ 3, ← Real.rpow_neg hℓ.le, ← Real.rpow_add hℓ, ← Real.rpow_natCast (ℓ ^ alphaExp ε) 4, ← Real.rpow_mul hℓ.le, ← Real.rpow_add hℓ]
    congr 1
    unfold alphaExp
    push_cast
    ring
  rw [integral_vertex_star hℓ hQ]
  simp only [smul_add, average, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, integral_const_mul]
  rw [h1]
  linear_combination (fixedScaledChi ε ^ 4 * ∫ x, ∏ i, ∫ w, Q i (x + ℓ • w) ∂fixedProfile ε) * hp

/-- The error in the leading term of the fourth derivative (lines 4231–4238). -/
theorem abs_fourth_sub_le (hP : IsProbabilityMeasure (fixedProfile ε)) (hχ : 0 < fixedScaledChi ε) (hg : 0 < fixedCoupling ε) (hmass : fixedShape ε 2 Set.univ = ENNReal.ofReal (6 * fixedCoupling ε))
    (H : ∀ q : Fin (2 * 2) → Space → ℝ, (∀ i, IsCc (q i)) →
      fixedWDeriv ε 0 q = (-1) ^ (2 - 1) * fixedScaledChi ε ^ (2 * 2) * ∫ z, (∫ a : Space, ∏ i, q i (a + z i)) ∂fixedShape ε 2)
    (hQ : ∀ i, IsCc (Q i)) (hℓ : 0 < ℓ) {L η B : ℝ} {f : (Fin 4 → Space) → ℝ} (hL : 0 < L) (hf : ∀ z, |vertexForm ℓ Q z - L * f z| ≤ η)
    (hf1 : Integrable f (fixedShape ε 2)) (hf2 : Integrable f (starConfig fun _ : Fin 4 => fixedProfile ε))
    (hB : |∫ z, f z ∂fixedShape ε 2 - 6 * fixedCoupling ε * ∫ z, f z ∂starConfig fun _ : Fin 4 => fixedProfile ε| ≤ B) :
    |-(fixedWDeriv ε 0 fun i => dilateTest ε ℓ⁻¹ (Q i)) - 6 * fixedCoupling ε * (ℓ ^ (-ε) * ∫ x, ∏ i, average ε ℓ (Q i) x)| ≤
      fixedScaledChi ε ^ 4 * ℓ ^ (2 * (3 + alphaExp ε)) * (12 * fixedCoupling ε * η + L * B) := by
  have e1 : fixedWDeriv ε 0 (fun i => dilateTest ε ℓ⁻¹ (Q i)) = (-1) ^ (2 - 1) * fixedScaledChi ε ^ (2 * 2) *
      ∫ z, (∫ a : Space, ∏ i, dilateTest ε ℓ⁻¹ (Q i) (a + z i)) ∂(fixedShape ε 2 : Measure (Fin 4 → Space)) :=
    H (fun i => dilateTest ε ℓ⁻¹ (Q i)) fun i => LimitCov.isCc_dilate ε (hQ i) (inv_pos.2 hℓ)
  simp only [prod_dilate ε Q hℓ, integral_const_mul] at e1
  set μ : Measure (Fin 4 → Space) := fixedShape ε 2 with hμ
  set ν : Measure (Fin 4 → Space) := starConfig fun _ : Fin 4 => fixedProfile ε with hν
  have hfin : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hpin : Measurable (pinConfig : (Fin 4 → Space) → Fin 4 → Space) := by unfold pinConfig; fun_prop
  have hν1 : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hpin.aemeasurable).2 inferInstance
  have hV := (stronglyMeasurable_vertex hQ ℓ).aestronglyMeasurable (μ := μ)
  have hV' := (stronglyMeasurable_vertex hQ ℓ).aestronglyMeasurable (μ := ν)
  have key (ρ : Measure (Fin 4 → Space)) [IsFiniteMeasure ρ] (h1 : Integrable f ρ) : |∫ z, vertexForm ℓ Q z ∂ρ - L * ∫ z, f z ∂ρ| ≤ η * ρ.real Set.univ := by
    have h2 : Integrable (fun z => vertexForm ℓ Q z - L * f z) ρ :=
      Integrable.of_bound ((stronglyMeasurable_vertex hQ ℓ).aestronglyMeasurable.sub (h1.const_mul L).1) η (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hf z))
    have h3 : Integrable (vertexForm ℓ Q) ρ := (h2.add (h1.const_mul L)).congr (ae_of_all _ fun z => by simp)
    rw [← integral_const_mul, ← integral_sub h3 (h1.const_mul L)]
    exact norm_integral_le_of_norm_le_const (f := fun z => vertexForm ℓ Q z - L * f z) (C := η) (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hf z))
  have k1 := key μ hf1
  have k2 := key ν hf2
  rw [measureReal_def, hmass, ENNReal.toReal_ofReal (by positivity)] at k1
  rw [probReal_univ, mul_one] at k2
  have hstar := star_eq_average (ε := ε) hQ hℓ
  rw [← hν] at hstar
  rw [← hstar, e1]
  set I := ∫ z, vertexForm ℓ Q z ∂μ
  set J := ∫ z, vertexForm ℓ Q z ∂ν
  set I' := ∫ z, f z ∂μ
  set J' := ∫ z, f z ∂ν
  have hG : 0 ≤ fixedScaledChi ε ^ 4 * ℓ ^ (2 * (3 + alphaExp ε)) := by positivity
  have e2 : -((-1) ^ (2 - 1) * fixedScaledChi ε ^ (2 * 2) * (ℓ ^ (2 * (3 + alphaExp ε)) * I)) - 6 * fixedCoupling ε * (fixedScaledChi ε ^ 4 * ℓ ^ (2 * (3 + alphaExp ε)) * J) =
      fixedScaledChi ε ^ 4 * ℓ ^ (2 * (3 + alphaExp ε)) * (I - 6 * fixedCoupling ε * J) := by ring
  rw [e2, abs_mul, abs_of_nonneg hG]
  refine mul_le_mul_of_nonneg_left ?_ hG
  have k3 : |L * (I' - 6 * fixedCoupling ε * J')| ≤ L * B := by
    rw [abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hB hL.le
  have k4 : |6 * fixedCoupling ε * (L * J' - J)| ≤ 6 * fixedCoupling ε * η := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * fixedCoupling ε), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left k2 (by positivity)
  have e3 : I - 6 * fixedCoupling ε * J = (I - L * I') + L * (I' - 6 * fixedCoupling ε * J') + 6 * fixedCoupling ε * (L * J' - J) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have k5 := abs_add_le (I - L * I') (L * (I' - 6 * fixedCoupling ε * J'))
  linarith

end Phi44Eps.Proofs.ScalingFour
