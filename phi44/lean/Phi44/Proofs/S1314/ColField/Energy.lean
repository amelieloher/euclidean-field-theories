module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S1314.ColField.Sobolev
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Weighted energy of the localized scalar resolvent

The test function is the scalar resolvent multiplied by the
conditional event probability, as in paper lines 5216–5220.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.ColField

private theorem abs_pair_le (a b : ℂ) : |(conj a * b).re| ≤ ‖a‖ * ‖b‖ := by
  simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (conj a * b)

private theorem pair_self (a : ℂ) : (conj a * a).re = ‖a‖ ^ 2 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private theorem pair_weight (t : ℝ) (a b : ℂ) :
    (conj ((t : ℂ) * a) * b).re = t * (conj a * b).re := by
  rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem cross_bound {X : Type*} [Fintype X] (δ k : ℝ)
    (hδ : 0 < δ) (p : ℂ) (d g : X → ℂ) (hd : ∑ i, ‖d i‖ ^ 2 ≤ k) :
    -(∑ i, (conj (d i * p) * g i).re) ≤
      (δ * (∑ i, ‖g i‖ ^ 2) + (k / δ) * ‖p‖ ^ 2) / 2 := by
  have hpt (i : X) : -((conj (d i * p) * g i).re) ≤
      (δ * ‖g i‖ ^ 2 + (‖d i‖ ^ 2 / δ) * ‖p‖ ^ 2) / 2 := by
    refine ((neg_le_abs _).trans (abs_pair_le _ _)).trans ?_
    rw [norm_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_le_mul_iff_left₀ hδ]
    rw [show (δ * ‖g i‖ ^ 2 + ‖d i‖ ^ 2 / δ * ‖p‖ ^ 2) * δ =
        (δ * ‖g i‖) ^ 2 + (‖d i‖ * ‖p‖) ^ 2 by
        field_simp]
    nlinarith only [sq_nonneg (δ * ‖g i‖ - ‖d i‖ * ‖p‖)]
  rw [← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ i, (δ * ‖g i‖ ^ 2 + (‖d i‖ ^ 2 / δ) * ‖p‖ ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => hpt i
    _ = (δ * (∑ i, ‖g i‖ ^ 2) + ((∑ i, ‖d i‖ ^ 2) / δ) * ‖p‖ ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    _ ≤ _ := by
      gcongr

private theorem weighted_square {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {t : Y → ℝ} (ht : Measurable t)
    (htr : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) {γ H : ℝ} (hγ : 0 < γ) (hH : 0 < H)
    (hmass : (∫ x, t x ∂μ) ≤ γ) {u : Y → ℂ} (hu : MemLp u 4 μ)
    (hmom : (∫ x, ‖u x‖ ^ 4 ∂μ) ≤ H ^ 4) :
    Integrable (fun x => t x * ‖u x‖ ^ 2) μ ∧
      (∫ x, t x * ‖u x‖ ^ 2 ∂μ) ≤ Real.sqrt γ * H ^ 2 := by
  have hsq := OneForm.integrableNormSq (hu.mono_exponent (by norm_num) : MemLp u 2 μ)
  have h4 : Integrable (fun x => ‖u x‖ ^ 4) μ := by
    have hh := hu.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using hh
  have hit : Integrable t μ := Integrable.of_bound ht.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (htr x).1]; exact (htr x).2)
  have hit2 : Integrable (fun x => t x ^ 2) μ := hit.mono' (ht.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_of_le_one_left (htr x).1 (htr x).2)
  have hib : Integrable (fun x => t x * ‖u x‖ ^ 2) μ :=
    hsq.mono' (ht.aestronglyMeasurable.mul hsq.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (htr x).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (htr x).2)
  let a := Real.sqrt γ / H ^ 2
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 hγ) (sq_pos_of_pos hH)
  have hmono (x : Y) : t x * ‖u x‖ ^ 2 ≤ (a⁻¹ * t x ^ 2 + a * ‖u x‖ ^ 4) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_le_mul_iff_left₀ ha]
    rw [show (a⁻¹ * t x ^ 2 + a * ‖u x‖ ^ 4) * a = t x ^ 2 + (a * ‖u x‖ ^ 2) ^ 2 by
      field_simp]
    nlinarith only [sq_nonneg (t x - a * ‖u x‖ ^ 2)]
  have he2 : (∫ x, t x ^ 2 ∂μ) ≤ γ :=
    (integral_mono hit2 hit (fun x => by
      change t x ^ 2 ≤ t x
      rw [pow_two]
      exact mul_le_of_le_one_left (htr x).1 (htr x).2)).trans hmass
  refine ⟨hib, ?_⟩
  calc
    _ ≤ ∫ x, (a⁻¹ * t x ^ 2 + a * ‖u x‖ ^ 4) / 2 ∂μ :=
      integral_mono hib (((hit2.const_mul _).add (h4.const_mul _)).div_const _) hmono
    _ = (a⁻¹ * (∫ x, t x ^ 2 ∂μ) + a * (∫ x, ‖u x‖ ^ 4 ∂μ)) / 2 := by
      rw [integral_div, integral_add (hit2.const_mul _) (h4.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (a⁻¹ * γ + a * H ^ 4) / 2 := by
      gcongr
    _ = _ := by
      have hs := Real.sq_sqrt hγ.le
      have hs' := (Real.sqrt_pos.2 hγ).ne'
      dsimp only [a]
      have hγs : γ / Real.sqrt γ = Real.sqrt γ := (div_eq_iff hs').2 (by rw [← pow_two, hs])
      rw [inv_div, div_mul_eq_mul_div, mul_comm (H ^ 2) γ, ← div_mul_eq_mul_div, hγs]
      field_simp
      ring

/-- The unweighted energy bound from testing the scalar equation with its solution. -/
public theorem scalar_resolvent_energy {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hD : HasGibbsDensity H)
    {f u : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} {s : ℝ} (hs : 0 < s)
    (hu : IsWeakGenerator (gibbsLaw H) u G (fun x => s * (u x - f x)))
    (hf : MemLp f 4 (gibbsLaw H)) {B : ℝ} (hB : 0 < B)
    (hfB : (∫ x, ‖f x‖ ^ 4 ∂gibbsLaw H) ≤ B ^ 4) :
    (∫ x, ∑ i, ‖G x i‖ ^ 2 ∂gibbsLaw H) ≤ s * B ^ 2 := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  obtain ⟨hi, hW⟩ := weighted_square (μ := μ) (t := fun _ => 1) measurable_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) zero_lt_one hB (by simp) hf hfB
  have hi' : Integrable (fun x => ‖f x‖ ^ 2) μ := by simpa only [one_mul] using hi
  have hW' : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ B ^ 2 := by simpa only [one_mul, Real.sqrt_one] using hW
  have hLI := integrable_finsetSum Finset.univ fun i _ => OneForm.integrableInner (hu.1.2.1 i) (hu.1.2.1 i)
  have hRI := OneForm.integrableInner hu.1.1 hu.2.1
  have hL : (∫ x, ∑ i, conj (G x i) * G x i ∂μ).re =
      ∫ x, (∑ i, conj (G x i) * G x i).re ∂μ := (integral_re hLI).symm
  have hR : (∫ x, conj (u x) * ((s : ℂ) * (u x - f x)) ∂μ).re =
      ∫ x, (conj (u x) * ((s : ℂ) * (u x - f x))).re ∂μ := (integral_re hRI).symm
  have heq := congrArg Complex.re (hu.2.2 u G hu.1)
  change (l2InnerField μ G G).re = (-l2Inner μ u (fun x => s * (u x - f x))).re at heq
  rw [l2InnerField, l2Inner, Complex.neg_re, hL, hR, ← integral_neg] at heq
  simp_rw [Complex.re_sum, pair_self] at heq
  have hpt (x : X → ℝ) :
      -(conj (u x) * ((s : ℂ) * (u x - f x))).re ≤ s * ‖f x‖ ^ 2 := by
    rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, mul_sub, Complex.sub_re, pair_self]
    have hh := (le_abs_self _).trans (abs_pair_le (u x) (f x))
    have hb : (conj (u x) * f x).re - ‖u x‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
      nlinarith only [hh, sq_nonneg (‖u x‖ - ‖f x‖), sq_nonneg ‖u x‖, sq_nonneg ‖f x‖]
    linarith only [mul_le_mul_of_nonneg_left hb hs.le]
  have h := integral_mono hRI.re.neg (hi'.const_mul s) hpt
  change (∫ x, -(conj (u x) * ((s : ℂ) * (u x - f x))).re ∂μ) ≤ _ at h
  rw [integral_const_mul] at h
  exact heq.trans_le (h.trans (mul_le_mul_of_nonneg_left hW' hs.le))

/-- Absorbing the derivative of the event weight in the Dirichlet form
bounds the localized gradient using only fourth moments of the datum
and the scalar solution. -/
public theorem weighted_resolvent_energy {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {f u : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} {s : ℝ}
    (hs : 0 < s) (hu : IsWeakGenerator (gibbsLaw H) u G (fun x => s * (u x - f x)))
    (hf : MemLp f 4 (gibbsLaw H)) (hu4 : MemLp u 4 (gibbsLaw H))
    {t : (X → ℝ) → ℝ} (ht : Differentiable ℝ fun x => (t x : ℂ))
    (htr : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) {k γ B : ℝ} (hk : 0 ≤ k) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 0 < B)
    (hd : ∀ x, ∑ i, ‖partialAt (fun z => (t z : ℂ)) i x‖ ^ 2 ≤ k * t x)
    (hmass : (∫ x, t x ∂gibbsLaw H) ≤ γ)
    (hfB : (∫ x, ‖f x‖ ^ 4 ∂gibbsLaw H) ≤ B ^ 4)
    (huB : (∫ x, ‖u x‖ ^ 4 ∂gibbsLaw H) ≤ B ^ 4)
    (hJ : (∫ x, ∑ i, ‖G x i‖ ^ 2 ∂gibbsLaw H) ≤ s * B ^ 2) :
    (∫⁻ x, ENNReal.ofReal (t x) * ∑ i, ‖G x i‖ₑ ^ 2 ∂gibbsLaw H) ≤
      ENNReal.ofReal ((s + k) * Real.sqrt (Real.sqrt γ) * B ^ 2) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  let T (x : X → ℝ) := (t x : ℂ)
  let P (x : X → ℝ) := T x * u x
  let V (x : X → ℝ) (i : X) := T x * G x i + partialAt T i x * u x
  let A (x : X → ℝ) := t x * ∑ i, ‖G x i‖ ^ 2
  have hm : Measurable t := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.comp ht.continuous).measurable
  have hp : IsWeakGrad μ P V := by
    refine weakGrad_bounded_mul hH hD ht 1 (fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (htr x).1]
      exact (htr x).2) (fun i => ⟨Real.sqrt k, fun x => ?_⟩) hu.1
    have hh := (Finset.single_le_sum (f := fun j => ‖partialAt T j x‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (hd x)
    have h := hh.trans (mul_le_of_le_one_right hk (htr x).2)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)).mp
      (h.trans_eq (Real.sq_sqrt hk).symm)
  have hAi : Integrable A μ := by
    let J (x : X → ℝ) := ∑ i, ‖G x i‖ ^ 2
    have hi : Integrable J μ := integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hu.1.2.1 i)
    refine hi.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hn : 0 ≤ J x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show A x = t x * J x from rfl, Real.norm_of_nonneg (mul_nonneg (htr x).1 hn)]
    exact mul_le_of_le_one_left hn (htr x).2
  obtain ⟨hfI, hfW⟩ := weighted_square hm htr hγ hB hmass hf hfB
  obtain ⟨huI, huW⟩ := weighted_square hm htr hγ hB hmass hu4 huB
  have hLI := integrable_finsetSum Finset.univ fun i _ => OneForm.integrableInner (hp.2.1 i) (hu.1.2.1 i)
  have hRI := OneForm.integrableInner hp.1 hu.2.1
  have heq := congrArg Complex.re (hu.2.2 P V hp)
  change (l2InnerField μ V G).re = (-l2Inner μ P (fun x => s * (u x - f x))).re at heq
  rw [l2InnerField, l2Inner, Complex.neg_re] at heq
  have hL : (∫ x, ∑ i, conj (V x i) * G x i ∂μ).re =
      ∫ x, (∑ i, conj (V x i) * G x i).re ∂μ := (integral_re hLI).symm
  have hR' : (∫ x, conj (P x) * ((s : ℂ) * (u x - f x)) ∂μ).re =
      ∫ x, (conj (P x) * ((s : ℂ) * (u x - f x))).re ∂μ := (integral_re hRI).symm
  rw [hL, hR', ← integral_neg] at heq
  have hR (x : X → ℝ) :
      -(conj (P x) * ((s : ℂ) * (u x - f x))).re ≤ s * (t x * ‖f x‖ ^ 2) / 2 := by
    dsimp only [P, T]
    rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, pair_weight, mul_sub, Complex.sub_re, pair_self]
    have hh := (le_abs_self _).trans (abs_pair_le (u x) (f x))
    have ht₀ := (htr x).1
    have hp : (conj (u x) * f x).re - ‖u x‖ ^ 2 ≤ ‖f x‖ ^ 2 / 2 := by
      nlinarith only [hh, sq_nonneg (‖u x‖ - ‖f x‖), sq_nonneg ‖u x‖]
    nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hs.le ht₀)]
  let δ := Real.sqrt (Real.sqrt γ)
  have hδ : 0 < δ := Real.sqrt_pos.2 (Real.sqrt_pos.2 hγ)
  have hδeq : δ ^ 2 = Real.sqrt γ := Real.sq_sqrt (Real.sqrt_nonneg γ)
  have hδ₁ : δ ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨zero_le_one, by simpa only [one_pow] using (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa only [one_pow] using hγ₁⟩⟩
  let J (x : X → ℝ) := ∑ i, ‖G x i‖ ^ 2
  have hJi : Integrable J μ := integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hu.1.2.1 i)
  have hmain (x : X → ℝ) :
      A x ≤ (∑ i, conj (V x i) * G x i).re +
        (δ * J x + (k / δ) * (t x * ‖u x‖ ^ 2)) / 2 := by
    rw [Complex.re_sum]
    simp only [V, map_add, add_mul, Complex.add_re, T, pair_weight, pair_self]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc := cross_bound δ (k * t x) hδ (u x) (fun i => partialAt T i x) (G x) (hd x)
    change -(∑ i, (conj (partialAt T i x * u x) * G x i).re) ≤
      (δ * J x + (k * t x / δ) * ‖u x‖ ^ 2) / 2 at hc
    rw [show (k * t x / δ) * ‖u x‖ ^ 2 = (k / δ) * (t x * ‖u x‖ ^ 2) by ring] at hc
    change A x ≤ A x + _ + _
    linarith only [hc]
  have hl := integral_mono hAi
    (hLI.re.add (((hJi.const_mul δ).add (huI.const_mul (k / δ))).div_const 2)) hmain
  have hr := integral_mono hRI.re.neg ((hfI.const_mul s).div_const 2) hR
  change _ ≤ (∫ x, RCLike.re (∑ i, conj (V x i) * G x i) +
    ((fun x => δ * J x) + fun x => k / δ * (t x * ‖u x‖ ^ 2)) x / 2 ∂μ) at hl
  change (∫ x, -(conj (P x) * ((s : ℂ) * (u x - f x))).re ∂μ) ≤ _ at hr
  rw [integral_add hLI.re (((hJi.const_mul δ).add (huI.const_mul (k / δ))).div_const 2),
    integral_div, integral_add' (hJi.const_mul δ) (huI.const_mul (k / δ)),
    integral_const_mul, integral_const_mul] at hl
  rw [integral_div, integral_const_mul] at hr
  have hfW' := mul_le_mul_of_nonneg_left hfW hs.le
  have huW' := mul_le_mul_of_nonneg_left huW (div_nonneg hk hδ.le)
  have hJW' := mul_le_mul_of_nonneg_left hJ hδ.le
  change (∫ x, A x ∂μ) ≤
    (∫ x, (∑ i, conj (V x i) * G x i).re ∂μ) +
      (δ * (∫ x, J x ∂μ) + k / δ * (∫ x, t x * ‖u x‖ ^ 2 ∂μ)) / 2 at hl
  change δ * (∫ x, J x ∂μ) ≤ _ at hJW'
  change s * (∫ x, t x * ‖f x‖ ^ 2 ∂μ) ≤ _ at hfW'
  change (k / δ) * (∫ x, t x * ‖u x‖ ^ 2 ∂μ) ≤ _ at huW'
  have hadd : (k / δ) * (Real.sqrt γ * B ^ 2) = k * δ * B ^ 2 := by
    rw [← hδeq]
    field_simp
  have hγδ : Real.sqrt γ ≤ δ := by rw [← hδeq, pow_two]; exact mul_le_of_le_one_left hδ.le hδ₁
  have hF := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγδ (sq_nonneg B)) hs.le
  have hE : (∫ x, A x ∂μ) ≤ (s + k) * δ * B ^ 2 := by
    rw [hadd] at huW'
    nlinarith only [hl, hr, heq, hfW', huW', hJW', hF, mul_nonneg (mul_nonneg hk hδ.le) (sq_nonneg B)]
  have hENN (x : X → ℝ) : ENNReal.ofReal (A x) = ENNReal.ofReal (t x) * ∑ i, ‖G x i‖ₑ ^ 2 := by
    dsimp only [A]
    rw [ENNReal.ofReal_mul (htr x).1, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [← hENN]
  rw [← ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ fun x => by
    exact mul_nonneg (htr x).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hE

end Phi44.Proofs.ColField
