module

public import SigmaModel.Proofs.FieldLimit.KineticWeight.Moments
public import SigmaModel.Proofs.FieldLimit.KineticWeight.Remainder
public import SigmaModel.Proofs.FieldLimit.KineticWeight.IntegralSum

/-! Kinetic convolution on the plane and its absolute error, L8062–L8066. -/

public section

open MeasureTheory Set

namespace SigmaModel.FieldKineticWeight

/-- The planar convolution before cell averaging. -/
@[expose] noncomputable def convolution (K : Lattice → ℝ) (s : ℝ) (f : E2 → ℝ)
    (x : E2) : ℝ := ∑' v, K v * f (x + offset s v)

theorem convolution_integral {K : Lattice → ℝ}
    (hK : Summable (fun v => |K v|)) {f : E2 → ℝ} (hf : Continuous f)
    (hi : Integrable f) (s : ℝ) {μ : Measure E2} (hμ : μ ≤ volume) :
    Integrable (convolution K s f) μ ∧
    (∫ x, convolution K s f x ∂μ) = ∑' v, K v * ∫ x, f (x + offset s v) ∂μ := by
  let F (v : Lattice) (x : E2) := K v * f (x + offset s v)
  have hFi (v : Lattice) : Integrable (F v) := (hi.comp_add_right _).const_mul _
  have hFμ (v : Lattice) := (hFi v).mono_measure hμ
  have hS : Summable (fun v => ∫ x, ‖F v x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      (hK.mul_right (∫ x, ‖f x‖))
    intro v
    calc
      _ ≤ ∫ x, ‖F v x‖ := integral_mono_measure hμ
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hFi v).norm
      _ = |K v| * ∫ x, ‖f x‖ := by
        simp only [F, norm_mul, Real.norm_eq_abs, integral_const_mul]
        rw [integral_add_right_eq_self (fun x => |f x|) (offset s v)]
  have hM (v : Lattice) : Measurable (F v) :=
    (continuous_const.mul (hf.comp (by fun_prop))).measurable
  refine ⟨(integral_norm_tsum_bound hM hFμ hS).1, ?_⟩
  change (∫ x, ∑' v, F v x ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hFμ hS]
  simp only [F, integral_const_mul]

theorem convolution_cell {K : Lattice → ℝ} (hK : Summable (fun v => |K v|))
    {f : E2 → ℝ} (hf : Continuous f) (hi : Integrable f) (s : ℝ) (z : Lattice) :
    fieldWeight s (convolution K s f) z = ∑' v, K v * fieldWeight s f (z+v) := by
  unfold fieldWeight Bg.cellMass
  rw [(convolution_integral hK hf hi s Measure.restrict_le_self).2]
  congr 1
  ext v
  congr 1
  exact Bg.Cell.cellMass_translate (f := f) 0 s z v

/-- Moment cancellations express the kinetic consistency error as a sum of even remainders. -/
theorem convolution_remainder {K : Lattice → ℝ}
    (hK : Summable (fun v => |K v| * (1 + Bg.latticeRadius v)^5))
    (heven : Function.Even K) (hzero : (∑' v, K v) = 0)
    (hmom : ∀ i j : Fin 2, (∑' v, K v * (v i : ℝ) * (v j : ℝ)) =
      if i = j then -2 else 0)
    {f : E2 → ℝ} {A : ℝ} (_hA : 0 ≤ A) (hf : ∀ x, |f x| ≤ A)
    (s : ℝ) (x : E2) :
    (∑' v, K v * remainder f (offset s v) x) =
      convolution K s f x - s^2 * fieldLap f x := by
  have hKa := summable_abs_kernel hK
  have hF : Summable (fun v => K v * f (x + offset s v)) := by
    refine (hKa.mul_right A).of_norm_bounded fun v => ?_
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    exact hf _
  obtain ⟨hE, hEq⟩ := even_average heven hF
  simp only [offset_neg, ← sub_eq_add_neg] at hE hEq
  have hKs : Summable K := hKa.of_norm
  have hC : Summable (fun v => K v * f x) := hKs.mul_right _
  obtain ⟨hQ, hQeq⟩ := quadratic_moment hK hmom f x s
  have he (v : Lattice) : K v * remainder f (offset s v) x =
      K v * ((f (x + offset s v) + f (x - offset s v))/2) - K v * f x -
      K v * iteratedFDeriv ℝ 2 f x (fun _ => offset s v)/2 := by
    unfold remainder
    ring
  rw [show (fun v => K v * remainder f (offset s v) x) = _ from funext he,
    (hE.sub hC).tsum_sub hQ, hE.tsum_sub hC, hEq, tsum_mul_right, hzero, zero_mul,
    sub_zero, hQeq]
  rfl

private theorem weighted_term {f : E2 → ℝ} (hf : ContDiff ℝ 4 f) {A : ℝ}
    (hA : 0 ≤ A) (hb : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * decay x)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (v : Lattice) (c : ℝ) :
    let F := fun x => c * ((1 + ‖x‖) * remainder f (offset s v) x)
    Measurable F ∧ Integrable F ∧
      (∫ x, ‖F x‖) ≤ (768 * A * s^4 * (∫ x : E2, (1 + ‖x‖) * decay x)) *
        (|c| * (1 + Bg.latticeRadius v)^5) := by
  let F := fun x => c * ((1 + ‖x‖) * remainder f (offset s v) x)
  let I := ∫ x : E2, (1 + ‖x‖) * decay x
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (by positivity) (decay_nonneg x)
  obtain ⟨_, hv, hvb⟩ := remainder_weighted hf hA hb (offset s v)
  have hc : Continuous F := continuous_const.mul
    ((by fun_prop : Continuous (fun x : E2 => 1 + ‖x‖)).mul
      (continuous_remainder hf (offset s v)))
  have hn (x : E2) : ‖F x‖ = |c| * ((1 + ‖x‖) * |remainder f (offset s v) x|) := by
    change |c * ((1 + ‖x‖) * remainder f (offset s v) x)| = _
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 + ‖x‖ by positivity)]
  have hi : Integrable F := (hv.const_mul |c|).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hn x).le)
  refine ⟨hc.measurable, hi, ?_⟩
  change (∫ x, ‖F x‖) ≤ _
  simp_rw [hn, integral_const_mul]
  have hr : 0 ≤ Bg.latticeRadius v := norm_nonneg _
  have hr' : s * Bg.latticeRadius v ≤ Bg.latticeRadius v :=
    mul_le_of_le_one_left hr hs₁
  have hpow : Bg.latticeRadius v ^ 4 * (1 + s * Bg.latticeRadius v) ≤
      (1 + Bg.latticeRadius v)^5 := by
    calc
      _ ≤ (1 + Bg.latticeRadius v)^4 * (1 + Bg.latticeRadius v) := by gcongr; linarith
      _ = _ := by ring
  calc
    _ ≤ |c| * (768 * A * ‖offset s v‖^4 * (1 + ‖offset s v‖) * I) :=
      mul_le_mul_of_nonneg_left hvb (abs_nonneg _)
    _ = (768 * A * s^4 * I) * (|c| *
        (Bg.latticeRadius v^4 * (1+s*Bg.latticeRadius v))) := by
      rw [norm_offset, abs_of_nonneg hs, mul_pow]
      ring
    _ ≤ _ := by
      have hpos : 0 ≤ 768 * A * s^4 * I :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (pow_nonneg hs _)) hI
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (abs_nonneg c)) hpos

/-- For a bounded weighted fourth jet, the convolution error has weighted
absolute integral bounded by the fifth moment times the fourth power of the mesh. -/
theorem convolution_error {K : Lattice → ℝ}
    (hK : Summable (fun v => |K v| * (1 + Bg.latticeRadius v)^5))
    (heven : Function.Even K) (hzero : (∑' v, K v) = 0)
    (hmom : ∀ i j : Fin 2, (∑' v, K v * (v i : ℝ) * (v j : ℝ)) =
      if i = j then -2 else 0)
    {f : E2 → ℝ} (hf : ContDiff ℝ 4 f) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * decay x)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let q := convolution K s f - s^2 • fieldLap f
    Integrable q ∧ Integrable (fun x => (1 + ‖x‖) * |q x|) ∧
    (∫ x, (1 + ‖x‖) * |q x|) ≤
      768 * A * s^4 * (∫ x : E2, (1 + ‖x‖) * decay x) *
        ∑' v, |K v| * (1 + Bg.latticeRadius v)^5 := by
  let q := convolution K s f - s^2 • fieldLap f
  let F (v : Lattice) (x : E2) := K v * ((1 + ‖x‖) * remainder f (offset s v) x)
  let I := ∫ x : E2, (1 + ‖x‖) * decay x
  have hM (v : Lattice) : Measurable (F v) := (weighted_term hf hA hb hs hs₁ v (K v)).1
  have hFi (v : Lattice) : Integrable (F v) := (weighted_term hf hA hb hs hs₁ v (K v)).2.1
  have hbound (v : Lattice) : (∫ x, ‖F v x‖) ≤
      (768 * A * s^4 * I) * (|K v| * (1 + Bg.latticeRadius v)^5) :=
    (weighted_term hf hA hb hs hs₁ v (K v)).2.2
  have hS : Summable (fun v => ∫ x, ‖F v x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
      (hK.mul_left _)
  obtain ⟨hi, hsum⟩ := integral_norm_tsum_bound hM hFi hS
  have hfb (x : E2) : |f x| ≤ A := by
    have h := hb 0 (by decide) x
    have hd : decay x ≤ 1 := by
      unfold decay
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]))
    exact (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h :
      |f x| ≤ A * decay x).trans (mul_le_of_le_one_right hA hd)
  have he (x : E2) : (∑' v, F v x) = (1 + ‖x‖) * q x := by
    have h (v : Lattice) : F v x = (1 + ‖x‖) * (K v * remainder f (offset s v) x) := by
      dsimp [F]
      ring
    rw [show (fun v => F v x) = _ from funext h, tsum_mul_left,
      convolution_remainder hK heven hzero hmom hA hfb]
    rfl
  have hen (x : E2) : ‖∑' v, F v x‖ = (1 + ‖x‖) * |q x| := by
    rw [he, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hw : Integrable (fun x => (1 + ‖x‖) * |q x|) := by
    have hn := hi.norm
    simp_rw [hen] at hn
    exact hn
  have hqM : Measurable q :=
    (Measurable.tsum fun v => (continuous_const.mul
      (hf.continuous.comp (by fun_prop))).measurable).sub
        (continuous_const.mul (continuous_lap (hf.of_le (by norm_num)))).measurable
  have hq : Integrable q := hw.mono' hqM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg x]))
  refine ⟨hq, hw, ?_⟩
  simp_rw [hen] at hsum
  exact hsum.trans ((hS.tsum_le_tsum hbound (hK.mul_left _)).trans_eq tsum_mul_left)

end SigmaModel.FieldKineticWeight

