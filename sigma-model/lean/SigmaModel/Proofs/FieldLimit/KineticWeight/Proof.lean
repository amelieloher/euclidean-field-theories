module

public import SigmaModel.Proofs.FieldLimit.KineticWeight.Convolution

/-! FieldKineticWeight (L8062–L8076): the kinetic weight consistency estimate. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel
namespace FieldKineticWeight

private theorem weighted_add {q r : E2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hq : Integrable q) (hr : Integrable r)
    (hwq : Integrable (fun x => (1 + ‖x‖) * |q x|))
    (hwr : Integrable (fun x => (1 + ‖x‖) * |r x|)) :
    Integrable (c • q + r) ∧
    Integrable (fun x => (1 + ‖x‖) * |(c • q + r) x|) ∧
    (∫ x, (1 + ‖x‖) * |(c • q + r) x|) ≤
      c * (∫ x, (1 + ‖x‖) * |q x|) + ∫ x, (1 + ‖x‖) * |r x| := by
  have hi : Integrable (c • q + r) := (hq.smul c).add hr
  have hM : Integrable (fun x => c * ((1 + ‖x‖) * |q x|) + (1 + ‖x‖) * |r x|) :=
    (hwq.const_mul c).add hwr
  have hb (x : E2) : (1 + ‖x‖) * |(c • q + r) x| ≤
      c * ((1 + ‖x‖) * |q x|) + (1 + ‖x‖) * |r x| := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ ≤ (1 + ‖x‖) * (|c * q x| + |r x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = _ := by rw [abs_mul, abs_of_nonneg hc]; ring
  have hw : Integrable (fun x => (1 + ‖x‖) * |(c • q + r) x|) := by
    have hm : AEStronglyMeasurable (fun x => (1 + ‖x‖) * |(c • q + r) x|) volume := by
      change AEStronglyMeasurable ((fun x : E2 => 1 + ‖x‖) * fun x => |(c • q + r) x|) volume
      simpa only [Real.norm_eq_abs] using
        ((by fun_prop : Continuous (fun x : E2 => 1 + ‖x‖)).aestronglyMeasurable.mul
          hi.aestronglyMeasurable.norm)
    refine hM.mono' hm (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb x
  refine ⟨hi, hw, (integral_mono hw hM hb).trans_eq ?_⟩
  rw [integral_add (hwq.const_mul c) hwr, integral_const_mul]

private theorem lap_mass_zero_of_jet {f : E2 → ℝ} (hf : ContDiff ℝ 4 f)
    (hj : fieldJet 4 f < ⊤) : Integrable (fieldLap f) ∧ (∫ x, fieldLap f x) = 0 :=
  lap_integral_zero (hf.of_le (by norm_num))
    ⟨_, fun x => by simpa only [norm_iteratedFDeriv_one] using
      fieldJet_pointwise (k := 1) (by decide) hj x⟩
    ⟨_, fun x => fieldJet_pointwise (k := 2) (by decide) hj x⟩

end FieldKineticWeight

open FieldKineticWeight in
theorem FieldKineticWeight.proof : FieldKineticWeight.Stmt := by
  intro ζ h hζ hh
  obtain ⟨C, hC, hloc⟩ := FieldLocalization.proof ζ h hζ hh 4
  obtain ⟨D, hD, herror⟩ := localization_error ζ h hζ hh
  let I := ∫ x : E2, (1 + ‖x‖) * decay x
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (by positivity) (decay_nonneg x)
  refine ⟨3 * (768 * C * I + D + 1), by positivity, ?_⟩
  intro m hm K hK heven hzero hmom f hf hj
  let s := m⁻¹
  let A := (fieldJet 4 f).toReal
  let M := ∑' v, |K v| * (1 + Bg.latticeRadius v)^5
  have hm₀ : 0 < m := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := inv_le_one_of_one_le₀ hm
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := tsum_nonneg fun v => by unfold Bg.latticeRadius; positivity
  let g := fieldLocalize ζ h m f
  let u := fieldLocalize ζ h m (fieldLap f)
  let q := convolution K s g - s^2 • fieldLap g
  let r := fieldLap g - u
  let p := m^2 • q + r
  obtain ⟨_, hgi, hg, _, _, _, hgj, _⟩ := hloc m hm f hf hj
  have hgj' : fieldJet 4 g < ⊤ :=
    lt_of_le_of_lt hgj (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj)
  have hgb : (fieldJet 4 g).toReal ≤ C * A := by
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne) hgj
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at he
  have hb (k : ℕ) (hk : k ≤ 4) (x : E2) :
      ‖iteratedFDeriv ℝ k g x‖ ≤ C * A * decay x :=
    (decay_bound hk hgj' x).trans (mul_le_mul_of_nonneg_right hgb (decay_nonneg x))
  obtain ⟨hqi, hqw, hqb⟩ :=
    convolution_error hK heven hzero hmom hg (mul_nonneg hC.le hA) hb hs.le hs₁
  obtain ⟨hri, hrw, hrb⟩ := herror hm hf hj
  obtain ⟨hpi, hpw, hpb⟩ := weighted_add (sq_nonneg m) hqi hri hqw hrw
  have hp : p = m^2 • convolution K s g - u := by
    ext x
    dsimp [p, q, r]
    have hs' : m^2 * s^2 = 1 := by dsimp [s]; field_simp
    nlinarith only [congrArg (fun t : ℝ => t * fieldLap g x) hs']
  have hconv := convolution_integral (summable_abs_kernel hK) hg.continuous hgi s le_rfl
  have hconv0 : (∫ x, convolution K s g x) = 0 := by
    rw [hconv.2]
    simp_rw [integral_add_right_eq_self, tsum_mul_right, hzero, zero_mul]
  obtain ⟨hfi, hf0⟩ := lap_mass_zero_of_jet hf hj
  have hu := localize_integral hζ hh (continuous_lap (hf.of_le (by norm_num))) hfi m
  have hp0 : (∫ x, p x) = 0 := by
    rw [hp]
    change (∫ x, m^2 * convolution K s g x - u x) = 0
    rw [integral_sub (hconv.1.const_mul _) hu.1, integral_const_mul, hconv0, hu.2, hf0]
    ring
  have hd (z : Lattice) : fieldWeight s p z =
      m^2 * (∑' v, K v * fieldWeight s g (z+v)) - fieldWeight s u z := by
    unfold fieldWeight Bg.cellMass
    rw [hp]
    change (∫ x in Bg.gridCell 0 s z, m^2 * convolution K s g x - u x) = _
    rw [integral_sub (hconv.1.const_mul _).integrableOn hu.1.integrableOn, integral_const_mul]
    change m^2 * fieldWeight s (convolution K s g) z - fieldWeight s u z = _
    rw [convolution_cell (summable_abs_kernel hK) hg.continuous hgi]
    rfl
  have hmass := Bg.Cell.hasSum_gridIntegral 0 hs hpi
  have hmass' : (∑' z, fieldWeight s p z) = 0 := hmass.tsum_eq.trans hp0
  obtain ⟨hws, hwb⟩ := weighted_cells hs hs₁ hpi hpw
  let d : Lattice → ℝ := fun z =>
    m^2 * (∑' v, K v * fieldWeight s g (z+v)) - fieldWeight s u z
  change Summable (fun z => (1 + Bg.latticeRadius z / m) * |d z|) ∧
    (∑' z, d z) = 0 ∧
    (∑' z, (1 + Bg.latticeRadius z / m) * |d z|) ≤
      3 * (768*C*I + D + 1) * (1 + M) * A / m^2
  have hd' : d = fieldWeight s p := funext fun z => (hd z).symm
  have hradius (z : Lattice) : Bg.latticeRadius z / m = s * Bg.latticeRadius z := by
    dsimp [s]
    ring
  simp_rw [hradius, hd']
  refine ⟨hws, hmass', hwb.trans ?_⟩
  have hbound := hpb.trans (add_le_add (mul_le_mul_of_nonneg_left hqb (sq_nonneg m)) hrb)
  have hs' : m^2 * s^4 = s^2 := by dsimp [s]; field_simp
  have hs'' : s^2 = 1 / m^2 := by dsimp [s]; rw [inv_pow, one_div]
  calc
    _ ≤ 3 * (m^2 * (768 * (C * A) * s^4 * I * M) + D * A * s^2) := by
      exact mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = 3 * (768 * C * I * M + D) * A * s^2 := by
      linear_combination (3 * 768 * C * A * I * M) * hs'
    _ ≤ 3 * (768 * C * I + D + 1) * (1 + M) * A * s^2 := by
      have H : 0 ≤ (768*C*I + 1 + D*M + M) * (A*s^2) := by positivity
      nlinarith only [H]
    _ = _ := by rw [hs'']; dsimp [M, A]; ring

end SigmaModel
