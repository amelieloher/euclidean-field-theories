module

public import KPZ.Proofs.Sec06.Measurements.UnitExpansion
import KPZ.Proofs.Sec06.Measurements.VelocityUnits
import KPZ.Proofs.Sec06.Measurements.VelocitySeries
import KPZ.Proofs.Foundations.WeakCoordinate.ChangeUnits
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sec05.Interval.Constants
import Mathlib.Analysis.Real.Pi.Bounds

/-! The two side-length regimes of the mean velocity expansion in
Step 4 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Foundations

private theorem scale_range {a L u : ℝ} (ha : 1 ≤ a) (ha' : a ≤ L) (hu : 0 < u)
    (hL : u * Real.log L ≤ 1) :
    u * logShift a ≤ 1/2 ∧ u / (1 - u * logShift a) ≤ 2*u := by
  have ha₀ := zero_lt_one.trans_le ha
  have hlog := (mul_le_mul_of_nonneg_left (Real.log_le_log ha₀ ha') hu.le).trans hL
  have hb : u * logShift a ≤ 1/2 := by
    rw [logShift, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith only [hlog, Real.pi_gt_three]
  refine ⟨hb, (div_le_iff₀ (by linarith : 0 < 1 - u * logShift a)).mpr ?_⟩
  nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hb)]

public theorem velocity_expansion (H : ObservationExpansion.Stmt)
    (HJ : SampledFunctionExpansion.Stmt) (η : Mollifier) (k : ℕ) :
    ∃ U D : ℝ, 0 < U ∧ 0 < D ∧ ∃ A : ℝ → ℝ≥0∞ → ℕ → ℝ,
      (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        A d l 0 = 0 ∧ ∀ j ≤ k, |A d l j| ≤ D * l.toReal⁻¹) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v, WeakCoupling η U d v →
        ∀ μ, IsStationaryLaw η d v l μ →
          |velocity η d v l μ - expansionPolynomial k (referenceCoupling η d v) (A d l)| ≤
            D * referenceCoupling η d v ^ (k + 1) := by
  obtain ⟨V, C, hV, hC, G, hGc, hUnit⟩ := unit_velocity_expansion H HJ η k
  obtain ⟨W, E, hW, hE, hVelocity⟩ := velocity_bound η
  obtain ⟨R, hR, hChange⟩ := referenceCouplingChangeUnits η
  obtain ⟨S, hS, hS₁, hWindow⟩ := weak_log_window k
  obtain ⟨F, hF, hSeries⟩ := velocityPolynomial_change k
  let U := min R (min S (min V W / 2))
  have hU : 0 < U := lt_min hR (lt_min hS (div_pos (lt_min hV hW) (by norm_num)))
  have hUR : U ≤ R := min_le_left _ _
  have hUS : U ≤ S := (min_le_right _ _).trans (min_le_left _ _)
  have hUvw : 2 * U ≤ min V W := by
    have hh : U ≤ min V W / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let B := (k : ℝ) * 2 ^ k * C * (k.factorial : ℝ) * Real.exp 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let D := 1 + C * 2 ^ (k+1) + F * C + 2 * E + ((k : ℝ)+1)*B
  have hD : 0 < D := by dsimp [D]; positivity
  have hDB : B ≤ D := by
    have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hB
    dsimp [D]
    nlinarith only [hb, mul_nonneg hC.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k+1)),
      mul_nonneg hF.le hC.le, hE.le]
  let A (d : ℝ) (l : ℝ≥0∞) := velocityCoefficient (G (d / l.toReal)) l.toReal
  have hA {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
      (j : ℕ) (hj : j ≤ k) : |A d l j| ≤ B * l.toReal⁻¹ := by
    have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
    have hd' : d / l.toReal ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hd.1 (zero_lt_one.trans_le hL),
      (div_le_one₀ (zero_lt_one.trans_le hL)).mpr (hd.2.trans hL)⟩
    exact velocityCoefficient_bound k hC.le hL (hGc _ hd').2 j hj
  refine ⟨U, D, hU, hD, A, ?_, ?_⟩
  · intro d hd l hl hlt
    exact ⟨velocityCoefficient_zero _ _, fun j hj => (hA hd hl hlt j hj).trans
      (mul_le_mul_of_nonneg_right hDB (inv_nonneg.mpr ENNReal.toReal_nonneg))⟩
  · intro Ω _ P _ l ξ hξ hl hlt d v hweak μ hμ
    let u := referenceCoupling η d v
    have hu : 0 < u := hweak.coupling_pos
    have huU : u ≤ U := hweak.coupling_le
    have hu₁ : u ≤ 1 := (huU.trans hUS).trans hS₁
    let L := l.toReal
    have hL : 1 ≤ L := by simpa using ENNReal.toReal_mono hlt.ne hl
    have hL₀ := zero_lt_one.trans_le hL
    let Lmax := (u ^ (k+1))⁻¹
    have hLmax : 1 ≤ Lmax := one_le_inv₀ (pow_pos hu _) |>.mpr (pow_le_one₀ hu.le hu₁)
    let a := min L Lmax
    have ha : 1 ≤ a := le_min hL hLmax
    have ha₀ := zero_lt_one.trans_le ha
    have haL : a ≤ L := min_le_left _ _
    have hda : d ≤ a := hweak.d_le_one.trans ha
    obtain ⟨hub, hu₂⟩ := scale_range ha (min_le_right _ _)
      hu (hWindow u ⟨hu, huU.trans hUS⟩)
    let l' := l / ENNReal.ofReal a
    let μ' := μ.map (dilateHeight a)
    have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hweak.d_le_one).trans hl
    obtain ⟨hμ', hγ⟩ := velocity_in_units hweak.d_pos hweak.v_pos.le hdl hlt hμ ha₀
    have hl' : 1 ≤ l' := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha₀).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [one_mul, ← ENNReal.ofReal_toReal hlt.ne]
      exact ENNReal.ofReal_le_ofReal haL
    have hlt' : l' < ⊤ :=
      ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha₀).ne'
    obtain ⟨hw', _, hu'⟩ := hChange d v (Interval.weakCoupling_mono hweak hUR) a hda
      (show u * logShift a < 1 from hub.trans_lt (by norm_num))
    have huV : u / (1-u*logShift a) ≤ V := (hu₂.trans (by linarith only [huU])).trans
      (hUvw.trans (min_le_left _ _))
    have huW : u / (1-u*logShift a) ≤ W := (hu₂.trans (by linarith only [huU])).trans
      (hUvw.trans (min_le_right _ _))
    have hγ' : velocity η d v l μ = (a ^ 2)⁻¹ * velocity η (d/a) v l' μ' := by
      rw [hγ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha₀.ne'), one_mul]
    have hapos : 0 ≤ (a ^ 2)⁻¹ := by positivity
    have hainv : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha)
    by_cases hside : L ≤ Lmax
    · have ha' : a = L := min_eq_left hside
      have hlone : l' = 1 := by
        change l / ENNReal.ofReal a = _
        rw [ha', ENNReal.ofReal_toReal hlt.ne, ENNReal.div_self (zero_lt_one.trans_le hl).ne' hlt.ne]
      have hμ₁ : IsStationaryLaw η (d/a) v 1 μ' := hlone ▸ hμ'
      obtain ⟨Ω', mΩ', P', ζ, hP', hζ⟩ := StationaryProof.exists_regular 1 (by norm_num)
      let := mΩ'
      let := hP'
      have hE₁ := hUnit Ω' P' ζ hζ (d/a) v (Interval.weakCoupling_mono hw' huV) μ' hμ₁
      change _ ≤ C * referenceCoupling η (d/a) v ^ (k+1) at hE₁
      rw [hu'] at hE₁
      have hd' : d / a ∈ Ioc (0 : ℝ) 1 := ⟨hw'.d_pos, hw'.d_le_one⟩
      have hseries := hSeries (G := G (d/a)) hC.le ha hu hub (hGc _ hd').1 (hGc _ hd').2
      have hEa : |velocity η d v l μ -
          (a ^ 2)⁻¹ * expansionPolynomial k (u / (1-u*logShift a)) (G (d/a))| ≤
          C * 2 ^ (k+1) * u ^ (k+1) := by
        rw [hγ', hlone, ← mul_sub, abs_mul, abs_of_nonneg hapos]
        have hP : 0 ≤ u / (1-u*logShift a) := div_nonneg hu.le (by linarith)
        calc
          _ ≤ (a ^ 2)⁻¹ * (C * (u / (1-u*logShift a)) ^ (k+1)) :=
            mul_le_mul_of_nonneg_left hE₁ hapos
          _ ≤ C * (2*u) ^ (k+1) := mul_le_mul hainv
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP hu₂ _) hC.le) (by positivity) zero_le_one
              |>.trans_eq (one_mul _)
          _ = _ := by rw [mul_pow]; ring
      have htotal := (abs_sub_le (velocity η d v l μ)
        ((a^2)⁻¹ * expansionPolynomial k (u/(1-u*logShift a)) (G (d/a)))
        (expansionPolynomial k u (velocityCoefficient (G (d/a)) a))).trans (add_le_add hEa hseries)
      rw [ha'] at htotal
      exact htotal.trans (by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu.le _)
        dsimp [D]
        linarith only [hE.le, mul_nonneg (by positivity : 0 ≤ (k : ℝ)+1) hB])
    · have ha' : a = Lmax := min_eq_right (le_of_not_ge hside)
      have hbig := hVelocity (d/a) v (Interval.weakCoupling_mono hw' huW) l' hl' hlt' μ' hμ'
      rw [hu'] at hbig
      have hh : (a ^ 2)⁻¹ ≤ u ^ (k+1) := by
        rw [ha']
        change ((u ^ (k+1))⁻¹ ^ 2)⁻¹ ≤ _
        rw [inv_pow, inv_inv, pow_two]
        exact mul_le_of_le_one_right (pow_nonneg hu.le _) (pow_le_one₀ hu.le hu₁)
      have hvel : |velocity η d v l μ| ≤ 2 * E * u ^ (k+1) := by
        rw [hγ', abs_mul, abs_of_nonneg hapos]
        calc
          _ ≤ u ^ (k+1) * (E * (u/(1-u*logShift a))) :=
            mul_le_mul hh hbig (abs_nonneg _) (pow_nonneg hu.le _)
          _ ≤ u ^ (k+1) * (E * 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu₂.trans (by linarith)) hE.le) (pow_nonneg hu.le _)
          _ = _ := by ring
      have hsmall : L⁻¹ ≤ u ^ (k+1) := by
        have hpos : 0 < Lmax := inv_pos.mpr (pow_pos hu _)
        exact (inv_anti₀ hpos (le_of_not_ge hside)).trans_eq (inv_inv _)
      have hPol : |expansionPolynomial k u (A d l)| ≤ ((k : ℝ)+1) * B * u ^ (k+1) := by
        unfold expansionPolynomial
        simp only [smul_eq_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ j ∈ Finset.range (k+1), B * u ^ (k+1) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [abs_mul, abs_of_nonneg (pow_nonneg hu.le _)]
            have hAj := (hA ⟨hweak.d_pos, hweak.d_le_one⟩ hl hlt j (by simpa using hj)).trans
              (mul_le_mul_of_nonneg_left hsmall hB)
            exact (mul_le_mul_of_nonneg_left hAj (pow_nonneg hu.le _)).trans
              (mul_le_of_le_one_left (mul_nonneg hB (pow_nonneg hu.le _)) (pow_le_one₀ hu.le hu₁))
          _ = _ := by simp [mul_assoc]
      exact (abs_sub _ _).trans ((add_le_add hvel hPol).trans (by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu.le _)
        dsimp [D]
        linarith only [mul_nonneg hC.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k+1)),
          mul_nonneg hF.le hC.le]))

end KPZ.MeasurementExpansion
