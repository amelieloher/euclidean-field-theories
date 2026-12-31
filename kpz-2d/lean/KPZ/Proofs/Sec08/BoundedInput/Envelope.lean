module

public import KPZ.Proofs.Sec08.BoundedInput.Seed
import KPZ.Proofs.Sec08.Chaining.Minkowski
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Dyadic annuli for the weighted input envelope
(Step 1 of the proof of Lemma 8.11). -/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.BoundedInputProof

/-- Step 1, with the envelope constructed by an absolutely summable dyadic majorant. -/
public theorem exists_envelope :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {H : Ω → Height} (_hH : Measurable H) {l : ℝ≥0∞}
      (_hl : 0 < l) (_hlt : l < ⊤) (_hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)),
    ∀ {p B : ℝ}, 1 ≤ p → 0 ≤ B →
      (∀ R : ℝ, 1 ≤ R → eLpNorm (fun ω => spatialSup R (H ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (B * R ^ (3 / 4 : ℝ))) →
      ∀ r : ℝ, 1 ≤ r → ∃ Λ : Ω → ℝ,
        MemLp Λ (ENNReal.ofReal p) P ∧ eLpNorm Λ (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * B) ∧
        ∀ᵐ ω ∂P, 0 ≤ Λ ω ∧ ∀ x : Plane, |smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0| ≤
          r ^ (3 / 4 : ℝ) * Λ ω * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ) := by
  let a := (2 : ℝ) ^ (3 / 4 : ℝ)
  let b := (2 : ℝ) ^ (-(9 / 10) : ℝ)
  let ρ := a * b
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hρ : 0 < ρ := mul_pos ha hb
  have hρ1 : ρ < 1 := by
    dsimp only [ρ, a, b]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let C := a / (1 - ρ)
  refine ⟨C, div_pos ha (sub_pos.mpr hρ1), ?_⟩
  intro Ω _ P H hH l hl hlt hper p B hp hB hnorm r hr
  have hr0 := zero_lt_one.trans_le hr
  let h := r ^ (3 / 4 : ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos hr0 _
  let R (j : ℕ) := (2 : ℝ) ^ (j + 1) * r
  have hR (j : ℕ) : 1 ≤ R j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hr
  let c (j : ℕ) := b ^ j / h
  have hc (j : ℕ) : 0 < c j := div_pos (pow_pos hb _) hh
  let Y (j : ℕ) (ω : Ω) := ENNReal.ofReal (c j) * spatialSup (R j) (H ω)
  have hm (j : ℕ) : AEMeasurable (fun ω => spatialSup (R j) (H ω)) P :=
    aemeasurable_spatialSup hH hl hlt hper (zero_le_one.trans (hR j))
  have hYm (j : ℕ) : AEMeasurable (Y j) P := aemeasurable_const.mul (hm j)
  let Λe (ω : Ω) := ∑' j, Y j ω
  have hΛm : AEMeasurable Λe P := AEMeasurable.tsum hYm
  have hY (j : ℕ) : eLpNorm (Y j) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((a * B) * ρ ^ j) := by
    have hhj : R j ^ (3 / 4 : ℝ) = a ^ (j + 1) * h := by
      dsimp only [R, a]
      rw [Real.mul_rpow (by positivity) hr0.le, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm ((j + 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast]
    calc
      _ ≤ ENNReal.ofReal (c j) * eLpNorm (fun ω => spatialSup (R j) (H ω)) (ENNReal.ofReal p) P := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (hYm j).aestronglyMeasurable
        exact ae_of_all _ fun ω => by simp only [enorm_eq_self, Y, le_refl]
      _ ≤ ENNReal.ofReal (c j) * ENNReal.ofReal (B * R j ^ (3 / 4 : ℝ)) := by gcongr; exact hnorm _ (hR j)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (hc j).le, hhj]
        congr 1
        dsimp only [c, ρ]
        rw [mul_pow, pow_succ]
        field_simp
  have hΛnorm : eLpNorm Λe (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * B) := by
    apply (Chaining.eLpNorm_tsum_le Y hYm (by simpa using ENNReal.ofReal_le_ofReal hp)
      ENNReal.ofReal_ne_top).trans
    calc
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((a * B) * ρ ^ j) := ENNReal.tsum_le_tsum hY
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_geometric_of_lt_one hρ.le hρ1).mul_left _)]
        dsimp only [C]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ1]
        congr 1
        ring
  have hmem : eLpNorm Λe (ENNReal.ofReal p) P < ⊤ :=
    hΛnorm.trans_lt ENNReal.ofReal_lt_top
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : ∀ᵐ ω ∂P, Λe ω ≠ ⊤ := by
    have hmom : (∫⁻ ω, (Λe ω) ^ p ∂P) ≠ ⊤ := by
      intro htop
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity : ENNReal.ofReal p ≠ 0)
        ENNReal.ofReal_ne_top hΛm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hmem
      simp only [enorm_eq_self, htop, ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / p),
        lt_irrefl] at hmem
    filter_upwards [ae_lt_top' (hΛm.pow_const p) hmom] with ω hω
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos hp0] at hω
    exact (lt_irrefl _ hω)
  let Λ (ω : Ω) := (Λe ω).toReal
  have hΛreal : eLpNorm Λ (ENNReal.ofReal p) P ≤ eLpNorm Λe (ENNReal.ofReal p) P := by
    apply eLpNorm_mono_enorm_ae hΛm.ennreal_toReal.aestronglyMeasurable
    filter_upwards [hfin] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω,
      enorm_eq_self]
  refine ⟨Λ, hΛreal.trans_lt hmem,
    hΛreal.trans hΛnorm, ?_⟩
  filter_upwards [hfin] with ω hω
  refine ⟨ENNReal.toReal_nonneg, fun x => ?_⟩
  let z := 1 + ‖x‖ / r
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hz (by norm_num : (1 : ℝ) < 2)
  have hx : ‖x‖ ≤ R j := by
    apply (div_le_iff₀ hr0).1
    change ‖x‖ / r ≤ (2 : ℝ) ^ (j + 1)
    dsimp only [z] at hj'
    linarith
  let u := |smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0|
  have hu : ENNReal.ofReal u ≤ spatialSup (R j) (H ω) := by
    unfold spatialSup
    exact le_iSup (fun v : {x : Plane // ‖x‖ ≤ R j} =>
      ENNReal.ofReal |smoothedHeight 1 (H ω) v - smoothedHeight 1 (H ω) 0|) ⟨x, hx⟩
  have hsum : ENNReal.ofReal (c j * u) ≤ Λe ω := by
    rw [ENNReal.ofReal_mul (hc j).le]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (ENNReal.le_tsum (f := fun k => Y k ω) j)
  have hule : c j * u ≤ Λ ω := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    simpa only [Λ, ENNReal.ofReal_toReal hω] using hsum
  have hcz : 1 ≤ b ^ j * z ^ (9 / 10 : ℝ) := by
    have hz' := Real.rpow_le_rpow (by positivity) hj (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (j : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hz'
    have hba : b * (2 : ℝ) ^ (9 / 10 : ℝ) = 1 := by
      dsimp only [b]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
    have hone : b ^ j * ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ j = 1 := by rw [← mul_pow, hba, one_pow]
    rw [← hone]
    exact mul_le_mul_of_nonneg_left hz' (by positivity)
  change u ≤ h * Λ ω * z ^ (9 / 10 : ℝ)
  calc
    u ≤ u * (b ^ j * z ^ (9 / 10 : ℝ)) := le_mul_of_one_le_right (abs_nonneg _) hcz
    _ = h * (c j * u) * z ^ (9 / 10 : ℝ) := by dsimp only [c]; field_simp
    _ ≤ _ := by gcongr

end KPZ.BoundedInputProof
