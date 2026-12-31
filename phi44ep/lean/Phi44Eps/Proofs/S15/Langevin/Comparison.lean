module

public import Phi44Eps.Proofs.S15.Langevin.PathMap
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.S15.Langevin.Flow
import Phi44Eps.Proofs.S15.Langevin.NoiseMaximum
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The expected difference of a solution and the solution for the data in a cube

Step 2 of the proof of Proposition 15.6 (`paper/phi44eps.tex`, lines 5698–5706). Here every solution, on a torus or on `ℤ³`, is compared with the solution on `ℤ³` for the same initial field
and noise in a finite set `S` and zero data outside. The bound contains the weight of the complement of `S` and the difference of the masses, and nothing else depends on the torus. The noises
at different sites need not be independent, so the periodic noise of a torus is allowed.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs.TorusLimit

open DynWeight

variable {ε g : ℝ}

/-- The integral of a spin over a time interval. -/
private noncomputable def timeSum (T : ℝ≥0) (x : Site) (u : C(ℝ≥0, Field)) : ℝ≥0∞ := ∫⁻ s in Icc (0 : ℝ) T, ‖u s.toNNReal x‖ₑ

private theorem measurable_spin (x : Site) : Measurable fun q : C(ℝ≥0, Field) × ℝ => ‖q.1 q.2.toNNReal x‖ₑ := by
  have h : Continuous fun q : C(ℝ≥0, Field) × ℝ => q.1 q.2.toNNReal :=
    ContinuousEval.continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  exact ((continuous_apply x).comp h).measurable.enorm

private theorem measurable_timeSum (T : ℝ≥0) (x : Site) : Measurable (timeSum T x) := (measurable_spin x).lintegral_prod_right'

private theorem lintegral_timeSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → C(ℝ≥0, Field)} (hZ : AEMeasurable Z P) {x : Site}
    {M : ℝ≥0∞} (h : ∀ t, ∫⁻ ω, ‖Z ω t x‖ₑ ∂P ≤ M) (T : ℝ≥0) : ∫⁻ ω, timeSum T x (Z ω) ∂P ≤ M * T := by
  have hP : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  rw [← lintegral_map' (measurable_timeSum T x).aemeasurable hZ]
  unfold timeSum
  rw [lintegral_lintegral_swap (measurable_spin x).aemeasurable]
  have h1 : ∀ s : ℝ, ∫⁻ u, ‖u s.toNNReal x‖ₑ ∂P.map Z ≤ M := fun s => by
    have hm : Measurable fun u : C(ℝ≥0, Field) => ‖u s.toNNReal x‖ₑ := (measurable_spin x).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map' hm.aemeasurable hZ]
    exact h _
  refine (lintegral_mono fun s => h1 s).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- **The cut.** The probability that the solution with the mass `m'` differs at the site `x` before the time `T` by at least `d` from the solution with the mass `m` and the data in `S`.
The first moments of the solution are needed only if the masses differ. -/
theorem exists_cut_bound (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) (m : ℝ) (M T : ℝ≥0) : ∃ C : ℝ≥0, ∀ (S : Finset Site) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure Field) [IsProbabilityMeasure ν] (V : Site → ℝ≥0 → Ω → ℝ) (m' : ℝ) (Z Z' : Field × Ω → C(ℝ≥0, Field)),
    (∀ x, IsBrownianReal (V x) P) → AEMeasurable Z (ν.prod P) → (∀ᵐ z ∂ν.prod P, Solves ε m' g (z.1, noisePath V z.2) (Z z)) →
    (∀ᵐ z ∂ν.prod P, Solves ε m g (cutData S (z.1, noisePath V z.2)) (Z' z)) → (∀ x, ∫⁻ ψ, ‖ψ x‖ₑ ∂ν ≤ M) → (m = m' ∨ ∀ t x, ∫⁻ z, ‖Z z t x‖ₑ ∂ν.prod P ≤ M) →
    ∀ (x : Site) (d : ℝ), 0 < d → ν.prod P {z | ∃ t ≤ T, d ≤ |Z z t x - Z' z t x|} ≤
      C * ((∑' y, if y ∈ S then 0 else ENNReal.ofReal (dynamicsWeight ε y)) + ENNReal.ofReal |m - m'|) / ENNReal.ofReal (dynamicsWeight ε x * d) := by
  obtain ⟨K, hK0, hK⟩ := exists_compare hε m
  obtain ⟨N, hN0, hN⟩ := exists_maximum_bound T
  have hpos := fun x => dynamicsWeight_pos ε x
  have hsumm := summable_dynamicsWeight hε.1
  set w : Site → ℝ≥0∞ := fun x => ENNReal.ofReal (dynamicsWeight ε x) with hw
  have hwt : ∑' x, w x < ⊤ := hsumm.tsum_ofReal_lt_top
  set E : ℝ := 2 * Real.exp ((2 * K + 1) * T) with hE
  have hE0 : 0 < E := by positivity
  set A : ℝ≥0∞ := M + 4 * ENNReal.ofReal N with hA
  set B : ℝ≥0∞ := 2 * (M * T) * ∑' x, w x with hB
  have hAt : A < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  have hBt : B < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)) hwt
  have hCt : ENNReal.ofReal E * (A + B) ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hAt, hBt⟩)).ne
  refine ⟨(ENNReal.ofReal E * (A + B)).toNNReal, fun S Ω _ P _ ν _ V m' Z Z' hV hZ hs hs' hν hM x d hd => ?_⟩
  rw [ENNReal.coe_toNNReal hCt]
  choose b hbm hbN hb using fun y => hN Ω P (V y) (hV y)
  -- the bound of the difference of the data at the site `y`
  set D : Site → Field × Ω → ℝ≥0∞ := fun y z => (if y ∈ S then 0 else ‖z.1 y‖ₑ + 4 * b y z.2) + 2 * ENNReal.ofReal |m - m'| * timeSum T y (Z z) with hD
  set G : Field × Ω → ℝ≥0∞ := fun z => ∑' y, w y * D y z with hG
  have hm1 : ∀ y, AEMeasurable (fun z : Field × Ω => ‖z.1 y‖ₑ) (ν.prod P) := fun y => ((measurable_pi_apply y).comp measurable_fst).enorm.aemeasurable
  have hm2 : ∀ y, AEMeasurable (fun z : Field × Ω => b y z.2) (ν.prod P) := fun y => (hbm y).comp_snd
  have hm3 : ∀ y, AEMeasurable (fun z => timeSum T y (Z z)) (ν.prod P) := fun y => (measurable_timeSum T y).comp_aemeasurable hZ
  have hm4 : ∀ y, AEMeasurable (fun z : Field × Ω => if y ∈ S then 0 else ‖z.1 y‖ₑ + 4 * b y z.2) (ν.prod P) := fun y => by
    by_cases hy : y ∈ S
    · simp only [hy, ite_true]; exact aemeasurable_const
    · simp only [hy, ite_false]; exact (hm1 y).add ((hm2 y).const_mul _)
  have hDm : ∀ y, AEMeasurable (D y) (ν.prod P) := fun y => (hm4 y).add ((hm3 y).const_mul _)
  have hGm : AEMeasurable G (ν.prod P) := AEMeasurable.tsum fun y => (hDm y).const_mul _
  have hDi : ∀ y, ∫⁻ z, D y z ∂ν.prod P ≤ (if y ∈ S then 0 else A) + 2 * ENNReal.ofReal |m - m'| * (M * T) := fun y => by
    rw [hD, lintegral_add_left' (hm4 y), lintegral_const_mul'' _ (hm3 y)]
    refine add_le_add ?_ ?_
    swap
    · rcases hM with rfl | hM
      · simp
      · gcongr
        exact lintegral_timeSum_le hZ (fun t => hM t y) T
    by_cases hy : y ∈ S
    · simp only [hy, ite_true, lintegral_zero, le_refl]
    · simp only [hy, ite_false]
      rw [lintegral_add_left' (hm1 y), lintegral_const_mul'' _ (hm2 y), lintegral_prod _ (hm1 y), lintegral_prod _ (hm2 y)]
      simp only [lintegral_const, measure_univ, mul_one]
      exact add_le_add (hν y) (by gcongr; exact hbN y)
  set τ : ℝ≥0∞ := ∑' y, if y ∈ S then 0 else w y with hτ
  have hGi : ∫⁻ z, G z ∂ν.prod P ≤ (A + B) * (τ + ENNReal.ofReal |m - m'|) := by
    rw [hG, lintegral_tsum fun y => (hDm y).const_mul _]
    calc ∑' y, ∫⁻ z, w y * D y z ∂ν.prod P ≤ ∑' y, ((if y ∈ S then 0 else w y) * A + w y * (2 * ENNReal.ofReal |m - m'| * (M * T))) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [lintegral_const_mul'' _ (hDm y)]
          refine (mul_le_mul_right (hDi y) _).trans_eq ?_
          rw [mul_add]
          congr 1
          split_ifs <;> simp
      _ = τ * A + B * ENNReal.ofReal |m - m'| := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hB]
          ring
      _ ≤ (A + B) * τ + (A + B) * ENNReal.ofReal |m - m'| := by
          rw [mul_comm τ]
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := (mul_add _ _ _).symm
  have hτt : τ < ⊤ := (ENNReal.tsum_le_tsum fun y => by split_ifs <;> simp).trans_lt hwt
  have hGt : ∀ᵐ z ∂ν.prod P, G z < ⊤ :=
    ae_lt_top' hGm (hGi.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hAt, hBt⟩) (ENNReal.add_lt_top.2 ⟨hτt, ENNReal.ofReal_lt_top⟩))).ne
  have hb' : ∀ᵐ z ∂ν.prod P, ∀ y, ∀ s ≤ T, ENNReal.ofReal |V y s z.2| ≤ b y z.2 := by
    have h1 : ∀ᵐ ω ∂P, ∀ y, ∀ s ≤ T, ENNReal.ofReal |V y s ω| ≤ b y ω := ae_all_iff.2 hb
    exact Measure.quasiMeasurePreserving_snd.ae h1
  have key : ∀ᵐ z ∂ν.prod P, (∃ t ≤ T, d ≤ |Z z t x - Z' z t x|) → ENNReal.ofReal (dynamicsWeight ε x * d) ≤ ENNReal.ofReal E * G z := by
    filter_upwards [hs, hs', hGt, hb'] with z h1 h2 h3 h4 ⟨t, ht, hdt⟩
    have hDt : ∀ y, D y z ≠ ⊤ := fun y hy => by
      have h5 : w y * D y z < ⊤ := (ENNReal.le_tsum (f := fun y => w y * D y z) y).trans_lt h3
      rw [hy, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hpos y)).ne'] at h5
      exact lt_irrefl _ h5
    have hwD : ∀ y, dynamicsWeight ε y * (D y z).toReal = (w y * D y z).toReal := fun y => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos y).le]
    have hsum : Summable fun y => dynamicsWeight ε y * (D y z).toReal := by
      simp only [hwD]
      exact ENNReal.summable_toReal h3.ne
    have hint : ∀ y, ENNReal.ofReal (∫ s in (0 : ℝ)..T, |Z z s.toNNReal y|) = timeSum T y (Z z) := fun y => by
      have hc : Continuous fun s : ℝ => |Z z s.toNNReal y| := ((h1.path.continuous y).comp continuous_real_toNNReal).abs
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T), ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc (.of_forall fun _ => abs_nonneg _)]
      simp only [timeSum, Real.enorm_eq_ofReal_abs]
    set v : Site → ℝ := fun y => if y ∈ S then 0 else (b y z.2).toReal with hv
    have hbt : ∀ y ∉ S, b y z.2 ≠ ⊤ := fun y hy htop => hDt y (by simp [hD, hy, htop])
    have h5 := hK g m' _ _ (Z' z) (Z z) hg (h2.zero ▸ h2.initial) h2.driver h2.path (h1.zero ▸ h1.initial) h1.driver h1.path T v (fun y => (D y z).toReal)
      (fun y s hsT => ?_) (fun y => ?_) hsum t ht x
    · have h6 : ∑' y, dynamicsWeight ε y * (D y z).toReal = (G z).toReal := by
        simp only [hwD]
        exact (ENNReal.tsum_toReal_eq fun y => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt y)).symm
      rw [h6, abs_sub_comm] at h5
      rw [← ENNReal.ofReal_toReal h3.ne, ← ENNReal.ofReal_mul hE0.le]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hdt (hpos x).le).trans (h5.trans_eq ?_))
      rw [hE]
      ring
    · by_cases hy : y ∈ S
      · simp [hv, cutData, hy]
      · simp only [hv, cutData, hy, ite_false, zero_sub, abs_neg]
        exact (ENNReal.ofReal_le_iff_le_toReal (hbt y hy)).1 (h4 y s hsT)
    · refine (ENNReal.ofReal_le_iff_le_toReal (hDt y)).1 ?_
      have h7 : 0 ≤ ∫ s in (0 : ℝ)..T, |Z z s.toNNReal y| := intervalIntegral.integral_nonneg T.2 fun _ _ => abs_nonneg _
      have h8 : ENNReal.ofReal (2 * (|m - m'| * ∫ s in (0 : ℝ)..T, |Z z s.toNNReal y|)) = 2 * ENNReal.ofReal |m - m'| * timeSum T y (Z z) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (abs_nonneg _), hint, ENNReal.ofReal_ofNat, mul_assoc]
      rw [h2.zero, h1.zero]
      by_cases hy : y ∈ S
      · simp only [hv, hD, cutData, hy, ite_true, sub_self, abs_zero, mul_zero, zero_add]
        exact h8.le
      · simp only [hv, hD, cutData, hy, ite_false, zero_sub, abs_neg]
        rw [ENNReal.ofReal_add (by positivity) (by positivity), h8, ENNReal.ofReal_add (abs_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal (hbt y hy), Real.enorm_eq_ofReal_abs, ENNReal.ofReal_ofNat]
  have hx : 0 < dynamicsWeight ε x * d := mul_pos (hpos x) hd
  calc ν.prod P {z | ∃ t ≤ T, d ≤ |Z z t x - Z' z t x|} ≤ ν.prod P {z | ENNReal.ofReal (dynamicsWeight ε x * d) ≤ ENNReal.ofReal E * G z} := measure_mono_ae key
    _ ≤ (∫⁻ z, ENNReal.ofReal E * G z ∂ν.prod P) / ENNReal.ofReal (dynamicsWeight ε x * d) :=
        meas_ge_le_lintegral_div (hGm.const_mul _) (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [lintegral_const_mul'' _ hGm, mul_assoc]
        gcongr

end Phi44Eps.Proofs.TorusLimit
