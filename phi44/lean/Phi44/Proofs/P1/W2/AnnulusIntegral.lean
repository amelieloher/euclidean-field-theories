module

public import Phi44.Defs.P1.LatticeOps
import Phi44.Proofs.P1.W2.Dispersion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The momentum-annulus lower bound used in paper lines 3417–3420. -/

public noncomputable section

open MeasureTheory Set WithLp Metric
open scoped ENNReal

namespace Phi44.Proofs.W2

local notation "X" => Fin 4 → ℝ
local notation "E" => EuclideanSpace ℝ (Fin 4)

private def annulus : Set E := {q | ‖q‖ ∈ Icc 1 2}

private theorem annulus_measurable : MeasurableSet annulus :=
  isClosed_Icc.measurableSet.preimage continuous_norm.measurable

private theorem annulus_volume_pos : 0 < (volume annulus).toReal := by
  let c : E := EuclideanSpace.single (0 : Fin 4) (3 / 2 : ℝ)
  have hc : ‖c‖ = 3 / 2 := by rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have he : ball c (1 / 4) ⊆ annulus := by
    intro x hx
    have hh := abs_norm_sub_norm_le x c
    rw [hc] at hh
    rw [mem_ball, dist_eq_norm] at hx
    exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
  have ht : annulus ⊆ closedBall 0 2 := fun _ hx => mem_closedBall_zero_iff.mpr hx.2
  exact ENNReal.toReal_pos ((measure_ball_pos _ _ (by norm_num : (0 : ℝ) < 1 / 4)).trans_le
    (measure_mono he)).ne' (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono ht))

private theorem norm_toLp' (q : X) : ‖(toLp 2 q : E)‖ = euclidNorm q := by
  rw [EuclideanSpace.norm_eq, euclidNorm]
  simp only [Real.norm_eq_abs, sq_abs]

private def annulusAt (R : ℝ) : Set X := {p | R * euclidNorm p ∈ Icc 1 2}

private theorem annulusAt_measurable (R : ℝ) : MeasurableSet (annulusAt R) := by
  unfold annulusAt
  exact isClosed_Icc.measurableSet.preimage (by unfold euclidNorm; fun_prop)

private theorem annulusAt_volume {R : ℝ} (hR : 0 < R) :
    (volume (annulusAt R)).toReal = (R ^ 4)⁻¹ * (volume annulus).toReal := by
  let e := MeasurableEquiv.toLp 2 X
  have he : MeasurePreserving e volume volume := (PiLp.volume_preserving_ofLp (Fin 4)).symm e.symm
  have hp : (fun p : X => R • (e p : E)) ⁻¹' annulus = annulusAt R := by
    ext p
    change ‖R • (toLp 2 p : E)‖ ∈ Icc 1 2 ↔ R * euclidNorm p ∈ Icc 1 2
    rw [norm_smul, Real.norm_of_nonneg hR.le, norm_toLp']
  have hm : Measurable (fun x : E => R • x) := (continuous_id.const_smul R).measurable
  have hmap : Measure.map (fun p : X => R • (e p : E)) volume =
      ENNReal.ofReal ((R ^ 4)⁻¹) • (volume : Measure E) := by
    change Measure.map ((fun x : E => R • x) ∘ e) volume = _
    rw [← Measure.map_map hm e.measurable, he.map_eq, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]
  have hv := congrArg (fun μ : Measure E => μ annulus) hmap
  have hm' : Measurable (fun p : X => R • (e p : E)) := hm.comp e.measurable
  rw [Measure.map_apply hm' annulus_measurable, hp, Measure.smul_apply, smul_eq_mul] at hv
  rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem annulusAt_subset {R : ℝ} (hR : 1 ≤ R) : annulusAt R ⊆ brillouinZone := by
  intro p hp
  have hr : euclidNorm p ≤ 2 := by
    have h := (show R * euclidNorm p ∈ Icc 1 2 from hp).2
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) hR).trans h
  have hh (i : Fin 4) : |p i| ≤ Real.pi := by
    have hc := PiLp.norm_apply_le (p := 2) (toLp 2 p : E) i
    rw [norm_toLp'] at hc
    exact hc.trans (hr.trans (by linarith [Real.pi_gt_three]))
  exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩

/-- A positive annulus bound on the rescaled lattice tests turns the
spectral excess into a uniform lower bound for the variance difference. -/
theorem annulusIntegral_lower :
    ∃ B > (0 : ℝ), ∀ {g c ν R m : ℝ}, 0 < g → 0 ≤ c → 0 ≤ m → 1 ≤ R →
      ∀ (v : Site →₀ ℝ) (G : X → ℝ),
        (∀ᵐ p : X, p ∈ brillouinZone →
          0 ≤ latticeSymbol p * G p - ν⁻¹ ∧
          (1 ≤ R * euclidNorm p → c / (g⁻¹ + Real.log R) ≤ latticeSymbol p * G p - ν⁻¹)) →
        (∀ q : X, euclidNorm q ≤ 2 →
          m ≤ ‖(R⁻¹ : ℝ) • latticeFourier v (fun i => q i / R)‖) →
        IntegrableOn (fun p => ‖latticeFourier v p‖ ^ 2 * (G p - ν⁻¹ * (latticeSymbol p)⁻¹))
          brillouinZone →
        B * m ^ 2 * (c / (g⁻¹ + Real.log R)) ≤
          ∫ p in brillouinZone, ‖latticeFourier v p‖ ^ 2 * (G p - ν⁻¹ * (latticeSymbol p)⁻¹) := by
  refine ⟨(volume annulus).toReal / 4, by positivity [annulus_volume_pos], ?_⟩
  intro g c ν R m hg hc hm hR v G hgap htest hi
  let d := c / (g⁻¹ + Real.log R)
  have hden : 0 < g⁻¹ + Real.log R := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Real.log_nonneg hR)
  have hd : 0 ≤ d := div_nonneg hc hden.le
  let F (p : X) := ‖latticeFourier v p‖ ^ 2 * (G p - ν⁻¹ * (latticeSymbol p)⁻¹)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let D := m ^ 2 * R ^ 4 * d / 4
  have hpoint : ∀ᵐ p ∂volume.restrict brillouinZone, (annulusAt R).indicator (fun _ => D) p ≤ F p := by
    have hae := (ae_restrict_iff' (isClosed_Icc.measurableSet : MeasurableSet brillouinZone)).2 hgap
    have hp₀ : ∀ᵐ p : X, p ≠ 0 := (volume : Measure X).ae_ne 0
    filter_upwards [hae, ae_restrict_mem (isClosed_Icc.measurableSet : MeasurableSet brillouinZone),
      ae_restrict_of_ae hp₀] with p h₁ hp hp'
    have hgap := h₁
    have hr : 0 < euclidNorm p := by
      rw [← norm_toLp']
      exact norm_pos_iff.mpr (fun h => hp' (toLp_injective 2 h))
    have hω : 0 < latticeSymbol p :=
      (show 0 < 4 / Real.pi ^ 2 * euclidNorm p ^ 2 by positivity).trans_le (normSq_le_latticeSymbol hp)
    have hF : F p = ‖latticeFourier v p‖ ^ 2 *
        ((latticeSymbol p * G p - ν⁻¹) * (latticeSymbol p)⁻¹) := by
      unfold F
      field_simp
    by_cases hband : p ∈ annulusAt R
    · rw [indicator_of_mem hband, hF]
      let q : X := R • p
      have hq : euclidNorm q = R * euclidNorm p := by
        rw [← norm_toLp', ← norm_toLp', show (toLp 2 q : E) = R • toLp 2 p from rfl,
          norm_smul, Real.norm_of_nonneg hR₀.le]
      have hband' : R * euclidNorm p ∈ Icc 1 2 := hband
      have he (i : Fin 4) : q i / R = p i := by
        change R * p i / R = p i
        field_simp
      have hv := htest q (hq.trans_le hband'.2)
      simp only [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)] at hv
      have hv' : m * R ≤ ‖latticeFourier v p‖ := by
        simpa only [mul_comm m R] using (le_inv_mul_iff₀ hR₀).mp hv
      have hsmall : euclidNorm p ≤ 2 / R := (le_div_iff₀ hR₀).2 (by simpa only [mul_comm] using hband'.2)
      have hinv : R ^ 2 / 4 ≤ (latticeSymbol p)⁻¹ := by
        have hω' := (latticeSymbol_le_normSq p).trans (pow_le_pow_left₀ hr.le hsmall 2)
        exact (show R ^ 2 / 4 = ((2 / R) ^ 2)⁻¹ by field_simp; norm_num).le.trans (inv_anti₀ hω hω')
      calc
        D = (m * R) ^ 2 * (d * (R ^ 2 / 4)) := by dsimp [D]; ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hv' 2)
          (mul_le_mul (hgap.2 hband'.1) hinv (by positivity) hgap.1) (by positivity) (sq_nonneg _)
    · rw [indicator_of_notMem hband, hF]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hgap.1 (inv_nonneg.mpr hω.le))
  have hs : MeasurableSet (annulusAt R) := annulusAt_measurable R
  have hvol : (volume.restrict brillouinZone) (annulusAt R) = volume (annulusAt R) := by
    rw [Measure.restrict_apply hs, inter_eq_left.mpr (annulusAt_subset hR)]
  let _ : IsFiniteMeasure ((volume : Measure X).restrict brillouinZone) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hfinite : Integrable ((annulusAt R).indicator (fun _ => D)) (volume.restrict brillouinZone) :=
    (integrable_const D).indicator hs
  have hmI := integral_mono_ae hfinite hi hpoint
  rw [integral_indicator hs, setIntegral_const, measureReal_def, hvol, annulusAt_volume hR₀, smul_eq_mul] at hmI
  refine le_trans ?_ hmI
  change _ ≤ (R ^ 4)⁻¹ * (volume annulus).toReal * D
  dsimp only [D, d]
  exact le_of_eq (by field_simp)

end Phi44.Proofs.W2
