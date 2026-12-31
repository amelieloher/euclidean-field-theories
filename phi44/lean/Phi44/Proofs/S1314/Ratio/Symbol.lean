module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Proofs.S1314.Ratio.Taylor
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# The two-momentum estimate for the dynamical symbol

The inverse symbol extends to a tube. Its restriction to the first axis
and a Cauchy estimate give a bounded reciprocal in a disc, as in line 5104.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Phi44.Proofs.Ratio

private theorem abs_im_le_norm_axis (z : ℂ) :
    euclidNorm (fun i : Fin 4 => ((Pi.single 0 z : Fin 4 → ℂ) i).im) ≤ ‖z‖ := by
  have he : (fun i : Fin 4 => ((Pi.single 0 z : Fin 4 → ℂ) i).im) = axis z.im := by
    funext i
    by_cases hi : i = 0 <;> simp [axis, hi]
  rw [he, euclidNorm_axis]
  exact Complex.abs_im_le_norm z

private theorem real_axis_eq (t : ℝ) :
    (Pi.single 0 (t : ℂ) : Fin 4 → ℂ) = fun i => (axis t i : ℂ) := by
  funext i
  by_cases hi : i = 0 <;> simp [axis, hi]

private theorem inverse_extension {f : (Fin 4 → ℂ) → ℂ} {c R : ℝ} (hc : 0 < c)
    (hR : 1 ≤ R) (hf : AnalyticOnNhd ℂ f (imTube (c / max R 1)))
    (hB : ∀ z ∈ imTube (c / max R 1), ‖f z‖ ≤ 2) (h0 : 1 / 2 ≤ ‖f 0‖) :
    let F (z : ℂ) := (f (Pi.single 0 z))⁻¹
    DifferentiableOn ℂ F (closedBall 0 (c / (32 * R))) ∧
      ∀ z ∈ closedBall 0 (c / (32 * R)), ‖F z‖ ≤ 4 := by
  dsimp only
  rw [max_eq_left hR] at hf hB
  let L : ℂ →L[ℂ] (Fin 4 → ℂ) := ContinuousLinearMap.single ℂ (fun _ : Fin 4 => ℂ) 0
  let r := c / (2 * R)
  have hr : 0 < r := by dsimp [r]; positivity
  have hmaps : MapsTo L (closedBall 0 r) (imTube (c / R)) := by
    intro z hz
    change euclidNorm (fun i => ((Pi.single 0 z : Fin 4 → ℂ) i).im) < c / R
    have hz' : ‖z‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hz
    refine (abs_im_le_norm_axis z).trans_lt (hz'.trans_lt ?_)
    dsimp only [r]
    have hpos : 0 < c / R := by positivity
    rw [show c / (2 * R) = (c / R) / 2 by ring]
    linarith
  have hD : DifferentiableOn ℂ (fun z => f (L z)) (closedBall 0 r) :=
    hf.differentiableOn.comp L.differentiable.differentiableOn hmaps
  have hh (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : ‖f (L z)‖ ≤ 2 := hB _ (hmaps hz)
  have hL0 : 1 / 2 ≤ ‖f (L 0)‖ := by rwa [map_zero]
  have h := reciprocal_disc hr hD hh hL0
  rw [show r / 16 = c / (32 * R) by dsimp only [r]; ring] at h
  exact h

private theorem cast_symbol_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → Ω → Field} {R : ℝ} (hR : 0 < R)
    (hr : (dynSymbol φ P R 0).im = 0)
    (hlower : (R ^ 2)⁻¹ ≤ (dynSymbol φ P R 0).re)
    (hupper : R ^ 2 * (dynSymbol φ P R 0).re ≤ 2) :
    1 / 2 ≤ ‖((R : ℂ) ^ 2 * dynSymbol φ P R 0)⁻¹‖ := by
  have hre : 0 < (dynSymbol φ P R 0).re := lt_of_lt_of_le (by positivity) hlower
  have hcast : ((dynSymbol φ P R 0).re : ℂ) = dynSymbol φ P R 0 := by
    apply Complex.ext <;> simp [hr]
  rw [← hcast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [← one_div, le_div_iff₀ (by positivity)]
  linarith

/-- The uniform two-momentum estimate (e.twomomenta), lines 5104–5109. -/
public theorem symbol_two_momenta {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → Ω → Field} {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (hext : ∃ f : (Fin 4 → ℂ) → ℂ, AnalyticOnNhd ℂ f (imTube (c / max R 1)) ∧
      (∀ z ∈ imTube (c / max R 1), ‖f z‖ ≤ 2) ∧
      ∀ p : Fin 4 → ℝ, f (fun k => (p k : ℂ)) = ((R : ℂ) ^ 2 * dynSymbol φ P R p)⁻¹)
    (heven : ∀ p : Fin 4 → ℝ, dynSymbol φ P R (-p) = dynSymbol φ P R p)
    (hreal : (dynSymbol φ P R 0).im = 0)
    (hlower : (R ^ 2)⁻¹ ≤ (dynSymbol φ P R 0).re)
    (hupper : R ^ 2 * (dynSymbol φ P R 0).re ≤ 2)
    (hq : ∃ C δ : ℝ, 0 < δ ∧ ∀ p : Fin 4 → ℝ, euclidNorm p < δ →
      ‖dynSymbol φ P R p - ((dynMobilityAt φ P R)⁻¹ * ((R : ℂ) ^ 2)⁻¹ +
        dynStiffnessAt φ P R * (euclidNorm p : ℂ) ^ 2)‖ ≤ C * euclidNorm p ^ 4)
    {t : ℝ} (ht : R * |t| ≤ c / 128) :
    ‖(R : ℂ) ^ 2 * (16 * dynSymbol φ P R (axis t) - dynSymbol φ P R (axis (2 * t)) -
      15 * dynSymbol φ P R 0 - 12 * dynStiffnessAt φ P R * (t : ℂ) ^ 2)‖ ≤
      (640 * (32 / c) ^ 6) * (R * |t|) ^ 6 := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨f, hf, hB, hfr⟩ := hext
  have hf0 : 1 / 2 ≤ ‖f 0‖ := by
    have h := hfr 0
    simp only [Pi.zero_apply, Complex.ofReal_zero, ← Pi.zero_def] at h
    rw [h]
    exact cast_symbol_zero hR₀ hreal hlower hupper
  let F (z : ℂ) := (f (Pi.single 0 z))⁻¹
  obtain ⟨hD, hF⟩ := inverse_extension hc hR hf hB hf0
  have hFreal (t : ℝ) : F t = (R : ℂ) ^ 2 * dynSymbol φ P R (axis t) := by
    dsimp only [F]
    rw [real_axis_eq, hfr, inv_inv]
  have hFzero : F 0 = (R : ℂ) ^ 2 * dynSymbol φ P R 0 := by simpa [axis] using hFreal 0
  have hFeven (t : ℝ) : F (-t : ℝ) = F t := by
    rw [hFreal, hFreal, show axis (-t) = -axis t by
      funext i
      by_cases hi : i = 0 <;> simp [axis, hi], heven]
  have hFq : ∃ A d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
      ‖F t - (F 0 + ((R : ℂ) ^ 2 * dynStiffnessAt φ P R) * (t : ℂ) ^ 2)‖ ≤ A * |t| ^ 4 := by
    obtain ⟨A, d, hd, hq⟩ := hq
    refine ⟨R ^ 2 * A, d, hd, fun t ht => ?_⟩
    have h := hq (axis t) (by rwa [euclidNorm_axis])
    rw [euclidNorm_axis] at h
    have hsq : ((|t| : ℝ) : ℂ) ^ (2 : ℕ) = (t : ℂ) ^ 2 := by
      norm_cast
      exact sq_abs t
    rw [hsq] at h
    have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR₀.ne'
    have hη : (dynMobilityAt φ P R)⁻¹ * ((R : ℂ) ^ 2)⁻¹ = dynSymbol φ P R 0 := by
      rw [dynMobilityAt, inv_inv]
      field_simp
    rw [hη] at h
    rw [hFreal, hFzero, mul_assoc ((R : ℂ) ^ 2), ← mul_add, ← mul_sub, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have htr : |t| ≤ (c / (32 * R)) / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (le_div_iff₀ (by positivity : 0 < 32 * R)).mpr
    nlinarith only [ht]
  have h := analytic_two_momenta (f := F) (r := c / (32 * R)) (B := 4) (by positivity) (by norm_num)
    hD hF hFeven hFq htr
  rw [hFreal, hFreal, hFzero] at h
  convert h using 1
  · congr 1
    ring
  · rw [show |t| / (c / (32 * R)) = (32 / c) * (R * |t|) by field_simp, mul_pow]
    ring

end Phi44.Proofs.Ratio
