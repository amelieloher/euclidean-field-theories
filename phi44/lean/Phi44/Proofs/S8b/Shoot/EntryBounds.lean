module

public import Phi44.Proofs.S8b.Shoot.EntryEnergy
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Proofs.S8b.Shoot.EntryMoments
import Phi44.Proofs.S8b.Shoot.SiteAsymptotic
import Phi44.Proofs.S8b.Shoot.SiteMass
import Phi44.Proofs.S8b.Shoot.SiteJets
import Mathlib.Tactic.Linarith

/-! Uniform Gaussian averages of the one-site expansions in the initial
shooting coordinates (paper lines 2291–2295). -/

namespace Phi44.Proofs

open MeasureTheory
open scoped Matrix ContDiff

/-- Integrating a pointwise error against the first reference preserves
its size, with a factor given by the reference moment. -/
public theorem shooting_entry_average_error {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f W : Ω → ℝ} {a D B : ℝ}
    (hD : 0 ≤ D) (hf : Measurable f) (hW : Integrable W μ)
    (hB : (∫ x, W x ∂μ) ≤ B) (h : ∀ x, |f x - a| ≤ D * W x) :
    Integrable f μ ∧ |(∫ x, f x ∂μ) - a| ≤ D * B := by
  have hd : Integrable (fun x => f x - a) μ :=
    (hW.const_mul D).mono' (hf.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  have hi : Integrable f μ := by
    have hh := hd.add (integrable_const a)
    simpa only [Pi.add_def, sub_add_cancel] using hh
  refine ⟨hi, ?_⟩
  have h₁ := integral_mono hd.abs (hW.const_mul D) h
  rw [integral_const_mul] at h₁
  have h₂ := abs_integral_le_integral_abs (μ := μ) (f := fun x => f x - a)
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at h₂
  exact h₂.trans (h₁.trans (mul_le_mul_of_nonneg_left hB hD))

private theorem shooting_square_le_eighth (u : ℝ) : u ^ 2 ≤ 1 + u ^ 8 := by
  rw [← sq_abs, ← show |u| ^ 8 = u ^ 8 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
  by_cases hu : |u| ≤ 1
  · have hh := pow_le_one₀ (abs_nonneg u) hu (n := 2)
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ (le_of_not_ge hu) (by decide : 2 ≤ 8)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The reference-averaged coefficients of (e.site) and the higher
derivatives have the uniform errors asserted in line 2293. -/
public theorem shooting_entry_averaged_expansions (hs : FirstObservationPosterior.site.Stmt)
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt) :
    ∃ C ≥ 0, ∀ (b N : ℕ) [NeZero b] [NeZero N] (mass g t : ℝ),
      mass ∈ Set.Ioo (-1 : ℝ) 1 → 0 < g → g ≤ 1 → t ∈ Set.Ioc 0 1 →
      1 ≤ t * (N : ℝ) ^ 2 → (refCov b 0 N 1 t).PosDef →
      let θ := (1 + mass / 64)⁻¹
      let μ := refLaw b 0 N 1 t
      let q (k : ℕ) := ∫ φ, iteratedDeriv k (singleSitePotential mass g) (φ 0) ∂μ
      let f (u : ℝ) := deriv (fun l => singleSitePotential l g u) mass
      let qdot := ∫ φ, iteratedDeriv 2 f (φ 0) ∂μ
      |q 2 - θ * mass| ≤ C * g ∧
        |q 4 - 6 * g * θ ^ 4| ≤ C * g ^ 2 ∧ |q 6| ≤ C * g ^ 2 ∧
        |qdot - θ ^ 2| ≤ C * g := by
  obtain ⟨D, hD, hpoint⟩ := shooting_site_field_expansions hs hc
  obtain ⟨E, hE, hdot⟩ := shooting_site_mass_expansions hs hc
  obtain ⟨B, hB, hmoment⟩ := shooting_entry_ref_eighth
  let C := (D + E + 51) * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro b N _ _ mass g t hm hg hg₁ ht hsize hpos θ μ q f qdot
  have : IsProbabilityMeasure μ := by
    unfold μ refLaw
    exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance
  have hv := (shooting_site_jets hm.1.le hg.le).1
  have hf := shooting_entry_site_bare_smooth hc hm hg.le
  let W (φ : TorusField N) := 1 + φ 0 ^ 8
  obtain ⟨hI, hM⟩ := hmoment b N 1 t (by constructor <;> norm_num) ht hsize hpos 0
  have hθ : 0 < θ := inv_pos.mpr (by linarith only [hm.1])
  have hθ₂ : θ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith only [hm.1] : 0 < 1 + mass / 64)).2
    (by linarith only [hm.1])
  have hf₂ (u : ℝ) :
      |iteratedDeriv 2 (singleSitePotential mass g) u - θ * mass| ≤
        (D + E + 51) * g * (1 + u ^ 8) := by
    let T := 3 * g * (θ ^ 4 * u ^ 2 + θ ^ 3 / 64)
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hh₄ : θ ^ 4 ≤ 16 := (pow_le_pow_left₀ hθ.le hθ₂ 4).trans_eq (by norm_num)
    have hh₃ : θ ^ 3 / 64 ≤ 1 := by
      have hh := pow_le_pow_left₀ hθ.le hθ₂ 3
      norm_num at hh
      linarith only [hh]
    have hTu : T ≤ 51 * g * (1 + u ^ 8) := by
      calc
        T ≤ 3 * g * (16 * (1 + u ^ 8) + 1) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hh₄ (shooting_square_le_eighth u) (sq_nonneg _) (by norm_num)) hh₃)
            (by positivity)
        _ ≤ _ := by nlinarith only [mul_nonneg hg.le (show 0 ≤ u ^ 8 by positivity)]
    calc
      _ = |(iteratedDeriv 2 (singleSitePotential mass g) u - θ * mass - T) + T| := by
        congr 1; ring
      _ ≤ _ := abs_add_le ..
      _ ≤ D * g ^ 2 * (1 + u ^ 8) + 51 * g * (1 + u ^ 8) := by
        rw [abs_of_nonneg hT]
        exact add_le_add (hpoint hm.1.le hg hg₁ (u := u)).1 hTu
      _ ≤ _ := by
        have hsq : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg.le (sub_nonneg.mpr hg₁)]
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD)
          (show 0 ≤ 1 + u ^ 8 by positivity)
        have he := mul_nonneg (mul_nonneg hE hg.le) (show 0 ≤ 1 + u ^ 8 by positivity)
        nlinarith only [hh, he]
  have hcont (k : ℕ) : Measurable (fun φ : TorusField N => iteratedDeriv k (singleSitePotential mass g) (φ 0)) :=
    ((hv.continuous_iteratedDeriv k (by simp)).comp (continuous_apply 0)).measurable
  have hcont' : Measurable (fun φ : TorusField N => iteratedDeriv 2 f (φ 0)) :=
    ((hf.continuous_iteratedDeriv 2 (by simp)).comp (continuous_apply 0)).measurable
  have hC₀ : 0 ≤ D + E + 51 := by positivity
  have hh2 := (shooting_entry_average_error (D := (D + E + 51) * g) (a := θ * mass)
    (mul_nonneg hC₀ hg.le) (hcont 2) hI hM fun φ => hf₂ (φ 0)).2
  have hh4 := (shooting_entry_average_error (D := D * g ^ 2) (a := 6 * g * θ ^ 4)
    (by positivity) (hcont 4) hI hM fun φ => (hpoint hm.1.le hg hg₁ (u := φ 0)).2.1).2
  have hh6 := (shooting_entry_average_error (D := D * g ^ 2) (a := 0)
    (by positivity) (hcont 6) hI hM fun φ => by
      simpa only [sub_zero] using (hpoint hm.1.le hg hg₁ (u := φ 0)).2.2.1).2
  have hhDot := (shooting_entry_average_error (D := E * g) (a := θ ^ 2)
    (by positivity) hcont' hI hM fun φ => (hdot hm hg hg₁ (u := φ 0)).1).2
  refine ⟨hh2.trans_eq (by dsimp [C]; ring), hh4.trans ?_, ?_, hhDot.trans ?_⟩
  · dsimp [C]
    have hh := mul_nonneg (mul_nonneg (add_nonneg hE (by norm_num : (0 : ℝ) ≤ 51)) hB) (sq_nonneg g)
    nlinarith only [hh]
  · rw [sub_zero] at hh6
    refine hh6.trans ?_
    dsimp [C]
    have hh := mul_nonneg (mul_nonneg (add_nonneg hE (by norm_num : (0 : ℝ) ≤ 51)) hB) (sq_nonneg g)
    nlinarith only [hh]
  · dsimp [C]
    have hh := mul_nonneg (mul_nonneg (add_nonneg hD (by norm_num : (0 : ℝ) ≤ 51)) hB) hg.le
    nlinarith only [hh]

end Phi44.Proofs
