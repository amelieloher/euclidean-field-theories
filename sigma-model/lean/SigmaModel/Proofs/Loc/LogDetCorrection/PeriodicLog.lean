module

public import SigmaModel.Proofs.Loc.LogDetCorrection.LogSymbol
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Periodicity and regularity off the reciprocal lattice for `LocLogDetCorrection.Stmt` (L3136). -/

public section

namespace SigmaModel.LocLogDetCorrectionAnalysis

open Filter Function Metric Set FreeStep
open scoped Topology

private noncomputable def realPeriod (n : Lattice) : Fin 2 → ℝ :=
  fun i => 2 * Real.pi * n i

private theorem formSymbol_shift {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) (n : Lattice) :
    formSymbol κ (p + realPeriod n) = formSymbol κ p := by
  have he : realEmbedding (p + realPeriod n) = realEmbedding p + periodShift n := by
    ext i
    simp [realEmbedding_apply, realMomentum, realPeriod, periodShift]
  apply Complex.ofReal_injective
  rw [← waveSymbol_realEmbedding hκ, ← waveSymbol_realEmbedding hκ, he, waveSymbol_shift]

private theorem logCorrection_shift {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) (n : Lattice) :
    logCorrection κ (p + realPeriod n) = logCorrection κ p := by
  obtain ⟨G, hG⟩ := LaplaceForm.proof.1
  rw [logCorrection, logCorrection, formSymbol_shift hκ, formSymbol_shift hG]

theorem logCorrection_periodic {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (i : Fin 2) (p : Fin 2 → ℝ) :
    logCorrection κ (Function.update p i (p i + 2 * Real.pi)) = logCorrection κ p := by
  classical
  rw [show Function.update p i (p i + 2 * Real.pi) = p + realPeriod (Pi.single i 1) by
    ext j
    by_cases h : j = i
    · subst j
      simp [realPeriod]
    · simp [realPeriod, h, Pi.single_eq_of_ne]]
  exact logCorrection_shift hκ p _

private theorem real_shift_to_cube (p : Fin 2 → ℝ) :
    ∃ (q : Fin 2 → ℝ) (n : Lattice), (∀ i, |q i| ≤ Real.pi) ∧ p = q + realPeriod n := by
  obtain ⟨z, n, hz, he⟩ := shift_to_cube (realEmbedding p)
  refine ⟨fun i => (z i).re, n, hz, ?_⟩
  funext i
  have h := congrArg Complex.re (congrFun he i)
  simpa [realMomentum, realPeriod, periodShift, Complex.mul_re] using h

private theorem formSymbol_smooth {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (formSymbol κ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hs : realEmbedding p ∈ Bg.momentumStrip (F.rate / 8) := fun i => by
    simpa [realMomentum] using (show 0 < F.rate / 8 by have := F.rate_pos; positivity)
  have hw := (waveSymbol_contDiffOn hκ).contDiffAt ((isOpen_strip _).mem_nhds hs)
  have h := Complex.reCLM.contDiff.contDiffAt.comp p
    ((hw.restrict_scalars ℝ).comp p realEmbedding.contDiff.contDiffAt)
  convert h using 1
  funext q
  simp only [Function.comp_apply, waveSymbol_realEmbedding hκ, Complex.reCLM_apply,
    Complex.ofReal_re]

private theorem logCorrection_contDiffAt {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (p : Fin 2 → ℝ) (hκp : 0 < formSymbol κ p) (hlp : 0 < formSymbol laplaceForm p) :
    ContDiffAt ℝ 6 (logCorrection κ) p := by
  obtain ⟨G, hG⟩ := LaplaceForm.proof.1
  have h1 : ContDiffAt ℝ 6 (formSymbol κ) p := (formSymbol_smooth hκ).contDiffAt.of_le (by simp)
  have h2 : ContDiffAt ℝ 6 (formSymbol laplaceForm) p :=
    (formSymbol_smooth hG).contDiffAt.of_le (by simp)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p ((h1.log hκp.ne').sub (h2.log hlp.ne'))

theorem logCorrection_smooth_off_lattice {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    ContDiffOn ℝ 6 (logCorrection κ) {p | ∃ i, ∀ k : ℤ, p i ≠ 2 * Real.pi * (k : ℝ)} := by
  rintro p ⟨i, hi⟩
  obtain ⟨q, n, hq, rfl⟩ := real_shift_to_cube p
  have hq₀ : q ≠ 0 := by
    rintro rfl
    apply hi (n i)
    simp [realPeriod]
  obtain ⟨G, hG⟩ := LaplaceForm.proof.1
  apply (logCorrection_contDiffAt hκ _ ?_ ?_).contDiffWithinAt
  · rw [formSymbol_shift hκ]
    exact formSymbol_cube_pos hκ hq hq₀
  · rw [formSymbol_shift hG]
    exact formSymbol_cube_pos hG hq hq₀

private theorem logCorrection_continuousAt_zero {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) : ContinuousAt (logCorrection κ) 0 := by
  obtain ⟨B, hB, hb⟩ := logCorrection_orderTwo F
  rw [ContinuousAt, logCorrection_zero hκ]
  apply squeeze_zero_norm' (a := fun p : Fin 2 → ℝ => B * ‖p‖ ^ 2)
  · filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) Real.pi_pos] with p hp
    by_cases h : p = 0
    · subst p
      simp [logCorrection_zero hκ]
    · have hp' : ‖p‖ < Real.pi := mem_ball_zero_iff.mp hp
      have hbound := hb κ hκ 0 (by omega) p h fun i =>
        (show |p i| ≤ ‖p‖ from norm_le_pi_norm p i).trans hp'.le
      simpa [norm_iteratedFDeriv_zero] using hbound
  · have ht : ContinuousAt (fun p : Fin 2 → ℝ => B * ‖p‖ ^ 2) 0 := by fun_prop
    simpa using ht.tendsto

theorem logCorrection_continuous {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Continuous (logCorrection κ) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨q, n, hq, rfl⟩ := real_shift_to_cube p
  obtain ⟨G, hG⟩ := LaplaceForm.proof.1
  by_cases h : q = 0
  · subst q
    have ht : ContinuousAt (fun x : Fin 2 → ℝ => x - realPeriod n) (0 + realPeriod n) :=
      continuousAt_id.sub continuousAt_const
    have hc := (logCorrection_continuousAt_zero hκ).comp_of_eq ht (by simp)
    have he : logCorrection κ ∘ (fun x : Fin 2 → ℝ => x - realPeriod n) = logCorrection κ := by
      funext x
      have hshift := logCorrection_shift hκ (x - realPeriod n) n
      rw [sub_add_cancel] at hshift
      exact hshift.symm
    rwa [he] at hc
  · apply (logCorrection_contDiffAt hκ _ ?_ ?_).continuousAt
    · rw [formSymbol_shift hκ]
      exact formSymbol_cube_pos hκ hq h
    · rw [formSymbol_shift hG]
      exact formSymbol_cube_pos hG hq h

end SigmaModel.LocLogDetCorrectionAnalysis
