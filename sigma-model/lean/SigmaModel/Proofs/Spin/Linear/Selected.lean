module

public import SigmaModel.Defs.Spin.Harmonic
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Selected harmonic for SpinLinear.Stmt

Uniform derivative bound for the selected harmonic on bounded sets, L3389–L3393.
-/

public section

namespace SigmaModel.SpinLinearBounds

noncomputable section

/-- Harmonic readout with the fixed selector of L3391. -/
@[expose] def selectedHarmonic {n : ℕ} (l : ℕ) (v : Amb n) : Tensor n l :=
  selector ‖v‖ • harmonic l v

private theorem projection_nonzero {n l : ℕ} (hn : 2 ≤ n) {v : Amb n} (hv : v ≠ 0) :
    (symTraceless n l).starProjection (tensorPow l v) ≠ 0 := by
  obtain ⟨P, c, hP⟩ := Bg.Harmonics.proof n l hn
  have hproj := (Bg.HarmonicDefs.proof n l P c hP).1
  let u : Sph n := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hvu : v = ‖v‖ • (u : Amb n) := by
    change v = ‖v‖ • ‖v‖⁻¹ • v
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hs : P (Bg.spinPower l (u : Amb n)) ≠ 0 := by
    intro he
    have hu := hP.2.2 u
    simp [Bg.spinHarmonic, he] at hu
  change (symTraceless n l).starProjection (Bg.spinPower l v) ≠ 0
  conv_lhs => rw [hvu]
  rw [Bg.Harmonics.spinPower_smul, ← hproj, map_smul]
  exact smul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)) hs

end

theorem selected_smooth {n : ℕ} (l : ℕ) (hn : 2 ≤ n) :
    ContDiff ℝ 1 (selectedHarmonic (n := n) l) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    have hzero : selectedHarmonic (n := n) l =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖(0 : Amb n)‖ < (1 / 2 : ℝ) by norm_num)] with z hz
      have hz' : ‖z‖ ≤ (1 / 2 : ℝ) := le_of_lt hz
      simp [selectedHarmonic, Bg.SelectorFlatDeriv.proof.2.2.1 _ hz']
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · have hsel : ContDiffAt ℝ 1 (fun z : Amb n => selector ‖z‖) v :=
      (Bg.SelectorFlatDeriv.proof.1.of_le (by simp)).contDiffAt.comp v
        (contDiffAt_id.norm ℝ hv)
    let f : Amb n → Tensor n l := fun z => (symTraceless n l).starProjection (tensorPow l z)
    have hpow : ContDiff ℝ 1 (tensorPow l : Amb n → Tensor n l) := by
      unfold tensorPow
      refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun I => ?_)
      exact contDiff_prod fun j _ => (EuclideanSpace.proj (𝕜 := ℝ) (I j)).contDiff
    have hf : ContDiffAt ℝ 1 f v :=
      ((symTraceless n l).starProjection.contDiff.comp hpow).contDiffAt
    have hfn := projection_nonzero (l := l) hn hv
    have hinv : ContDiffAt ℝ 1 (fun z => ‖f z‖⁻¹) v :=
      (hf.norm ℝ hfn).inv (norm_ne_zero_iff.mpr hfn)
    exact hsel.smul (hinv.smul hf)

theorem selected_deriv_bound {n : ℕ} (l : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : Amb n, ‖v‖ ≤ R →
      ‖fderiv ℝ (selectedHarmonic l) v‖ ≤ K := by
  have hcont := (selected_smooth l hn).continuous_fderiv one_ne_zero
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Amb n) R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), fun v hv => ?_⟩
  exact (hK v (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)).trans
    (le_max_right _ _)

end SigmaModel.SpinLinearBounds
