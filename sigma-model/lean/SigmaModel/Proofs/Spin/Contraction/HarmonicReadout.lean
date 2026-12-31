module

public import SigmaModel.Defs.Spin.Harmonic
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Differential
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# The centred harmonic readout

L3389–L3393 and L3422. The selector makes the normalized harmonic smooth
at configurations with zero row mean.
-/

public section

namespace SigmaModel.SpinContraction

open Bg Filter
open scoped Topology

theorem harmonic_pos_smul {n : ℕ} (l : ℕ) {s : ℝ} (hs : 0 < s) (v : Amb n) :
    harmonic l (s • v) = harmonic l v := by
  have hpow : tensorPow l (s • v) = s ^ l • tensorPow l v :=
    Harmonics.spinPower_smul s v
  have hsl : 0 < s ^ l := pow_pos hs _
  unfold harmonic
  rw [hpow, map_smul, norm_smul, Real.norm_of_nonneg hsl.le, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hsl.ne', mul_one]

/-- The normalized projection is continuously differentiable away from the origin. -/
theorem harmonic_contDiffAt_nonzero {n l : ℕ} (hn : 2 ≤ n) {v : Amb n} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (harmonic l) v := by
  obtain ⟨P, c, hP⟩ := Harmonics.proof n l hn
  let ν : Amb n → Amb n := fun w => ‖w‖⁻¹ • w
  have hν : ContDiffAt ℝ 1 ν v :=
    ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
  have h : ContDiffAt ℝ 1 (spinHarmonic P c) (ν v) :=
    (Harmonics.harmonic_smooth P c).contDiffAt.of_le (by simp)
  have he : spinHarmonic P c ∘ ν =ᶠ[𝓝 v] harmonic l := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    have hn' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let q : Sph n := ⟨ν w, by
      rw [Metric.mem_sphere, dist_zero_right]
      change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hn']⟩
    change spinHarmonic P c (q : Amb n) = harmonic l w
    rw [(HarmonicDefs.proof n l P c hP).2 q]
    exact harmonic_pos_smul l (inv_pos.mpr (norm_pos_iff.mpr hw)) w
  exact (h.comp v hν).congr_of_eventuallyEq he.symm

/-- The cutoff harmonic used for the output row is continuously differentiable everywhere. -/
theorem spinLinear_smooth {I : Type} [Fintype I] {n l : ℕ} (hn : 2 ≤ n) (p : I → ℝ) :
    ContDiff ℝ 1 (spinLinear (n := n) l p) := by
  let Φ : Amb n → Tensor n l := fun v => selector ‖v‖ • harmonic l v
  have hΦ : ContDiff ℝ 1 Φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases hv : v = 0
    · subst v
      refine (contDiffAt_const (c := (0 : Tensor n l))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : Amb n)‖ < (1 / 2 : ℝ) by simp)] with w hw
      change selector ‖w‖ • harmonic l w = 0
      rw [SelectorFlatDeriv.proof.2.2.1 _ hw.le, zero_smul]
    · exact ((SelectorFlatDeriv.proof.1.contDiffAt.of_le (by simp)).comp v
        (contDiffAt_norm ℝ hv)).smul (harmonic_contDiffAt_nonzero hn hv)
  have hm : ContDiff ℝ 1 (fun q : I → Amb n => ∑ i, p i • q i) :=
    ContDiff.sum fun i _ => (contDiff_const (c := p i)).smul (contDiff_apply ℝ (Amb n) i)
  exact hΦ.comp hm

end SigmaModel.SpinContraction
