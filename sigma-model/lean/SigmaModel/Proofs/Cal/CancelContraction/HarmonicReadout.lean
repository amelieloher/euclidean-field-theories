module

public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds
public import SigmaModel.Proofs.Spin.Contraction.TangentAgreement
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# Harmonic readout from a distinguished spin, P2:L4941 and P2:L4956
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Bg Filter
open scoped Topology

private theorem readout_eventually_eq {X : Type} [Fintype X] {n l : ℕ}
    (q : Config X n) (x : X) :
    normalizedExtension (fun v : Config X n => harmonic l (v x : Amb n)) =ᶠ[𝓝 (ambientConfig q)]
      fun v => harmonic l (hat (v x)) := by
  have hnear : ∀ᶠ v : X → Amb n in 𝓝 (ambientConfig q), ∀ z, v z ≠ 0 := by
    rw [eventually_all]
    exact fun z => (continuous_apply z).continuousAt.eventually_ne
      (norm_ne_zero_iff.1 (show ‖(q z : Amb n)‖ ≠ 0 by simp))
  filter_upwards [hnear] with v hv
  unfold normalizedExtension
  rw [dite_eq_left hv]
  rfl

/-- A normalized harmonic readout is continuously differentiable near each spin field. -/
theorem harmonic_readout_contDiffAt {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (q : Config X n) (x : X) :
    ContDiffAt ℝ 1 (normalizedExtension (fun v : Config X n => harmonic l (v x : Amb n)))
      (ambientConfig q) := by
  have hne : (q x : Amb n) ≠ 0 := norm_ne_zero_iff.1 (by simp)
  have hh : ContDiffAt ℝ 1 hat (q x : Amb n) :=
    (CompactMinimumComparison.hat_smooth hne).of_le (by simp)
  have hC := SpinContraction.harmonic_contDiffAt_nonzero (l := l) hn hne
  let p := ambientConfig q
  have hs : ContDiffAt ℝ 1 (hat ∘ fun v : X → Amb n => v x) p :=
    hh.comp p (contDiff_apply ℝ (Amb n) x).contDiffAt
  have hq : hat (p x) = (q x : Amb n) := CompactMinimumComparison.hat_coe (q x)
  have hc := (hq ▸ hC : ContDiffAt ℝ 1 (harmonic l) (hat (p x)))
  exact (hc.comp p hs).congr_of_eventuallyEq (readout_eventually_eq q x)

/-- Along a tangent velocity the derivative only sees the velocity at the readout site. -/
theorem harmonic_readout_deriv {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (q : Config X n) (x : X) (v : X → Amb n)
    (hv : ∀ z, inner ℝ (q z : Amb n) (v z) = 0) :
    fderiv ℝ (normalizedExtension (fun q' : Config X n => harmonic l (q' x : Amb n)))
      (ambientConfig q) v = fderiv ℝ (harmonic l) (q x : Amb n) (v x) := by
  let H := fun w : X → Amb n => harmonic l (w x)
  have hh := (SpinContraction.harmonic_contDiffAt_nonzero (l := l) hn
    (norm_ne_zero_iff.1 (show ‖(q x : Amb n)‖ ≠ 0 by simp))).differentiableAt one_ne_zero
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x
  have hp : HasFDerivAt (fun w : X → Amb n => w x) P (ambientConfig q) := P.hasFDerivAt
  have h' := hh.hasFDerivAt.comp (ambientConfig q) hp
  have hH : HasFDerivAt H ((fderiv ℝ (harmonic l) (q x : Amb n)).comp P) (ambientConfig q) := h'
  rw [SpinContraction.tangent_differential_agreement q v hv _ H
    ((harmonic_readout_contDiffAt hn q x).differentiableAt one_ne_zero) hH.differentiableAt
    (fun q' => CompactMinimumComparison.normalizedExtension_coe _ q'), hH.fderiv]
  rfl

end SigmaModel.CalCancelContraction
