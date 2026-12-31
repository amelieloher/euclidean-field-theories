module

public import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composition of reconstructed flows

Apply Tonelli to the periodised composition law of Section 8.2
against the exponential initial height in Section 8.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.Foundations.FlowProof

private theorem lintegral_apply_comp {μ : Measure Plane} [SFinite μ]
    {A : Plane × Plane → ℝ≥0∞} {B H : Plane → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) (hH : Measurable H) :
    (∫⁻ z, B z * (∫⁻ x, A (x, z) * H x ∂μ) ∂μ) =
      ∫⁻ x, (∫⁻ z, A (x, z) * B z ∂μ) * H x ∂μ := by
  calc
    _ = ∫⁻ z, ∫⁻ x, (A (x, z) * B z) * H x ∂μ ∂μ := by
      apply lintegral_congr
      intro z
      have hm : Measurable (fun x => A (x, z) * H x) :=
        (hA.comp (measurable_id.prodMk measurable_const)).mul hH
      rw [← lintegral_const_mul (B z) hm]
      exact lintegral_congr fun x => by rw [← mul_assoc, mul_comm (B z)]
    _ = ∫⁻ x, ∫⁻ z, (A (x, z) * B z) * H x ∂μ ∂μ := by
      have hm : Measurable (fun p : Plane × Plane => (A p * B p.2) * H p.1) :=
        (hA.mul (hB.comp measurable_snd)).mul (hH.comp measurable_fst)
      exact (lintegral_lintegral_swap (μ := μ) (ν := μ)
        (f := fun x z => (A (x, z) * B z) * H x) hm.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      exact lintegral_mul_const (H x)
        ((hA.comp (measurable_const.prodMk measurable_id)).mul hB)

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {s t r : ℝ}

theorem flow_comp_positive (h : KernelBound.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hst : s < t) (htr : t < r) (K : KernelVersion P (torusKernel η d v ξ s t)) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η d v ξ t r (flow η d v ξ s t h ω) ω = flow η d v ξ s r h ω := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  obtain ⟨L⟩ := kernel_version (η := η) h hd hv hdl hlt hξ htr
  obtain ⟨M⟩ := kernel_version (η := η) h hd hv hdl hlt hξ (hst.trans htr)
  let N := composeVersion hd hv hdl hlt hξ hst htr K L
  filter_upwards [K.regular, L.regular, M.regular, ae_same_version M N,
    ae_flow_exp hd hv hl hlt hm hst K, ae_flow_exp hd hv hl hlt hm htr L,
    ae_flow_exp hd hv hl hlt hm (hst.trans htr) M, ae_flow_order hd hv hl hlt hm hst K]
    with ω hK hL hM hMN eK eL eM horder f hf
  let g := flow η d v ξ s t f ω
  have hg : IsPeriodic l g := (horder f hf).1
  apply ContinuousMap.ext
  intro y
  apply Real.exp_injective
  rw [eL g hg y, eM f hf y]
  apply (ENNReal.ofReal_eq_ofReal_iff (mass_positive hl hlt hL.1 hL.2 g y).le
    (mass_positive hl hlt hM.1 hM.2 f y).le).1
  rw [mass_lintegral hl hlt hL.1 hL.2, mass_lintegral hl hlt hM.1 hM.2, hMN]
  let A (p : Plane × Plane) := ENNReal.ofReal (K.kernel ω p)
  let B (z : Plane) := ENNReal.ofReal (L.kernel ω (z, y))
  let H (x : Plane) := ENNReal.ofReal (Real.exp (f x))
  have hA : Measurable A := hK.1.measurable.ennreal_ofReal
  have hB : Measurable B := (hL.1.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
  have hH : Measurable H := f.continuous.measurable.exp.ennreal_ofReal
  have hleft (z : Plane) : ENNReal.ofReal (Real.exp (g z)) =
      ∫⁻ x in cell l, A (x, z) * H x := by
    change ENNReal.ofReal (Real.exp (flow η d v ξ s t f ω z)) = _
    rw [eK f hf z, mass_lintegral hl hlt hK.1 hK.2]
  have hright (x : Plane) : ENNReal.ofReal (N.kernel ω (x, y)) =
      ∫⁻ z in cell l, A (x, z) * B z := by
    change ENNReal.ofReal ((composeVersion hd hv hdl hlt hξ hst htr K L).kernel ω (x, y)) = _
    rw [composeVersion_kernel]
    exact compose_integral hl hlt hK.1 hL.1 hK.2 hL.2 (x, y)
  calc
    _ = ∫⁻ z in cell l, B z * (∫⁻ x in cell l, A (x, z) * H x) :=
      lintegral_congr fun z => congrArg (B z * ·) (hleft z)
    _ = ∫⁻ x in cell l, (∫⁻ z in cell l, A (x, z) * B z) * H x :=
      lintegral_apply_comp hA hB hH
    _ = _ := lintegral_congr fun x => congrArg (· * H x) (hright x).symm

end KPZ.Foundations.FlowProof
