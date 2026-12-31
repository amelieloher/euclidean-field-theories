module

public import KPZ.Proofs.Sec08.RemovalRatio.MidpointLaw
import KPZ.Proofs.Sec08.RemovalRatio.Trim
public import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Split.Gluing
public import Mathlib.Probability.Kernel.WithDensity
import KPZ.Proofs.Common.Bridge
import KPZ.Proofs.Sec08.SampledPath.Increments

/-!
# Mixing the tilted interior bridge laws

The law in Step 1 of the proof of Lemma 8.5 is a mixture whose mixing law is
the marginal of the two interior endpoints.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- The probability kernel of bridges tilted by the optional midpoint factor. -/
@[expose] public noncomputable def tiltedBridgeKernel (s h : ℝ) (q : Option Plane) :
    Kernel (Plane × Plane) Path :=
  (bridgeKernel s (s + 2 * h)).withDensity fun z X =>
    (midpointNormalizer h q z.1 z.2)⁻¹ * midpointInsertion q (s + h) X

private theorem measurable_midpointNormalizer (h : ℝ) (q : Option Plane) :
    Measurable (fun z : Plane × Plane => midpointNormalizer h q z.1 z.2) := by
  cases q with
  | none => exact measurable_const
  | some q =>
    change Measurable (fun z : Plane × Plane => ENNReal.ofReal
      (2 * Real.pi * heatKernel (1 + h / 2) (q - (1 / 2 : ℝ) • (z.1 + z.2))))
    unfold heatKernel
    fun_prop

public theorem tiltedBridgeKernel_apply (s h : ℝ) (q : Option Plane) (x y : Plane) :
    tiltedBridgeKernel s h q (x, y) =
      (midpointNormalizer h q x y)⁻¹ • (bridge s (s + 2 * h) x y).withDensity
        (midpointInsertion q (s + h)) := by
  have hm : Measurable (fun p : (Plane × Plane) × Path =>
      (midpointNormalizer h q p.1.1 p.1.2)⁻¹ * midpointInsertion q (s + h) p.2) :=
    ((measurable_midpointNormalizer h q).comp measurable_fst).inv.mul
      ((measurable_midpointInsertion q (s + h)).comp measurable_snd)
  rw [tiltedBridgeKernel, Kernel.withDensity_apply _ hm,
    Foundations.Measurability.bridgeKernel_apply]
  exact withDensity_smul _ (measurable_midpointInsertion q _)

private theorem lintegral_midpointInsertion {s h : ℝ} (hh : 0 < h) (q : Option Plane) (x y : Plane) :
    (∫⁻ X, midpointInsertion q (s + h) X ∂bridge s (s + 2 * h) x y) =
      midpointNormalizer h q x y := by
  have h := ratio_midpoint_halves (s := s) hh q x y (F := 1) measurable_const
  let _ := midpointMeasure_probability hh q x y
  simpa only [Pi.one_apply, mul_one, lintegral_one, measure_univ] using h

/-- Every tilted bridge is a probability law. -/
public theorem tiltedBridgeKernel_markov {s h : ℝ} (hh : 0 < h) (q : Option Plane) :
    IsMarkovKernel (tiltedBridgeKernel s h q) := by
  constructor
  rintro ⟨x, y⟩
  constructor
  rw [tiltedBridgeKernel_apply, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_midpointInsertion hh,
    ENNReal.inv_mul_cancel (midpointNormalizer_pos hh q x y).ne' (midpointNormalizer_ne_top h q x y)]

private theorem tiltedBridgeKernel_apply_integral (s : ℝ) {h : ℝ} (hh : 0 < h)
    (q : Option Plane) (x y : Plane) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    midpointNormalizer h q x y * (∫⁻ X, F X ∂tiltedBridgeKernel s h q (x, y)) =
      ∫⁻ X, midpointInsertion q (s + h) X * F X ∂bridge s (s + 2 * h) x y := by
  rw [tiltedBridgeKernel_apply, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (midpointNormalizer_pos hh q x y).ne'
      (midpointNormalizer_ne_top h q x y), one_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_midpointInsertion q _) hF]
  rfl

/-- Trim two exterior pieces after reweighting by functions of those pieces.
The law of the trimmed segment is the mixture of tilted bridges over its
actual endpoint marginal. -/
public theorem ratio_trim_tilted {s a h t : ℝ} (hsa : s < a) (hh : 0 < h) (hbt : a + 2 * h < t)
    (q : Option Plane) (ν : Measure (Plane × Plane))
    {L R : Path → ℝ≥0∞} (hL : Measurable L) (hR : Measurable R) :
    let b := a + 2 * h
    let W (X : Path) := L (Path.clamp s a X) * R (Path.clamp b t X) * midpointInsertion q (a + h) X
    let ρ := (bridgeKernel s t ∘ₘ ν).withDensity W
    ρ.map (Path.clamp a b) = tiltedBridgeKernel a h q ∘ₘ ρ.map (fun X => (X a, X b)) := by
  intro b W ρ
  have hab : a < b := by dsimp [b]; linarith
  have hb : b = a + 2 * h := rfl
  let M := midpointInsertion q (a + h)
  let e (X : Path) := (X a, X b)
  have he : Measurable e := (ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)
  have hM : Measurable M := measurable_midpointInsertion q _
  have hW : Measurable W :=
    ((hL.comp (KPZ.measurable_clamp _ _)).mul (hR.comp (KPZ.measurable_clamp _ _))).mul hM
  have hcl (X : Path) : M (Path.clamp a b X) = M X := by
    have hc := Foundations.FeynmanKac.clamp_apply_of_mem X
      (by linarith : a ≤ a + h) (by linarith : a + h ≤ b)
    cases q <;> simp [M, midpointInsertion, hc]
  have hcle (X : Path) : e (Path.clamp a b X) = e X := by
    change (Path.clamp a b X a, Path.clamp a b X b) = (X a, X b)
    rw [Foundations.FeynmanKac.clamp_apply_of_mem X le_rfl hab.le,
      Foundations.FeynmanKac.clamp_apply_of_mem X hab.le le_rfl]
  ext A hA
  let F : Path → ℝ≥0∞ := A.indicator 1
  let f (z : Plane × Plane) := ∫⁻ X, F X ∂tiltedBridgeKernel a h q z
  have hF : Measurable F := measurable_one.indicator hA
  have hf : Measurable f := hF.lintegral_kernel
  have hmap := KPZ.measurable_clamp a b
  rw [Measure.map_apply hmap hA, Measure.bind_apply hA (tiltedBridgeKernel a h q).aemeasurable,
    ← lintegral_indicator_one (hmap hA)]
  have heq (z : Plane × Plane) : tiltedBridgeKernel a h q z A = f z :=
    (lintegral_indicator_one hA).symm
  simp_rw [heq]
  rw [lintegral_map hf he]
  have hfE : Measurable (fun X => f (e X)) := hf.comp he
  change _ = ∫⁻ X, f (e X) ∂(bridgeKernel s t ∘ₘ ν).withDensity W
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hfE]
  have hFm : Measurable (fun X => F (Path.clamp a b X)) := hF.comp hmap
  have hpre (X : Path) : (Path.clamp a b ⁻¹' A).indicator (1 : Path → ℝ≥0∞) X =
      F (Path.clamp a b X) := by
    by_cases h : Path.clamp a b X ∈ A <;> simp [F, Set.indicator, h]
  simp_rw [hpre]
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hFm]
  have hleft : Measurable (fun X => W X * F (Path.clamp a b X)) := hW.mul hFm
  have hright : Measurable (fun X => W X * f (e X)) := hW.mul (hf.comp he)
  change (∫⁻ X, W X * F (Path.clamp a b X) ∂(bridgeKernel s t ∘ₘ ν)) =
    ∫⁻ X, W X * f (e X) ∂(bridgeKernel s t ∘ₘ ν)
  rw [Measure.lintegral_bind (bridgeKernel s t).aemeasurable hleft.aemeasurable,
    Measure.lintegral_bind (bridgeKernel s t).aemeasurable hright.aemeasurable]
  simp only [Foundations.Measurability.bridgeKernel_apply]
  apply lintegral_congr
  intro z
  let P (X : Path) := M X * F X
  let Q (X : Path) := M X * f (e X)
  have hp : Measurable P := hM.mul hF
  have hq : Measurable Q := hM.mul (hf.comp he)
  have hw (X : Path) : W X = L (Path.clamp s a X) * R (Path.clamp b t X) * M X := rfl
  have h₁ (X : Path) : W X * F (Path.clamp a b X) =
      L (Path.clamp s a X) * (P (Path.clamp a b X) * R (Path.clamp b t X)) := by
    rw [hw]
    change _ = _ * ((M (Path.clamp a b X) * F (Path.clamp a b X)) * _)
    rw [hcl]
    ac_rfl
  have h₂ (X : Path) : W X * f (e X) =
      L (Path.clamp s a X) * (Q (Path.clamp a b X) * R (Path.clamp b t X)) := by
    rw [hw]
    change _ = _ * ((M (Path.clamp a b X) * f (e (Path.clamp a b X))) * _)
    rw [hcl, hcle]
    ac_rfl
  simp_rw [h₁, h₂]
  rw [ratio_trim_bridge hsa hab hbt _ _ hL hp hR,
    ratio_trim_bridge hsa hab hbt _ _ hL hq hR]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro v
  congr 1
  have hqf : (∫⁻ X, Q X ∂bridge a b u v) =
      ∫⁻ X, M X * f (u, v) ∂bridge a b u v := by
    apply lintegral_congr_ae
    filter_upwards [KPZ.SampledPath.bridge_ae_ends hab u v] with X hX
    simp only [Q, e, hX.1, hX.2]
  rw [hqf, lintegral_mul_const _ hM, hb, lintegral_midpointInsertion hh]
  exact (tiltedBridgeKernel_apply_integral a hh q u v hF).symm

end KPZ.Removal
