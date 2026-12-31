module

public import KPZ.Statements.SHF.Setting
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.Split.Transform
import KPZ.Proofs.Common.Bridge
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Translations and the reversal of time of the flow, at every sample point

For a noise `ξ` on the plane, at every sample point:

* `kernelFlow_translate`: `translate τ e` of the flow of `ξ` is the flow of the image noise
  `shiftNoise' τ e ξ` under `(r, z) ↦ (r - τ, z - e)` (`KPZ.mapNoise`, `KPZ.spaceTimeShift`);
* `kernelFlow_reverse`: `reverse` of the flow of `ξ` is, at ordered times `s < t`, the flow of
  the image noise `reverseNoise ξ` under `(r, z) ↦ (-r, z)`.

The proofs carry the bridges (`bridge_map_shift`, and `KPZ.bridgeTransform` for the reversal)
and the weights (`KPZ.weightTransform`), as in the change of units of Lemma 2.1
(`KPZ.SHF.Units.kernelFlow_eq_dilate`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.LimitProps

/-- A density moved by a measure-preserving equivalence. -/
public theorem withDensity_map_equiv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : α ≃ᵐ α) (hφ : MeasurePreserving φ μ μ) (g : α → ℝ≥0∞) :
    (μ.withDensity g).map φ = μ.withDensity (g ∘ φ.symm) := by
  ext A hA
  rw [Measure.map_apply φ.measurable hA, withDensity_apply _ (φ.measurable hA),
    withDensity_apply _ hA, ← hφ.setLIntegral_comp_preimage_emb φ.measurableEmbedding _ A]
  simp

/-! ### Translations -/

/-- The noise moved by the translation `(r, z) ↦ (r - τ, z - e)` of the plane. -/
public noncomputable abbrev shiftNoise' {Ω : Type*} (τ : ℝ) (e : Plane)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) : NoiseSpace ⊤ → Ω → ℝ :=
  mapNoise (l' := ⊤) (spaceTimeShift ⊤ (-τ) (fun _ => -e)) 1 ξ

/-- The spatial part of the translation of paths: the constant `-e`. -/
public noncomputable def shiftPath (e : Plane) : C(ℝ, Plane) := ⟨fun _ => -e, by fun_prop⟩

public theorem measurable_shift (s₀ : ℝ) (g : C(ℝ, Plane)) : Measurable (Path.shift s₀ g) :=
  ContinuousMap.measurable_iff_eval.2 fun u => by
    change Measurable fun X : Path => X (u - s₀) + g (u - s₀)
    exact (ContinuousMap.measurable_eval (u - s₀)).add_const _

/-- The translation of paths as a measurable equivalence. -/
public noncomputable def shiftEquiv (τ : ℝ) (e : Plane) : Path ≃ᵐ Path where
  toFun := Path.shift (-τ) (shiftPath e)
  invFun := Path.shift τ ⟨fun _ => e, by fun_prop⟩
  left_inv X := by
    ext ρ
    simp [Path.shift, shiftPath]
  right_inv X := by
    ext ρ
    simp [Path.shift, shiftPath]
  measurable_toFun := measurable_shift _ _
  measurable_invFun := measurable_shift _ _

/-- The bridges, translated. -/
public theorem bridge_map_shift (τ : ℝ) (e : Plane) (S T : ℝ) (x y : Plane) :
    (bridge S T x y).map (Path.shift (-τ) (shiftPath e)) =
      bridge (S - τ) (T - τ) (x - e) (y - e) := by
  rw [bridge, bridge, Measure.map_map (measurable_shift _ _)
    (measurable_bridgePath_fixed S T x y)]
  congr 1
  funext b
  ext ρ
  simp only [Function.comp_apply, Path.shift, bridgePath, shiftPath, ContinuousMap.coe_mk,
    sub_neg_eq_add]
  have h1 : (ρ + τ - S) / (T - S) = (ρ - (S - τ)) / (T - τ - (S - τ)) := by
    congr 1 <;> ring
  have h2 : T - τ - (S - τ) = T - S := by ring
  rw [h1, h2]
  simp only [sub_sub_sub_cancel_right]
  abel_nf

/-- The translated weights. -/
theorem weight_shift (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {Ω : Type}
    [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ) (τ : ℝ) (e : Plane) (S T : ℝ) (X : Path)
    (ω : Ω) :
    weight η d v (shiftNoise' τ e ξ) (Icc (S - τ) (T - τ)) (shiftEquiv τ e X) ω =
      weight η d v ξ (Icc S T) X ω := by
  have h := ((weightTransform η d v ⊤ hd hv (by simp) Ω ξ (Icc S T) measurableSet_Icc
    (Metric.isBounded_Icc _ _) X ω).1 (-τ) (shiftPath e))
  have hI : (fun ρ => ρ - -τ) ⁻¹' Icc S T = Icc (S - τ) (T - τ) := by
    ext ρ
    simp only [mem_preimage, mem_Icc, sub_neg_eq_add]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hI] at h
  exact h

/-- The translated kernels. -/
theorem transitionKernel_shift (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {Ω : Type}
    [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ) (τ : ℝ) (e : Plane) (s t : ℝ) (x y : Plane)
    (ω : Ω) :
    transitionKernel η d v (shiftNoise' τ e ξ) (Icc s t) s t x y ω =
      transitionKernel η d v ξ (Icc (s + τ) (t + τ)) (s + τ) (t + τ) (x + e) (y + e) ω := by
  have hb := bridge_map_shift τ e (s + τ) (t + τ) (x + e) (y + e)
  simp only [add_sub_cancel_right] at hb
  simp only [transitionKernel, inter_self]
  rw [show t + τ - (s + τ) = t - s by ring, show y + e - (x + e) = y - x by abel, ← hb]
  congr 1
  change ∫⁻ X, _ ∂(bridge (s + τ) (t + τ) (x + e) (y + e)).map (shiftEquiv τ e) = _
  rw [lintegral_map_equiv]
  refine lintegral_congr fun X => ?_
  have h := weight_shift η hd hv ξ τ e (s + τ) (t + τ) X ω
  simp only [add_sub_cancel_right] at h
  rw [h]

/-- The translation `z ↦ z - (e, e)` of pairs of points, as a measurable equivalence. -/
noncomputable def pairShift (e : Plane) : (Plane × Plane) ≃ᵐ (Plane × Plane) :=
  MeasurableEquiv.subRight (e, e)

theorem measurePreserving_pairShift (e : Plane) :
    MeasurePreserving (pairShift e) (volume : Measure (Plane × Plane)) volume := by
  have : (volume : Measure (Plane × Plane)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact measurePreserving_sub_right volume (e, e)

/-- **Translations of the flow**, at every sample point. -/
public theorem kernelFlow_translate (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ) (τ : ℝ) (e : Plane) (s t : ℝ)
    (ω : Ω) :
    translate τ e (kernelFlow η d v ξ) s t ω = kernelFlow η d v (shiftNoise' τ e ξ) s t ω := by
  simp only [translate, kernelFlow]
  change (volume.withDensity _).map (pairShift e) = _
  rw [withDensity_map_equiv _ (measurePreserving_pairShift e)]
  congr 1
  funext z
  rw [Function.comp_apply, transitionKernel_shift η hd hv ξ τ e s t]
  rfl

/-! ### The reversal of time -/

/-- The noise moved by the reversal of time `(r, z) ↦ (-r, z)`. -/
public noncomputable abbrev reverseNoise {Ω : Type*} (ξ : NoiseSpace ⊤ → Ω → ℝ) :
    NoiseSpace ⊤ → Ω → ℝ :=
  mapNoise (l' := ⊤) spaceTimeReversal 1 ξ

theorem measurable_reverse : Measurable Path.reverse :=
  ContinuousMap.measurable_iff_eval.2 fun u => by
    change Measurable fun X : Path => X (-u)
    exact ContinuousMap.measurable_eval (-u)

/-- The reversal of paths as a measurable equivalence. -/
public noncomputable def reverseEquiv : Path ≃ᵐ Path where
  toFun := Path.reverse
  invFun := Path.reverse
  left_inv X := by
    ext ρ
    simp [Path.reverse]
  right_inv X := by
    ext ρ
    simp [Path.reverse]
  measurable_toFun := measurable_reverse
  measurable_invFun := measurable_reverse

/-- The reversed kernels, at ordered times. -/
theorem transitionKernel_reverse (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ) {s t : ℝ} (hst : s < t)
    (x y : Plane) (ω : Ω) :
    transitionKernel η d v (reverseNoise ξ) (Icc s t) s t x y ω =
      transitionKernel η d v ξ (Icc (-t) (-s)) (-t) (-s) y x ω := by
  have hb := (bridgeTransform (-t) (-s) (neg_lt_neg hst) y x).2.1
  simp only [neg_neg] at hb
  simp only [transitionKernel, inter_self]
  rw [show -s - -t = t - s by ring, ← norm_sub_rev_heat, ← hb]
  congr 1
  change ∫⁻ X, _ ∂(bridge (-t) (-s) y x).map reverseEquiv = _
  rw [lintegral_map_equiv]
  refine lintegral_congr fun X => ?_
  have h := (weightTransform η d v ⊤ hd hv (by simp) Ω ξ (Icc (-t) (-s)) measurableSet_Icc
    (Metric.isBounded_Icc _ _) X ω).2.1
  have hI : (Neg.neg ⁻¹' Icc (-t) (-s) : Set ℝ) = Icc s t := by
    ext ρ
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hI] at h
  exact congrArg ENNReal.ofReal h
where
  norm_sub_rev_heat : heatKernel (t - s) (x - y) = heatKernel (t - s) (y - x) := by
    simp only [heatKernel, norm_sub_rev]

/-- **The reversal of time of the flow**, at every sample point and ordered times. -/
public theorem kernelFlow_reverse (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ) {s t : ℝ} (hst : s < t)
    (ω : Ω) :
    reverse (kernelFlow η d v ξ) s t ω = kernelFlow η d v (reverseNoise ξ) s t ω := by
  simp only [reverse, kernelFlow]
  have hφ : MeasurePreserving (MeasurableEquiv.prodComm : (Plane × Plane) ≃ᵐ (Plane × Plane))
      volume volume := Measure.measurePreserving_swap
  change (volume.withDensity _).map MeasurableEquiv.prodComm = _
  rw [withDensity_map_equiv _ hφ]
  congr 1
  funext z
  rw [Function.comp_apply, transitionKernel_reverse η hd hv ξ hst]
  rfl

end KPZ.SHF.LimitProps
