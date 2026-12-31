module

public import KPZ.Proofs.Sec11.Kernels.LocalCompare
import Mathlib.Analysis.Convex.Continuous

/-! Continuity and measurable testing of the attained max-plus value. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

private theorem cut_slice_convex (W : KernelScale Cw) {s u t : ℝ} (hT : 0 < W.T)
    (hs : W.T * s + 2 ≤ W.T * u) (ht : W.T * u + 2 ≤ W.T * t) (ω : W.Ω) (z : Plane) :
    ConvexOn ℝ univ fun xy : Plane × Plane =>
      (W.landscape η s u xy.1 z ω + W.landscape η u t z xy.2 ω) +
        W.T * (‖xy.1‖ ^ 2 + ‖xy.2‖ ^ 2) := by
  let L : (Plane × Plane) →ᵃ[ℝ] (Plane × Plane) :=
    (AffineMap.fst : (Plane × Plane) →ᵃ[ℝ] Plane).prod (AffineMap.const ℝ (Plane × Plane) z)
  let R : (Plane × Plane) →ᵃ[ℝ] (Plane × Plane) :=
    (AffineMap.const ℝ (Plane × Plane) z).prod (AffineMap.snd : (Plane × Plane) →ᵃ[ℝ] Plane)
  have hl := (endpoint_semiconvex (η := η) W hT hs ω).comp_affineMap L
  have hr := (endpoint_semiconvex (η := η) W hT ht ω).comp_affineMap R
  rw [preimage_univ] at hl hr
  have h := (hl.add hr).add_const (-2 * W.T * ‖z‖ ^ 2)
  convert h using 1
  funext xy
  change _ = (W.landscape η s u xy.1 z ω + W.T * (‖xy.1‖ ^ 2 + ‖z‖ ^ 2)) +
    (W.landscape η u t z xy.2 ω + W.T * (‖z‖ ^ 2 + ‖xy.2‖ ^ 2)) + (-2 * W.T * ‖z‖ ^ 2)
  ring

private theorem cut_continuous (W : KernelScale Cw) {s u t : ℝ} (hT : 0 < W.T)
    (hs : W.T * s + 2 ≤ W.T * u) (ht : W.T * u + 2 ≤ W.T * t) (ω : W.Ω)
    (hmax : ∀ x y, IsAttainedMax (fun z => W.landscape η s u x z ω + W.landscape η u t z y ω)
      (cutMaximum W η s u t x y ω)) :
    Continuous (fun xy : Plane × Plane => cutMaximum W η s u t xy.1 xy.2 ω) := by
  let f := fun xy : Plane × Plane => cutMaximum W η s u t xy.1 xy.2 ω
  let q := fun xy : Plane × Plane => W.T * (‖xy.1‖ ^ 2 + ‖xy.2‖ ^ 2)
  have hf : ConvexOn ℝ univ (fun xy => f xy + q xy) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    let xy := a • x + b • y
    obtain ⟨z, hz⟩ := (hmax xy.1 xy.2).2
    have H := (cut_slice_convex (η := η) W hT hs ht ω z).2 (mem_univ x) (mem_univ y) ha hb hab
    change W.landscape η s u xy.1 z ω + W.landscape η u t z xy.2 ω + q xy ≤
      a * (W.landscape η s u x.1 z ω + W.landscape η u t z x.2 ω + q x) +
        b * (W.landscape η s u y.1 z ω + W.landscape η u t z y.2 ω + q y) at H
    dsimp only at hz
    rw [hz] at H
    exact H.trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add ((hmax x.1 x.2).1 z) le_rfl) ha)
      (mul_le_mul_of_nonneg_left (add_le_add ((hmax y.1 y.2).1 z) le_rfl) hb))
  have hc : Continuous (fun xy => f xy + q xy) := by
    rw [← continuousOn_univ]
    simpa only [interior_univ] using hf.continuousOn_interior
  have hq : Continuous q := continuous_const.mul (continuous_fst.norm.pow 2 |>.add (continuous_snd.norm.pow 2))
  have h : Continuous (fun xy => f xy + q xy - q xy) := hc.sub hq
  simpa only [add_sub_cancel_right] using h

private noncomputable def cutMeasurableVersion (W : KernelScale Cw) (η : Mollifier)
    (s u t : ℝ) (x y : Plane) (ω : W.Ω) : ℝ :=
  let f := fun z : Plane => W.landscape η s u x z ω + W.landscape η u t z y ω
  f 0 + (⨆ k : ℕ, ENNReal.ofReal (f (denseSeq Plane k) - f 0)).toReal

private theorem cutMeasurableVersion_measurable (W : KernelScale Cw) {s u t : ℝ}
    (hs : W.T * s + 2 ≤ W.T * u) (ht : W.T * u + 2 ≤ W.T * t) (x y : Plane) :
    Measurable (cutMeasurableVersion W η s u t x y) := by
  have hm₁ := (endpoint_regular W η s u hs).1
  have hm₂ := (endpoint_regular W η u t ht).1
  unfold cutMeasurableVersion
  have hm (z : Plane) : Measurable (fun ω => W.landscape η s u x z ω + W.landscape η u t z y ω) :=
    (hm₁ x z).add (hm₂ z y)
  exact (hm 0).add (ENNReal.measurable_toReal.comp
    (Measurable.iSup fun k => ENNReal.measurable_ofReal.comp ((hm (denseSeq Plane k)).sub (hm 0))))

private theorem cutMeasurableVersion_eq (W : KernelScale Cw) {s u t : ℝ}
    (hs : W.T * s + 2 ≤ W.T * u) (ht : W.T * u + 2 ≤ W.T * t) (x y : Plane) (ω : W.Ω)
    (hmax : IsAttainedMax (fun z => W.landscape η s u x z ω + W.landscape η u t z y ω)
      (cutMaximum W η s u t x y ω)) :
    cutMeasurableVersion W η s u t x y ω = cutMaximum W η s u t x y ω := by
  let f := fun z : Plane => W.landscape η s u x z ω + W.landscape η u t z y ω
  let F := cutMaximum W η s u t x y ω
  have hl : Continuous (fun xy : Plane × Plane => W.landscape η s u xy.1 xy.2 ω) :=
    (endpoint_regular W η s u hs).2 ω
  have hr : Continuous (fun xy : Plane × Plane => W.landscape η u t xy.1 xy.2 ω) :=
    (endpoint_regular W η u t ht).2 ω
  have hL : Continuous (fun z : Plane => (x, z)) := continuous_const.prodMk continuous_id
  have hR : Continuous (fun z : Plane => (z, y)) := continuous_id.prodMk continuous_const
  have hl' := hl.comp hL
  have hr' := hr.comp hR
  have hcont : Continuous f := hl'.add hr'
  obtain ⟨hx, z, hz⟩ := hmax
  have hf : Continuous (fun z => ENNReal.ofReal (f z - f 0)) :=
    ENNReal.continuous_ofReal.comp (hcont.sub continuous_const)
  have hh : (⨆ k : ℕ, ENNReal.ofReal (f (denseSeq Plane k) - f 0)) =
      ENNReal.ofReal (F - f 0) := by
    refine le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal (sub_le_sub_right (hx _) _)) ?_
    have h : ENNReal.ofReal (f z - f 0) ≤ ⨆ k : ℕ, ENNReal.ofReal (f (denseSeq Plane k) - f 0) :=
      (denseRange_denseSeq Plane).induction_on z (isClosed_le hf continuous_const)
        (fun k => le_iSup (fun k => ENNReal.ofReal (f (denseSeq Plane k) - f 0)) k)
    change f z = F at hz
    rwa [hz] at h
  change f 0 + (⨆ k : ℕ, ENNReal.ofReal (f (denseSeq Plane k) - f 0)).toReal = F
  rw [hh, ENNReal.toReal_ofReal (sub_nonneg.2 (hx 0))]
  ring

public theorem cutError_aemeasurable (W : KernelScale Cw) {M s u t : ℝ} (hM : 0 < M)
    (hT : 0 < W.T) (hs : W.T * s + 2 ≤ W.T * u) (ht : W.T * u + 2 ≤ W.T * t)
    (hmax : ∀ᵐ ω ∂W.P, ∀ x y, IsAttainedMax
      (fun z => W.landscape η s u x z ω + W.landscape η u t z y ω)
      (cutMaximum W η s u t x y ω)) :
    AEMeasurable (fun ω => ⨆ (x : Plane) (y : Plane) (_ : ‖x‖ < M ∧ ‖y‖ < M),
      ENNReal.ofReal |W.landscape η s t x y ω - cutMaximum W η s u t x y ω|) W.P := by
  let B : Set (Plane × Plane) := {z | ‖z.1‖ < M ∧ ‖z.2‖ < M}
  have hn : Nonempty B := ⟨⟨(0, 0), by simpa [B] using hM⟩⟩
  let z (n : ℕ) := (denseSeq B n).1
  let X := fun ω => ⨆ k : ℕ, ENNReal.ofReal
    |W.landscape η s t (z k).1 (z k).2 ω - cutMeasurableVersion W η s u t (z k).1 (z k).2 ω|
  have hst : W.T * s + 2 ≤ W.T * t := by linarith
  obtain ⟨hm, hc⟩ := endpoint_regular W η s t hst
  have hX : Measurable X := Measurable.iSup fun k =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hm (z k).1 (z k).2).sub (cutMeasurableVersion_measurable W hs ht (z k).1 (z k).2)))
  refine hX.aemeasurable.congr ?_
  filter_upwards [hmax] with ω hw
  let F := fun xy : Plane × Plane =>
    ENNReal.ofReal |W.landscape η s t xy.1 xy.2 ω - cutMaximum W η s u t xy.1 xy.2 ω|
  have hC := cut_continuous (η := η) W hT hs ht ω hw
  have hF : Continuous F := ENNReal.continuous_ofReal.comp (((hc ω).sub hC).abs)
  have hX' : X ω = ⨆ k : ℕ, F (z k) := by
    dsimp only [X, F]
    apply iSup_congr
    intro k
    rw [cutMeasurableVersion_eq W hs ht _ _ ω (hw _ _)]
  rw [hX']
  refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_)
  · exact le_iSup_of_le (z k).1 (le_iSup_of_le (z k).2
      (le_iSup_of_le (denseSeq B k).2 le_rfl))
  · have hh : Continuous (fun z : B => F z.1) := hF.comp continuous_subtype_val
    have hclosed : IsClosed {w : B | F w.1 ≤ ⨆ k : ℕ, F (z k)} :=
      isClosed_le hh continuous_const
    have hh' : (⟨(x, y), h⟩ : B) ∈ {w : B | F w.1 ≤ ⨆ k : ℕ, F (z k)} :=
      (denseRange_denseSeq B).induction_on (⟨(x, y), h⟩ : B) hclosed
        (fun k => le_iSup (fun k => F (z k)) k)
    exact hh'

end KPZ.KernelEstimates
