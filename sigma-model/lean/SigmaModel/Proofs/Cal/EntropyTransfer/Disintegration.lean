module

public import SigmaModel.Proofs.Cal.EntropyTransfer.Variation
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Laws of retained data and restricted outputs
Used for `CalEntropyTransfer` and `CalEntropyChordTransfer`, P2:L4752, L4815: when the output
depends on the retained data `w` only through the input `v w`, draws from the input and the output
have, given `w`, a law depending only on `v w`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

/-- Composing a lifted kernel with a map of the base. -/
theorem map_compProd_comap {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (P : Measure Ω) [SFinite P] {g : Ω → A} (hg : Measurable g)
    (C : Kernel A B) [IsSFiniteKernel C] :
    (P ⊗ₘ C.comap g hg).map (fun q => (g q.1, q.2)) = P.map g ⊗ₘ C := by
  have hF : Measurable (fun q : Ω × B => (g q.1, q.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hF,
    Measure.lintegral_compProd (show Measurable (fun q : Ω × B => f (g q.1, q.2)) from hf.comp hF),
    Measure.lintegral_compProd hf, lintegral_map hf.lintegral_kernel_prod_right' hg]
  rfl

variable {Ω W V O B : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace V]
  [MeasurableSpace O] [MeasurableSpace B]

/-- If the output depends on `w` only through `v w`, then so does any quantity drawn from
`(v w, output)`: the law of `(w, ·)` is read from the law of `(v w, ·)`, P2:L4752. -/
theorem retained_law [MeasurableSpace.CountablyGenerated B]
    (P : Measure Ω) [IsProbabilityMeasure P] {w : Ω → W} (hw : Measurable w)
    {v : W → V} (hv : Measurable v) {out : Ω → O} (hout : Measurable out)
    (K0 : Kernel V O) [IsMarkovKernel K0]
    (hK0 : P.map (fun z => (w z, out z)) = P.map w ⊗ₘ K0.comap v hv)
    (C : Kernel (V × O) B) [IsMarkovKernel C] (K : Kernel V B) [IsMarkovKernel K]
    (g : Ω → V × O) (hg : Measurable g) (hgdef : ∀ z, g z = (v (w z), out z))
    (hK : (P ⊗ₘ C.comap g hg).map (fun q => (v (w q.1), q.2)) = P.map (fun z => v (w z)) ⊗ₘ K) :
    (P ⊗ₘ C.comap g hg).map (fun q => (w q.1, q.2)) = P.map w ⊗ₘ K.comap v hv := by
  obtain ⟨M, hMm, hM⟩ : ∃ M : Kernel V B, IsMarkovKernel M ∧ ∀ (x : V) (f : B → ℝ≥0∞),
      Measurable f → ∫⁻ y, f y ∂M x = ∫⁻ o, ∫⁻ y, f y ∂C (x, o) ∂K0 x := by
    refine ⟨C ∘ₖ (Kernel.id ×ₖ K0), inferInstance, fun x f hf => ?_⟩
    have h : (C ∘ₖ (Kernel.id ×ₖ K0)) x = C ∘ₘ (K0 x).map (Prod.mk x) := by
      rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    rw [h, Measure.lintegral_bind C.aemeasurable hf.aemeasurable,
      lintegral_map hf.lintegral_kernel measurable_prodMk_left]
  have hwo : Measurable (fun z => (w z, out z)) := hw.prodMk hout
  have key : ∀ f : W × B → ℝ≥0∞, Measurable f →
      ∫⁻ z, ∫⁻ y, f (w z, y) ∂C (v (w z), out z) ∂P =
        ∫⁻ x, ∫⁻ y, f (x, y) ∂M (v x) ∂P.map w := by
    intro f hf
    obtain ⟨H, hH, hHdef⟩ : ∃ H : W × O → ℝ≥0∞, Measurable H ∧
        H = fun p => ∫⁻ y, f (p.1, y) ∂C (v p.1, p.2) := by
      refine ⟨_, ?_, rfl⟩
      have : Measurable (fun p : (W × O) × B => f (p.1.1, p.2)) :=
        hf.comp (measurable_fst.fst.prodMk measurable_snd)
      exact this.lintegral_kernel_prod_right'
        (κ := C.comap (fun p : W × O => (v p.1, p.2))
          ((hv.comp measurable_fst).prodMk measurable_snd))
    have e : ∫⁻ z, ∫⁻ y, f (w z, y) ∂C (v (w z), out z) ∂P = ∫⁻ z, H (w z, out z) ∂P := by
      rw [hHdef]
    rw [e, ← lintegral_map hH hwo, hK0, Measure.lintegral_compProd hH]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply, hM _ (fun y => f (x, y)) (hf.comp measurable_prodMk_left), hHdef]
  have hlaw : ∀ f : W × B → ℝ≥0∞, Measurable f →
      ∫⁻ q, f (w q.1, q.2) ∂(P ⊗ₘ C.comap g hg) =
        ∫⁻ x, ∫⁻ y, f (x, y) ∂M (v x) ∂P.map w := by
    intro f hf
    have hF : Measurable (fun q : Ω × B => f (w q.1, q.2)) :=
      hf.comp ((hw.comp measurable_fst).prodMk measurable_snd)
    rw [Measure.lintegral_compProd hF, ← key f hf]
    refine lintegral_congr fun z => ?_
    rw [Kernel.comap_apply, hgdef]
  have hvw : Measurable (fun z => v (w z)) := hv.comp hw
  have hMK : M =ᵐ[P.map (fun z => v (w z))] K := by
    have := isProbabilityMeasure_map' P hvw
    refine Kernel.ae_eq_of_compProd_eq ?_
    rw [← hK]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hF : Measurable (fun q : Ω × B => (v (w q.1), q.2)) :=
      (hvw.comp measurable_fst).prodMk measurable_snd
    have hf' : Measurable (fun p : W × B => f (v p.1, p.2)) :=
      hf.comp ((hv.comp measurable_fst).prodMk measurable_snd)
    have hinner : Measurable (fun u => ∫⁻ y, f (u, y) ∂M u) := hf.lintegral_kernel_prod_right'
    rw [Measure.lintegral_compProd hf, lintegral_map hf hF, hlaw _ hf',
      lintegral_map hinner hvw]
    exact (lintegral_map (hinner.comp hv) hw).symm
  have hMK' : ∀ᵐ x ∂P.map w, M (v x) = K (v x) := by
    have h : (P.map w).map v = P.map (fun z => v (w z)) := Measure.map_map hv hw
    exact ae_of_ae_map hv.aemeasurable (h ▸ hMK)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hF : Measurable (fun q : Ω × B => (w q.1, q.2)) :=
    (hw.comp measurable_fst).prodMk measurable_snd
  rw [lintegral_map hf hF, hlaw f hf, Measure.lintegral_compProd hf]
  refine lintegral_congr_ae ?_
  filter_upwards [hMK'] with x hx
  rw [hx, Kernel.comap_apply]

end SigmaModel.CalEntropyTransfer
