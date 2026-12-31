module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Product seeds for local samplers, P2:L4635–4646
Transpose independent arrays, and push a product of seeds through a parameterized draw.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalForwardStage

theorem map_pi_transpose {I J : Type*} [Fintype I] [Fintype J] {X : J → Type*}
    [∀ j, MeasurableSpace (X j)] (ν : ∀ j, I → Measure (X j))
    [∀ j i, IsProbabilityMeasure (ν j i)] :
    (Measure.pi (fun i => Measure.pi fun j => ν j i)).map (fun z j i => z i j) =
      Measure.pi (fun j => Measure.pi (ν j)) := by
  let e : (Σ _ : I, J) ≃ (Σ _ : J, I) :=
    ⟨fun p => ⟨p.2,p.1⟩, fun p => ⟨p.2,p.1⟩, fun p => by cases p; rfl,
      fun p => by cases p; rfl⟩
  let a := (MeasurableEquiv.piCurry (fun (_ : I) (j : J) => X j)).symm
  let b := MeasurableEquiv.piCongrLeft (fun p : Σ _ : J, I => X p.1) e
  let c := MeasurableEquiv.piCurry (fun (j : J) (_ : I) => X j)
  have h : (fun (z : I → ∀ j, X j) (j : J) (i : I) => z i j) =
      ⇑c ∘ ⇑b ∘ ⇑a := rfl
  rw [h, ← Measure.map_map (c.measurable) (b.measurable.comp a.measurable),
    ← Measure.map_map b.measurable a.measurable]
  simp only [← Measure.infinitePi_eq_pi]
  rw [show _ = _ from Measure.infinitePi_map_piCurry_symm (fun i j => ν j i)]
  have hb : (Measure.infinitePi fun p : Σ _ : I, J => ν p.2 p.1).map b =
      Measure.infinitePi (fun p : Σ _ : J, I => ν p.1 p.2) :=
    Measure.infinitePi_map_piCongrLeft (fun p : Σ _ : J, I => ν p.1 p.2) e
  rw [hb]
  exact Measure.infinitePi_map_piCurry ν

theorem map_product_draw {A U B : Type*} [MeasurableSpace A] [MeasurableSpace U]
    [MeasurableSpace B] (μ : Measure A) [SFinite μ] (ν : Measure U) [SFinite ν]
    (κ : Kernel A B) [IsSFiniteKernel κ] {f : A × U → B} (hf : Measurable f)
    (h : ∀ᵐ a ∂μ, ν.map (fun u => f (a,u)) = κ a) :
    (μ.prod ν).map (fun z => (z.1, f z)) = μ ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
    Measure.prod_apply ((measurable_fst.prodMk hf) hs), Measure.compProd_apply hs]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  have hm : Measurable (fun u => f (a,u)) := hf.comp measurable_prodMk_left
  rw [← ha, Measure.map_apply hm (measurable_prodMk_left hs)]
  rfl

theorem map_pi_option {I : Type*} [Fintype I] {X : Option I → Type*}
    [∀ j, MeasurableSpace (X j)] (ν : ∀ j, Measure (X j)) [∀ j, SigmaFinite (ν j)] :
    (Measure.pi ν).map (fun z => (fun i => z (some i), z none)) =
      (Measure.pi fun i => ν (some i)).prod (ν none) := by
  rw [← Measure.pi_map_piOptionEquivProd ν]
  exact (MeasurableEquiv.piOptionEquivProd X).map_map_symm

end SigmaModel.CalForwardStage
