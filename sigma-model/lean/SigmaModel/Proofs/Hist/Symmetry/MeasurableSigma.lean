module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! # Measurability on dependent sums for HistorySymmetry (P2:L1785, L1864). -/

public section

open MeasureTheory

namespace SigmaModel.HistorySymmetry

theorem measurable_sigma_mk {I : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    (i : I) : Measurable (Sigma.mk i : A i → Sigma A) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  exact iInf_le _ i

theorem measurable_from_sigma {I : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    {T : Type*} [MeasurableSpace T] {f : Sigma A → T}
    (h : ∀ i, Measurable (fun a => f ⟨i, a⟩)) : Measurable f := by
  rw [measurable_iff_comap_le]
  refine le_iInf fun i => MeasurableSpace.comap_le_iff_le_map.mp ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (h i)

@[expose] def measurableSigmaCongr {I K : Type*} {A : I → Type*} {B : K → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ k, MeasurableSpace (B k)]
    (e : I ≃ K) (f : ∀ i, A i ≃ᵐ B (e i)) : Sigma A ≃ᵐ Sigma B where
  toEquiv := Equiv.sigmaCongr e (fun i => (f i).toEquiv)
  measurable_toFun := measurable_from_sigma fun i =>
    (measurable_sigma_mk (e i)).comp (f i).measurable
  measurable_invFun := measurable_from_sigma fun k => by
    obtain ⟨i, rfl⟩ := e.surjective k
    have h (b : B (e i)) :
        (e.sigmaCongr fun j => (f j).toEquiv).symm ⟨e i, b⟩ = ⟨i, (f i).symm b⟩ := by
      apply (e.sigmaCongr fun j => (f j).toEquiv).injective
      rw [Equiv.apply_symm_apply]
      change _ = Sigma.mk (e i) ((f i) ((f i).symm b))
      rw [MeasurableEquiv.apply_symm_apply]
    simpa only [h, Function.comp_def] using
      (measurable_sigma_mk i).comp (f i).symm.measurable

end SigmaModel.HistorySymmetry
