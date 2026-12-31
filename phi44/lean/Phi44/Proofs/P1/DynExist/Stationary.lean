module

public import Phi44.Proofs.P1.DynExist.LawLimit

/-!
# Reversibility at all horizons gives stationarity
-/

@[expose] public section

open MeasureTheory

namespace Phi44.Proofs.DynExist

theorem isStationary_isReversible_of_revLaw {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → Field} {P : Measure Ω}
    (hm : ∀ t, 0 ≤ t → AEMeasurable (Y t) P) (h : RevLaw Y P) :
    IsStationaryProcess Y P ∧ IsReversibleProcess Y P := by
  refine ⟨⟨hm, fun s hs n t ht => ?_⟩, hm, h⟩
  set T : ℝ := s + ∑ i, t i with hT
  have hsum : ∀ i, t i ≤ ∑ j, t j := fun i =>
    Finset.single_le_sum (f := t) (fun j _ => ht j) (Finset.mem_univ i)
  have h1 := h T (by have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => ht j); rw [hT]; linarith) n
    (fun i => t i + s) (fun i => ⟨by linarith [ht i], by linarith [hsum i]⟩)
  have h2 := h (T - s) (by have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => ht j); rw [hT]; linarith) n t
    (fun i => ⟨ht i, by rw [hT]; linarith [hsum i]⟩)
  have e : ∀ i, T - (t i + s) = T - s - t i := fun i => by ring
  simp_rw [e] at h1
  rw [← h1, h2]

end Phi44.Proofs.DynExist
