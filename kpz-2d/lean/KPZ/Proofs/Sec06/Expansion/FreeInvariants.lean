module

public import KPZ.Defs.TrialOperators
public import KPZ.Proofs.Sec06.Expansion.FreeLaw
import KPZ.Proofs.Sec06.OneStep.Cancellation
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec05.Trial.Transfer

/-! Free steps preserve mass and permutation symmetry in Step 2 of the proof of Theorem 6.4. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Expansion

open Foundations

public theorem freeTransfer_mass {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) {n : ℕ} {ν ν' : PositionMeasures n}
    (h : IsFreeTransfer l r t ν ν') : ν' Set.univ = ν Set.univ := by
  let _ := Trial.transferKernel_markov (zero_lt_one.trans_le hl) hlt n
  have he : freeTransfer l r t (fun _ : Fin n → Plane => (1 : ℝ)) = fun _ => 1 := by
    funext Z
    rw [← Trial.transferKernel_integral hr _ measurable_const Z, integral_const, probReal_univ, one_smul]
  have hi := h.2 (fun _ => 1) measurable_const (fun _ _ _ => rfl) (by simp)
  have : IsFiniteMeasure ν.variation := SignedMeasure.totalVariation_eq_variation ν ▸ inferInstance
  have : IsFiniteMeasure ν'.variation := SignedMeasure.totalVariation_eq_variation ν' ▸ inferInstance
  rw [he, VectorMeasure.integral_const, VectorMeasure.integral_const] at hi
  change 1 * ν' Set.univ = 1 * ν Set.univ at hi
  simpa only [one_mul] using hi

private theorem projected_perm {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {n : ℕ} {ν : PositionMeasures n} (hν : IsProjectedMeasure l ν)
    (σ : Equiv.Perm (Fin n)) :
    IsProjectedMeasure l (ν.map (fun X => X ∘ σ)) := by
  have hσ : Measurable (fun X : Fin n → Plane => X ∘ σ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  have hπ := (projectedPositionVariation.1 l hl hlt n).1
  change (ν.map (fun X => X ∘ σ)).map (projectPositions l) = _
  ext U hU
  rw [VectorMeasure.map_apply _ hπ hU, VectorMeasure.map_apply _ hσ (hπ hU),
    VectorMeasure.map_apply _ hσ hU]
  change ν ((fun X : Fin n → Plane => X ∘ σ) ⁻¹' (projectPositions l ⁻¹' U)) = _
  rw [show (fun X : Fin n → Plane => X ∘ σ) ⁻¹' (projectPositions l ⁻¹' U) =
      projectPositions l ⁻¹' ((fun X : Fin n → Plane => X ∘ σ) ⁻¹' U) from rfl,
    ← VectorMeasure.map_apply _ hπ (hσ hU), hν]

public theorem freeTransfer_symmetric {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {n : ℕ} {ν ν' : PositionMeasures n}
    (h : IsFreeTransfer l r t ν ν') (hν : IsSymmetricPositions ν) : IsSymmetricPositions ν' := by
  intro σ
  have hσ : Measurable (fun X : Fin n → Plane => X ∘ σ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  apply OneStep.projected_ext projectedPositionVariation hl hlt (projected_perm hl hlt h.1 σ) h.1
  intro f hf hp hb
  let g (X : Fin n → Plane) := f (X ∘ σ)
  have hg : Measurable g := hf.comp hσ
  have hgp : IsPeriodicTest l g := fun β hβ X => hp (β ∘ σ) (fun i => hβ (σ i)) (X ∘ σ)
  have hgb (X) := hb (X ∘ σ)
  have h₀ := freePositionTransfer l hl n r r t hr le_rfl hrt f hf hp hb
  rw [OneStep.signedIntegral_map_bdd ν' hσ hf hb]
  change integrateSigned ν' g = integrateSigned ν' f
  calc
    _ = integrateSigned ν (freeTransfer l r t g) := h.2 g hg hgp hgb
    _ = integrateSigned ν (fun X => freeTransfer l r t f (X ∘ σ)) := by
      congr 1
      funext X
      exact OneStep.freeTransfer_comp_perm l σ f X
    _ = integrateSigned ν (freeTransfer l r t f) := by
      rw [← OneStep.signedIntegral_map_bdd ν hσ h₀.2.1 h₀.1, hν σ]
    _ = _ := (h.2 f hf hp hb).symm

public theorem freePositions_symmetric {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) : IsSymmetricPositions (freePositions l s n) := by
  intro σ
  let e : (Fin n → Plane) ≃ᵐ (Fin n → Plane) := MeasurableEquiv.piCongrLeft (fun _ => Plane) σ.symm
  have he (X : Fin n → Plane) : e X = X ∘ σ := by
    funext i
    rw [show (e : (Fin n → Plane) → (Fin n → Plane)) = _ from
      MeasurableEquiv.coe_piCongrLeft σ.symm, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hπ := (projectedPositionVariation.1 l hl hlt n).1
  let _ := freePositionLaw_probability hs
  have hme : MeasurePreserving e (Measure.pi (fun _ : Fin n => freePositionLaw s))
      (Measure.pi (fun _ : Fin n => freePositionLaw s)) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => freePositionLaw s) σ.symm
  have hcomm : e ∘ projectPositions l = projectPositions l ∘ e := by
    funext X
    rw [Function.comp_apply, Function.comp_apply, he, he]
    rfl
  apply OneStep.projected_ext projectedPositionVariation hl hlt
    (projected_perm hl hlt (freePositions_projected hl hlt hs n) σ)
    (freePositions_projected hl hlt hs n)
  intro f hf _ hb
  have hm : Measurable (fun X : Fin n → Plane => X ∘ σ) := funext he ▸ e.measurable
  rw [OneStep.signedIntegral_map_bdd _ hm hf hb, integrate_freePositions hl hlt hs,
    integrate_freePositions hl hlt hs]
  simp_rw [← he]
  change (∫ X, (f ∘ e) X ∂(Measure.pi (fun _ : Fin n => freePositionLaw s)).map
    (projectPositions l)) = _
  rw [integral_map hπ.aemeasurable (hf.comp e.measurable).aestronglyMeasurable,
    integral_map hπ.aemeasurable hf.aestronglyMeasurable]
  change (∫ X, f ((e ∘ projectPositions l) X) ∂Measure.pi (fun _ : Fin n => freePositionLaw s)) = _
  rw [hcomm]
  exact hme.integral_comp' (fun X => f (projectPositions l X))

end KPZ.Expansion
