module

public import SigmaModel.Statements.Model.Literal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! MeanSpinNonzero. Once the other spins are fixed, at most one spin can cancel their sum
(L396–L398, L5156). -/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

private theorem toSphere_singleton {n : ℕ} (hn : 2 ≤ n) (u : Sph n) :
    (volume : Measure (Amb n)).toSphere {u} = 0 := by
  rw [Measure.toSphere_apply' _ (MeasurableSet.singleton u)]
  have h : (volume : Measure (Amb n)) (Submodule.span ℝ {(u : Amb n)} : Set (Amb n)) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have hu : (u : Amb n) ≠ 0 := by
      intro h0
      have : ‖(u : Amb n)‖ = 1 := by simp
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have h1 : Module.finrank ℝ (Submodule.span ℝ {(u : Amb n)}) = 1 := finrank_span_singleton hu
    rw [h, finrank_top] at h1
    simp at h1
    omega
  rw [measure_mono_null ?_ h, mul_zero]
  rintro x ⟨r, -, y, ⟨z, hz, rfl⟩, rfl⟩
  rw [Set.mem_singleton_iff.1 hz]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private theorem sphUnif_singleton {n : ℕ} (hn : 2 ≤ n) (u : Sph n) : sphUnif n {u} = 0 := by
  simp [sphUnif, normalize, toSphere_singleton hn u]

private theorem productUnif_mean {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (S : Finset ι) (hS : S.Nonempty) :
    ∀ᵐ η ∂productUnif ι n, (∑ x ∈ S, (η x : Amb n)) ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hS
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  have : NullSingletonClass (sphUnif n) := ⟨sphUnif_singleton hn⟩
  have hmeas : MeasurableSet {η : Config ι n | (∑ x ∈ S, (η x : Amb n)) = 0} :=
    (isClosed_singleton.preimage (by fun_prop : Continuous fun η : Config ι n =>
      ∑ x ∈ S, (η x : Amb n))).measurableSet
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => sphUnif n) (fun x => x ≠ x₀)
  rw [productUnif, ← hp.symm.measure_preimage hmeas.nullMeasurableSet]
  rw [Measure.measure_prod_null (hp.symm.measurable hmeas)]
  refine Eventually.of_forall fun ξ => ?_
  let i₀ : {x // ¬ x ≠ x₀} := ⟨x₀, by simp⟩
  let c : Amb n := -∑ x ∈ S.erase x₀, if h : x ≠ x₀ then (ξ ⟨x, h⟩ : Amb n) else 0
  have hsub : ∀ ζ ∈ Prod.mk ξ ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Sph n)
      (fun x => x ≠ x₀)).symm ⁻¹' {η : Config ι n | (∑ x ∈ S, (η x : Amb n)) = 0}),
      (ζ i₀ : Amb n) = c := by
    intro ζ hζ
    have hζ' : (∑ x ∈ S, (((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Sph n)
      (fun x => x ≠ x₀)).symm (ξ, ζ) x : Sph n) : Amb n)) = 0 := hζ
    rw [← Finset.add_sum_erase _ _ hx₀] at hζ'
    have h1 : ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Sph n)
      (fun x => x ≠ x₀)).symm (ξ, ζ) x₀ : Sph n) = ζ i₀ := by
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i₀]
    rw [h1] at hζ'
    rw [eq_neg_of_add_eq_zero_left hζ']
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.ne_of_mem_erase hx
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hx']
  by_cases hc : ‖c‖ = 1
  · have hcs : c ∈ Metric.sphere (0 : Amb n) 1 := by simpa using hc
    refine measure_mono_null (fun ζ hζ => ?_) (Measure.pi_hyperplane _ i₀ (⟨c, hcs⟩ : Sph n))
    exact Subtype.ext (hsub ζ hζ)
  · refine measure_mono_null (fun ζ hζ => ?_) (measure_empty)
    exact hc (by rw [← hsub ζ hζ]; simp)

theorem MeanSpinNonzero.proof : MeanSpinNonzero.Stmt := by
  intro n hn β R _ S hS
  classical
  have h1 := productUnif_mean hn S hS
  have h2 : torusLaw β R R n ≪ productUnif (Site R R) n := by
    unfold torusLaw normalize
    exact (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  filter_upwards [h2.ae_le h1] with η hη
  refine ⟨hη, ?_⟩
  unfold meanDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hη)]

end SigmaModel
