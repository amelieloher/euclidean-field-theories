module

public import Phi44.Proofs.P1.Grad.Core
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Bounded smooth cylinders with bounded derivatives form a dense subspace of
scalar (L^2). -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace Phi44.Proofs.Generator

private def BoundedCylinder (F : Field → ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Site) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ ∞ f ∧ (∀ j : ℕ, ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) ∧
      F = fun φ => f (fun i => φ (s i))

private theorem boundedCylinder_add {F G : Field → ℝ} (hF : BoundedCylinder F)
    (hG : BoundedCylinder G) : BoundedCylinder (F + G) := by
  obtain ⟨n, s, f, hf, hb, rfl⟩ := hF
  obtain ⟨m, t, g, hg, hc, rfl⟩ := hG
  let L : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd m i)
  let R : (Fin (n + m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd n i)
  have hL := hf.comp L.contDiff
  have hR := hg.comp R.contDiff
  refine ⟨n + m, Fin.append s t, (f ∘ L) + (g ∘ R), hL.add hR, fun j => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := hb j
    obtain ⟨B, hB⟩ := hc j
    refine ⟨A * ‖L‖ ^ j + B * ‖R‖ ^ j, fun z => ?_⟩
    rw [iteratedFDeriv_add_apply ((hL.of_le (by simp)).contDiffAt) ((hR.of_le (by simp)).contDiffAt)]
    rw [L.iteratedFDeriv_comp_right hf z (by simp), R.iteratedFDeriv_comp_right hg z (by simp)]
    have hbnd {k : ℕ} (a : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin k → ℝ) ℝ)
        (P : (Fin (n + m) → ℝ) →L[ℝ] (Fin k → ℝ)) :
        ‖a.compContinuousLinearMap (fun _ => P)‖ ≤ ‖a‖ * ‖P‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        a.norm_compContinuousLinearMap_le (fun _ => P)
    exact (norm_add_le _ _).trans (add_le_add
      ((hbnd _ L).trans (mul_le_mul_of_nonneg_right (hA _) (by positivity)))
      ((hbnd _ R).trans (mul_le_mul_of_nonneg_right (hB _) (by positivity))))
  · funext φ
    change f (fun i => φ (s i)) + g (fun i => φ (t i)) =
      f (fun i => φ (Fin.append s t (Fin.castAdd m i))) +
        g (fun i => φ (Fin.append s t (Fin.natAdd n i)))
    simp only [Fin.append_left, Fin.append_right]

private theorem boundedCylinder_smul {F : Field → ℝ} (hF : BoundedCylinder F)
    (c : ℝ) : BoundedCylinder (c • F) := by
  obtain ⟨n, s, f, hf, hb, rfl⟩ := hF
  refine ⟨n, s, c • f, hf.const_smul c, fun j => ?_, rfl⟩
  obtain ⟨A, hA⟩ := hb j
  refine ⟨‖c‖ * A, fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)

private def boundedClasses (μ : Measure Field) : Submodule ℝ (L2 μ) where
  carrier := {u | ∃ f, BoundedCylinder f ∧ (u : Field → ℝ) =ᵐ[μ] f}
  zero_mem' := by
    refine ⟨0, ⟨0, Fin.elim0, 0, contDiff_const, fun j => ?_, rfl⟩, Lp.coeFn_zero _ _ _⟩
    have hc : HasCompactSupport (0 : (Fin 0 → ℝ) → ℝ) := by
      change IsCompact (closure (Function.support (0 : (Fin 0 → ℝ) → ℝ)))
      rw [Function.support_zero, closure_empty]
      exact isCompact_empty
    have hs : ContDiff ℝ ∞ (0 : (Fin 0 → ℝ) → ℝ) := contDiff_const
    obtain ⟨A, _, hA⟩ := hc.exists_bound_iteratedFDeriv hs j
    exact ⟨A, hA j le_rfl⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    exact ⟨f + g, boundedCylinder_add hf hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    exact ⟨c • f, boundedCylinder_smul hf c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Bounded smooth cylinder representatives, with bounded derivatives of every
order, are dense in (L^2). -/
public theorem bounded_cylinder_dense (μ : Measure Field) [IsProbabilityMeasure μ] :
    Dense {u : L2 μ | ∃ (n : ℕ) (s : Fin n → Site) (f : (Fin n → ℝ) → ℝ),
      ContDiff ℝ ∞ f ∧ (∀ j : ℕ, ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) ∧
        (u : Field → ℝ) =ᵐ[μ] fun φ => f (fun i => φ (s i))} := by
  have h (u : L2 μ) (hu : u ∈ Grad.smoothClasses μ) : u ∈ boundedClasses μ := by
    obtain ⟨F, ⟨n, s, f, hf, hc, rfl⟩, hF⟩ := hu
    refine ⟨_, ⟨n, s, f, hf, fun j => ?_, rfl⟩, hF⟩
    obtain ⟨A, _, hA⟩ := hc.exists_bound_iteratedFDeriv hf j
    exact ⟨A, hA j le_rfl⟩
  have hd := (Grad.smooth_span_dense (μ := μ)).mono
    (show (Submodule.span ℝ (Grad.smoothClasses μ) : Set (L2 μ)) ⊆ boundedClasses μ from
      Submodule.span_le.2 h)
  refine hd.mono ?_
  rintro u ⟨F, ⟨n, s, f, hf, hA, rfl⟩, hF⟩
  exact ⟨n, s, f, hf, hA, hF⟩

end Phi44.Proofs.Generator
