module

public import Phi44.Defs.S7.Energy
import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lattice symmetry of the renormalized energy

The block average intertwines the fine and coarse lattice actions.
A change of variables in the defining slice integral preserves the
symmetries required by Definition 8.1.
-/

open Matrix MeasureTheory

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem stepA_block_intertwines (σ : TorusSite N ≃ TorusSite N)
    (τ : TorusSite (b * N) ≃ TorusSite (b * N))
    (h : ∀ y x, blockAvg b N (σ y) (τ x) = blockAvg b N y x)
    (φ : TorusField (b * N)) (y : TorusSite N) :
    (blockAvg b N *ᵥ (fun x => φ (τ x))) y = (blockAvg b N *ᵥ φ) (σ y) := by
  simp only [mulVec, dotProduct]
  simp_rw [← h y]
  exact τ.sum_comp (fun x => blockAvg b N (σ y) x * φ x)

/-- A symmetry of the energy compatible with the block map descends to
the slice log-normalizer. -/
public theorem stepA_rgStep_equiv (σ : TorusSite N ≃ TorusSite N)
    (τ : TorusSite (b * N) ≃ TorusSite (b * N))
    (hblock : ∀ y x, blockAvg b N (σ y) (τ x) = blockAvg b N y x)
    {H : TorusField (b * N) → ℝ} (hH : ∀ φ, H (fun x => φ (τ x)) = H φ)
    (φ' : TorusField N) : rgStep b N H (fun y => φ' (σ y)) = rgStep b N H φ' := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite (b * N) => ℝ) τ.symm
  have he (φ : TorusField (b * N)) : e φ = fun x => φ (τ x) := by
    funext x
    obtain ⟨y, rfl⟩ := τ.symm.surjective x
    simp only [e, MeasurableEquiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]
  have hp := volume_measurePreserving_piCongrLeft (fun _ : TorusSite (b * N) => ℝ) τ.symm
  unfold rgStep
  congr 2
  calc
    _ = ∫ φ, Real.exp (-H (e φ) - (1 / 2) *
        ∑ y, ((blockAvg b N *ᵥ e φ) y - φ' (σ y))^2) := (hp.integral_comp' _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with φ
      rw [he, hH]
      simp_rw [stepA_block_intertwines σ τ hblock]
      rw [σ.sum_comp (fun y => ((blockAvg b N *ᵥ φ) y - φ' y)^2)]

/-- Negating the fields at both levels preserves the RG slice. -/
public theorem stepA_rgStep_even {H : TorusField (b * N) → ℝ}
    (hH : ∀ φ, H (-φ) = H φ) (φ' : TorusField N) :
    rgStep b N H (-φ') = rgStep b N H φ' := by
  unfold rgStep
  congr 2
  have : (volume : Measure (TorusField (b * N))).IsNegInvariant := ⟨by
    change Measure.map (fun x : TorusField (b * N) => -x) volume = volume
    let A : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ := -1
    have hA : det A ≠ 0 := by simp [A, det_neg]
    have he : ⇑(Matrix.toLin' A) = fun x : TorusField (b * N) => -x := by
      funext x
      change A *ᵥ x = -x
      simp only [A, neg_mulVec, one_mulVec]
    rw [← he, Real.map_matrix_volume_pi_eq_smul_volume_pi hA]
    simp [A, det_neg, abs_inv, abs_pow]⟩
  let f (φ : TorusField (b * N)) := Real.exp (-H φ - (1 / 2) *
    ∑ y, ((blockAvg b N *ᵥ φ) y - (-φ') y)^2)
  calc
    _ = ∫ φ, f (-φ) := (integral_neg_eq_self f volume).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with φ
      simp only [f, hH, Matrix.mulVec_neg, Pi.neg_apply, neg_sub_neg]
      congr 3
      refine Finset.sum_congr rfl fun y _ => ?_
      ring

end Phi44.Proofs
