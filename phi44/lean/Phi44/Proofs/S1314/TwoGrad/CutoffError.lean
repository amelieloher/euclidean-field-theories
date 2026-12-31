module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.CorrectorEnergyIncrement
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# Error from inserting the corrector into a localized pairing

The cutoff is one on the support of the input and of its corrector
multiple. Self-adjointness moves the resolvent to the cutoff
gradient, and the defect estimate gives the bound from line 5290.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem inner_sub_right {μ : Measure (TorusField L)}
    {u v w : TorusField L → TorusSite L → ℂ}
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ)
    (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) :
    l2InnerField μ u (fun φ i => v φ i - w φ i) = l2InnerField μ u v - l2InnerField μ u w := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using l2InnerField_lincomb hu hv hw 1 (-1)

private theorem inner_sub_left {μ : Measure (TorusField L)}
    {u v w : TorusField L → TorusSite L → ℂ}
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ)
    (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) :
    l2InnerField μ (fun φ i => u φ i - v φ i) w = l2InnerField μ u w - l2InnerField μ v w := by
  rw [spin_pair_swap (fun φ i => u φ i - v φ i) w, inner_sub_right hw hu hv, map_sub,
    ← spin_pair_swap u w, ← spin_pair_swap v w]

private theorem real_self_eq_sqNorm {μ : Measure (TorusField L)}
    {v : TorusField L → TorusSite L → ℂ} (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    (l2InnerField μ v v).re = (sqNormField μ v).toReal := by
  rw [field_norm_sum hv, l2InnerField_self_re μ v hv]
  rfl

/-- The estimate in (5210) for one block prior to summing. The
first term acquires the length (r) by the resolvent defect bound. -/
public theorem local_cutoff_pairing_le (hOne : OneFormIdentity.Stmt)
    (mass g r : ℝ) (hg : 0 < g)
    (v nv p z u w : TorusField L → TorusSite L → ℂ)
    (GP Gz Gw : TorusSite L → TorusField L → TorusSite L → ℂ)
    (χ : TorusSite L → ℝ) (hwEq : ∀ φ x, w φ x = (χ x : ℂ) * u φ x)
    (hs : ∀ x, χ x ≠ 1 → ∀ φ, v φ x = 0 ∧ nv φ x = 0)
    (hp : IsHResolvent (torusGibbs L mass g) mass g r v p GP)
    (hz : IsHResolvent (torusGibbs L mass g) mass g r w z Gz)
    (hw : HVecDomain (torusGibbs L mass g) w Gw)
    (hnv : ∀ i, MemLp (fun φ => nv φ i) 2 (torusGibbs L mass g)) :
    let μ := torusGibbs L mass g
    ‖l2InnerField μ (fun φ i => v φ i - nv φ i) u‖ ≤
      Real.sqrt (sqNormField μ v).toReal *
        (r * Real.sqrt (hForm μ mass g w Gw w Gw).re) +
      Real.sqrt (sqNormField μ (fun φ i => p φ i - nv φ i)).toReal *
        Real.sqrt (sqNormField μ w).toReal := by
  intro μ
  have he : l2InnerField μ (fun φ i => v φ i - nv φ i) u =
      l2InnerField μ (fun φ i => v φ i - nv φ i) w := by
    apply integral_congr_ae
    refine ae_of_all _ fun φ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : χ x = 1
    · rw [hwEq, h, Complex.ofReal_one, one_mul]
    · obtain ⟨hv, hn⟩ := hs x h φ
      simp only [hv, hn, sub_zero, map_zero, zero_mul]
  have hw' (i) := (hw i).1.1
  have hz' (i) := (hz.2.2.1 i).1.1
  have hp' (i) := (hp.2.2.1 i).1.1
  have hd : (sqNormField μ (fun φ i => w φ i - z φ i)).toReal ≤
      r ^ 2 * (hForm μ mass g w Gw w Gw).re := by
    rw [← real_self_eq_sqNorm (μ := μ) (v := fun φ i => w φ i - z φ i) (fun i => (hw' i).sub (hz' i))]
    exact corrector_resolvent_defect hOne mass g hg hw hz
  have hnorm := (Real.sqrt_le_sqrt hd).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hp.1.le])
  rw [he, inner_sub_left hp.2.1 hnv hw']
  have hSplit : l2InnerField μ v w - l2InnerField μ nv w =
      l2InnerField μ v (fun φ i => w φ i - z φ i) +
        l2InnerField μ (fun φ i => p φ i - nv φ i) w := by
    rw [inner_sub_right hp.2.1 hw' hz', inner_sub_left hp' hnv hw',
      corrector_resolvent_pairing_swap hp hz]
    abel
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_l2InnerField_le (fun i => (hp' i).sub (hnv i)) hw'))
  exact (norm_l2InnerField_le hp.2.1 (fun i => (hw' i).sub (hz' i))).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

end Phi44.Proofs.TwoGrad
