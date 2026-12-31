module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.TwoGrad.CutoffSum
import Phi44.Proofs.S1314.TwoGrad.CutoffEnergy
import Phi44.Proofs.S1314.TwoGrad.CutEnergySum

/-!
# Inserting the intermediate corrector into the spin pairing

In line 5290 the sum of the local test profiles is paired
with the response gradient after multiplication by the
intermediate corrector. The error is controlled by the
cutoff energy and the local resolvent errors.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- The error in the pairing at line 5290, with the squared
variation of the inward cutoffs retained on the right. -/
public theorem corrector_insertion_le (hOne : OneFormIdentity.Stmt) (hRes : HResolventExistsUnique.Stmt)
    {L : ℕ} [NeZero L] {I : Type*} [Fintype I] [Nonempty I]
    (mass g r : ℝ) (hg : 0 < g) (hr : 0 < r)
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain (torusGibbs L mass g) u U)
    (N : TorusField L → TorusSite L → ℂ)
    (v : I → TorusField L → TorusSite L → ℂ)
    (χ : I → TorusSite L → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hval : ∀ i x, χ i x ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ i j, i ≠ j → ∀ x, χ i x = 0 ∨ χ j x = 0)
    (hs : ∀ i x, χ i x ≠ 1 → ∀ φ, v i φ x = 0)
    (hLip : ∀ i x k, |χ i (x + unitSite k) - χ i x| ≤ D)
    (P : I → TorusField L → TorusSite L → ℂ)
    (GP : I → TorusSite L → TorusField L → TorusSite L → ℂ)
    (hP : ∀ i, IsHResolvent (torusGibbs L mass g) mass g r (v i) (P i) (GP i))
    (hNV : ∀ i x, MemLp (fun φ => N φ x * v i φ x) 2 (torusGibbs L mass g)) :
    let μ := torusGibbs L mass g
    let V (φ : TorusField L) (x : TorusSite L) := ∑ i, v i φ x
    let E := ∑ i, (sqNormField μ (fun φ x => P i φ x - N φ x * v i φ x)).toReal
    ‖l2InnerField μ (fun φ x => V φ x - N φ x * V φ x) u‖ ≤
      r * Real.sqrt (sqNormField μ V).toReal *
        Real.sqrt (2 * (hForm μ mass g u U u U).re + 24 * D ^ 2 * (sqNormField μ u).toReal) +
        Real.sqrt E * Real.sqrt (sqNormField μ u).toReal := by
  intro μ V E
  let w (i : I) (φ : TorusField L) (x : TorusSite L) := (χ i x : ℂ) * u φ x
  let W (i : I) (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := (χ i x : ℂ) * U x φ y
  let nv (i : I) (φ : TorusField L) (x : TorusSite L) := N φ x * v i φ x
  obtain ⟨hw, hcut, hnorm⟩ := disjoint_cutoff_energy hOne mass g hg u U hu χ D hD hval hsep hLip
  have hwM (i x) : MemLp (fun φ => w i φ x) 2 μ := ((hw i) x).1.1
  have hZ (i : I) : ∃ z Z, IsHResolvent μ mass g r (w i) z Z :=
    (hRes L mass g hg r hr (w i) (hwM i)).1
  choose z Z hZ using hZ
  have hs' (i : I) (x : TorusSite L) (hx : χ i x ≠ 1) (φ : TorusField L) :
      v i φ x = 0 ∧ nv i φ x = 0 := ⟨hs i x hx φ, by simp only [nv, hs i x hx φ, mul_zero]⟩
  have hsum := summed_cutoff_pairing_le hOne mass g r hg hr u (fun x => (hu x).1.1)
    v nv P z w GP Z W χ (fun _ _ _ => rfl) hs' hP hZ hw hNV
  have heq : (fun φ x => V φ x - N φ x * V φ x) =
      fun φ x => ∑ i, (v i φ x - nv i φ x) := by
    funext φ x
    simp only [V, nv, Finset.mul_sum, Finset.sum_sub_distrib]
  have hsep' (φ : TorusField L) (x : TorusSite L) (i j : I) (hij : i ≠ j) :
      v i φ x = 0 ∨ v j φ x = 0 :=
    (hsep i j hij x).imp (fun hi => hs i x (by rw [hi]; norm_num) φ)
      (fun hj => hs j x (by rw [hj]; norm_num) φ)
  have he := separated_field_sq v (fun i => (hP i).2.1) hsep'
  have hsum' : ‖l2InnerField μ (fun φ x => ∑ i, (v i φ x - nv i φ x)) u‖ ≤
      r * Real.sqrt (sqNormField μ V).toReal *
        Real.sqrt (∑ i, (hForm μ mass g (w i) (W i) (w i) (W i)).re) +
      Real.sqrt E * Real.sqrt (∑ i, (sqNormField μ (w i)).toReal) := by
    rw [he]
    exact hsum
  rw [heq]
  exact hsum'.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcut) (mul_nonneg hr.le (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (Real.sqrt_nonneg _)))

end Phi44.Proofs.TwoGrad
