module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.CutoffCompletion
import Phi44.Proofs.S1314.TwoGrad.LocalizedEnergy
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.CutEnergySum
import Phi44.Proofs.S1314.TwoGrad.DisjointEnergy
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Cutoff energy of the response gradient

The cutoffs used with the inward taper have disjoint supports.
Adding one complementary cutoff and applying (e.bonds) gives
the bound corresponding to equation (5208).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- The two sums of cutoff energies and norms of the localized
response gradients, with the variation cost of the cutoffs. -/
public theorem disjoint_cutoff_energy (hOne : OneFormIdentity.Stmt) {L : ℕ} [NeZero L]
    {I : Type*} [Fintype I] [Nonempty I] (mass g : ℝ) (hg : 0 < g)
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain (torusGibbs L mass g) u U)
    (χ : I → TorusSite L → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hval : ∀ i x, χ i x ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i j, i ≠ j → ∀ x, χ i x = 0 ∨ χ j x = 0)
    (hLip : ∀ i x k, |χ i (x + unitSite k) - χ i x| ≤ D) :
    let μ := torusGibbs L mass g
    let w (i : I) (φ : TorusField L) (x : TorusSite L) := (χ i x : ℂ) * u φ x
    let W (i : I) (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := (χ i x : ℂ) * U x φ y
    (∀ i, HVecDomain μ (w i) (W i)) ∧
    (∑ i, (hForm μ mass g (w i) (W i) (w i) (W i)).re) ≤
      2 * (hForm μ mass g u U u U).re + 24 * D ^ 2 * (sqNormField μ u).toReal ∧
    (∑ i, (sqNormField μ (w i)).toReal) ≤ (sqNormField μ u).toReal := by
  intro μ w W
  have hw (i) : HVecDomain μ (w i) (W i) := form_domain_spatial_cutoff (χ i) hu
  refine ⟨hw, ?_, ?_⟩
  · have hsupp (x : TorusSite L) : ∃ i, ∀ j ≠ i, χ j x = 0 := by
      classical
      by_cases h : ∃ i, χ i x ≠ 0
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, fun j hj => (hs j i hj x).resolve_right hi⟩
      · obtain ⟨i⟩ := ‹Nonempty I›
        exact ⟨i, fun j _ => not_ne_iff.mp fun hj => h ⟨j,hj⟩⟩
    obtain ⟨χ', hχ', hsq, hK⟩ := complete_spatial_cutoffs χ hD hval hsupp hLip
    let w' i φ x := (χ' i x : ℂ) * u φ x
    let W' i x φ y := (χ' i x : ℂ) * U x φ y
    have H := localized_form_bound hOne mass g hg χ' 2 (6 * D ^ 2) hsq hK u U hu
    have hQ : 0 ≤ (hForm μ mass g (w' none) (W' none) (w' none) (W' none)).re :=
      corrector_form_nonneg hOne mass g hg _ _ (form_domain_spatial_cutoff (χ' none) hu)
    change (∑ i, (hForm μ mass g (w' i) (W' i) (w' i) (W' i)).re) ≤ _ at H
    rw [Fintype.sum_option] at H
    have hqq (i) : w' (some i) = w i := by simp only [w', w, hχ']
    have hQQ (i) : W' (some i) = W i := by simp only [W', W, hχ']
    simp only [hqq, hQQ] at H
    linarith only [H, hQ]
  · have hU (x) := (hu x).1.1
    have hW (i x) := ((hw i) x).1.1
    have hs' (φ : TorusField L) (x : TorusSite L) (i j : I) (hij : i ≠ j) :
        w i φ x = 0 ∨ w j φ x = 0 :=
      (hs i j hij x).imp (fun h => by simp [w,h]) (fun h => by simp [w,h])
    let v (φ : TorusField L) (x : TorusSite L) := ∑ i, w i φ x
    have hv (x) : MemLp (fun φ => v φ x) 2 μ := memLp_finsetSum _ fun i _ => hW i x
    rw [← separated_field_sq w hW hs', ← integral_normsq_field hv, ← integral_normsq_field hU]
    refine integral_mono (integrable_finsetSum _ fun x _ => OneForm.integrableNormSq (hv x))
      (integrable_finsetSum _ fun x _ => OneForm.integrableNormSq (hU x)) fun φ => ?_
    apply Finset.sum_le_sum
    intro x _
    change ‖∑ i, w i φ x‖ ^ 2 ≤ ‖u φ x‖ ^ 2
    rw [norm_sq_sum_separated _ (hs' φ x)]
    classical
    by_cases hn : ∃ i, χ i x ≠ 0
    · obtain ⟨i, hi⟩ := hn
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [w, (hs j i hj x).resolve_right hi])
        (fun hi' => (hi' (Finset.mem_univ _)).elim)]
      change ‖(χ i x : ℂ) * u φ x‖ ^ 2 ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hval i x).1]
      exact pow_le_pow_left₀ (mul_nonneg (hval i x).1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hval i x).2) 2
    · have h0 (i : I) : χ i x = 0 := not_ne_iff.mp fun h => hn ⟨i,h⟩
      simp only [w, h0, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, sq_nonneg]

end Phi44.Proofs.TwoGrad
