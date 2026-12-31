module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.DiskProblem.Potential
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential

/-!
# The periodic potential along a Gaussian bridge

Smoothness and bounded derivatives permit the use of Feynman–Kac regularity in
Step 1 of the proof of Proposition 5.6. The bound uniform in the period gives the small-width
estimate in Step 3 of the proof of Proposition 5.6.
-/

open Metric
open scoped ENNReal

namespace KPZ.Kernel

private theorem pairSumPotential_periodic (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {n : ℕ} (a : Fin n → Plane) (ha : ∀ i, a i ∈ lattice l) :
    (fun x => pairSumPotential η d v l (x + a)) = pairSumPotential η d v l := by
  funext x
  unfold pairSumPotential
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (x + a) i - (x + a) j = x i - x j + (a i - a j) by
    simp only [Pi.add_apply]; abel]
  exact WeightAux.periodize_add_lattice l _ _ (KPZ.sub_mem_lattice (ha i) (ha j))

public theorem pairSumPotential_deriv_bound (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤) (n j : ℕ) :
    ∃ C : ℝ, ∀ x : Fin n → Plane, ‖iteratedFDeriv ℝ j (pairSumPotential η d v l) x‖ ≤ C := by
  let V := pairSumPotential η d v l (n := n)
  have hc : Continuous (iteratedFDeriv ℝ j V) :=
    (KPZ.ContactSquare.pairSumPotential_contDiff η hd hl n).continuous_iteratedFDeriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → Plane)
    l.toReal).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  let a : Fin n → Plane := fun i => torusRep l (x i) - x i
  have ha (i : Fin n) : a i ∈ lattice l := WeightAux.torusRep_sub_mem l (x i)
  have hx : x + a ∈ closedBall 0 l.toReal := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
    intro i
    simpa only [a, Pi.add_apply, add_sub_cancel] using
      Foundations.Tools.norm_torusRep_le hl hlt (x i)
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := V) j a x
  rw [pairSumPotential_periodic η d v l a ha] at h
  rw [h]
  exact hC _ hx

/-- The factor on the right of the uniform estimate depends only on the mollifier and the
number of particles. -/
public theorem pairSumPotential_bounds (η : Mollifier) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d v : ℝ} {l : ℝ≥0∞}, 0 < d → d ≤ 1 → 0 ≤ v → 1 ≤ l →
      ∀ x : Fin n → Plane, 0 ≤ pairSumPotential η d v l x ∧
        pairSumPotential η d v l x ≤ B * v / d ^ 2 := by
  have hη : 0 ≤ η.autocorr 0 := DiskProblem.diskAutocorr_nonneg η _
  refine ⟨∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, η.autocorr 0,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hη, ?_⟩
  intro d v l hd hd₁ hv hl x
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (by exact_mod_cast hd₁ : ENNReal.ofReal d ≤ 1).trans hl
  unfold pairSumPotential
  have hbound (i j : Fin n) := moments_periodized_pairPotential_bounds η hd hv hl₀ hdl (x i - x j)
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hbound i j).1, ?_⟩
  simp only [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hbound i j).2.trans_eq ?_
  simp only [rescale, smul_zero, div_eq_mul_inv]
  ring

end KPZ.Kernel
