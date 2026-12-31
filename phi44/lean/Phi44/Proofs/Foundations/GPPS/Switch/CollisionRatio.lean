module

public import Phi44.Proofs.Foundations.GPPS.Switch.WordCount
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Basic.ENNReal.BigOperators

/-! # The negligible proportion of exterior coincidences at fixed currents -/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} {U : Finset V} {n m : Current (Option V)} {A B : Moment V}

/-- Count the exterior assignments of a single colour. -/
@[expose] public noncomputable def goodPlacementCount (U : Finset V) (n : Current (Option V)) (A : Moment V)
    (N : ℕ) : ℕ := ∏ x : U, (N - A x).descFactorial (degree n (some x.val))

/-- Count the exterior assignments of both colours avoiding all coincidences. -/
@[expose] public noncomputable def safePlacementCount (U : Finset V) (n m : Current (Option V)) (A B : Moment V)
    (N : ℕ) : ℕ := ∏ x : U,
  (N - (A x + B x)).descFactorial (degree n (some x.val) + degree m (some x.val))

/-- Eventually every site has room for all marks and endpoints. -/
public theorem eventually_placement_fits (U : Finset V) (n m : Current (Option V)) (A B : Moment V) :
    ∀ᶠ N in atTop, ∀ x : U, A x + B x + (degree n (some x.val) + degree m (some x.val)) ≤ N := by
  classical
  filter_upwards [eventually_ge_atTop (∑ x : U,
    (A x + B x + (degree n (some x.val) + degree m (some x.val))))] with N hN
  intro x
  exact (Finset.single_le_sum (f := fun x : U =>
    A x + B x + (degree n (some x.val) + degree m (some x.val)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans hN

private theorem ratio_one (a b s t : ℕ) :
    Tendsto (fun N : ℕ => (((N - (a + b)).descFactorial (s + t) : ℕ) : ℝ≥0∞) /
      ((((N - a).descFactorial s : ℕ) : ℝ≥0∞) * (((N - b).descFactorial t : ℕ) : ℝ≥0∞)))
      atTop (𝓝 1) := by
  have ht := ENNReal.tendsto_ofReal (disjoint_placement_ratio a b s t)
  simp only [ENNReal.ofReal_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (a + b + (s + t))] with N hN
  have h₁ := Nat.descFactorial_pos.mpr (show s ≤ N - a by omega)
  have h₂ := Nat.descFactorial_pos.mpr (show t ≤ N - b by omega)
  have hp : (0 : ℝ) < (((N - a).descFactorial s : ℕ) : ℝ) * (((N - b).descFactorial t : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp

/-- At fixed projected currents the collision-free proportion converges to
one, the labeled-copy form of GPPS (3.10). -/
public theorem safePlacement_ratio_tendsto (U : Finset V) (n m : Current (Option V)) (A B : Moment V) :
    Tendsto (fun N : ℕ => (safePlacementCount U n m A B N : ℝ≥0∞) /
      ((goodPlacementCount U n A N : ℝ≥0∞) * goodPlacementCount U m B N)) atTop (𝓝 1) := by
  classical
  let f (x : U) (N : ℕ) := (((N - (A x + B x)).descFactorial
      (degree n (some x.val) + degree m (some x.val)) : ℕ) : ℝ≥0∞) /
    ((((N - A x).descFactorial (degree n (some x.val)) : ℕ) : ℝ≥0∞) *
      (((N - B x).descFactorial (degree m (some x.val)) : ℕ) : ℝ≥0∞))
  have h := ENNReal.tendsto_finsetProd_of_ne_top (s := Finset.univ)
    (f := f) (a := fun _ => 1) (fun x _ => ratio_one (A x) (B x) (degree n (some x.val)) (degree m (some x.val)))
    (fun _ _ => ENNReal.one_ne_top)
  simp only [Finset.prod_const_one] at h
  apply h.congr
  intro N
  unfold safePlacementCount goodPlacementCount
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact ENNReal.prod_div_distrib_of_ne_top (fun _ _ =>
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)).ne)

/-- There is at least one individually good placement in every block for
all sufficiently large block sizes. -/
public theorem eventually_goodPlacement_pos (U : Finset V) (n m : Current (Option V))
    (A B : Moment V) :
    ∀ᶠ N in atTop, 0 < goodPlacementCount U n A N * goodPlacementCount U m B N := by
  classical
  filter_upwards [eventually_placement_fits U n m A B] with N h
  refine mul_pos (Finset.prod_pos fun x _ => Nat.descFactorial_pos.mpr ?_)
    (Finset.prod_pos fun x _ => Nat.descFactorial_pos.mpr ?_)
  · have := h x
    omega
  · have := h x
    omega

end Phi44.Proofs.GPPS.Switch
