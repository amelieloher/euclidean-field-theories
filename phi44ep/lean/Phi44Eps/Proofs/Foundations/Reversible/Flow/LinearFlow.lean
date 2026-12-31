module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Phi44Eps.Proofs.Foundations.Reversible.Flow.RadialCutoff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith

/-!
# The finite-time linear variational equation

Existence and uniqueness for the linear equation with coefficients that depend on the time.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set Metric Filter
open scoped NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At times strictly before the end of an interval, the interval derivative gives
a right derivative. -/
theorem semigroupRightDerivative_of_Icc {f : ℝ → F} {d : F} {T t : ℝ}
    (ht : t ∈ Ico 0 T) (hf : HasDerivWithinAt f d (Icc 0 T) t) :
    HasDerivWithinAt f d (Ici t) t := by
  refine hf.mono_of_mem_nhdsWithin ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin]
    with z hz htz
  exact ⟨ht.1.trans htz, hz.le⟩

/-- A continuous linear vector field has a solution on every compact time interval.
The equation and initial condition determine it on that interval. -/
theorem semigroupLinearFinite [CompleteSpace F] {B : ℝ → F →L[ℝ] F} {T : ℝ}
    (hT : 0 ≤ T) (hB : ContinuousOn B (Icc 0 T)) (x : F) :
    ∃ a : ℝ → F, a 0 = x ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt a (B t (a t)) (Icc 0 T) t) ∧
      ∀ a' : ℝ → F, a' 0 = x →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt a' (B t (a' t)) (Icc 0 T) t) →
        EqOn a' a (Icc 0 T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hB.norm
  let M' : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : ‖B t‖ ≤ (M' : ℝ) :=
    (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  let R := ‖x‖ * Real.exp ((M' : ℝ) * T) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let L : ℝ≥0 := M' * ⟨R, hR.le⟩
  let T' : ℝ≥0 := ⟨T, hT⟩
  let b (t : ℝ) (z : F) := B t (semigroupRadialCutoff R hR z)
  have hPL : IsPicardLindelof b (⟨0, left_mem_Icc.2 hT⟩ : Icc 0 T) x
      (L * T') 0 L (M' * 2) := by
    constructor
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun z _ w _ => ?_
      calc
        dist (b t z) (b t w) ≤ ‖B t‖ * dist (semigroupRadialCutoff R hR z)
            (semigroupRadialCutoff R hR w) := (B t).lipschitzWith.dist_le_mul (semigroupRadialCutoff R hR z) (semigroupRadialCutoff R hR w)
        _ ≤ ((M' * 2 : ℝ≥0) : ℝ) * dist z w := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
          exact mul_le_mul (hb t ht) ((semigroupRadialCutoff_lipschitz hR).dist_le_mul z w)
            dist_nonneg M'.2
    · intro z _
      exact hB.clm_apply continuousOn_const
    · intro t ht z _
      exact ((B t).le_opNorm _).trans (mul_le_mul (hb t ht)
        (semigroupRadialCutoff_norm_le hR _) (norm_nonneg _) M'.2)
    · change (L : ℝ) * max (T - 0) (0 - 0) ≤ ((L * T' : ℝ≥0) : ℝ) - 0
      simp only [NNReal.coe_mul, sub_zero, max_eq_left hT]
      exact le_rfl
  obtain ⟨a, ha₀, ha⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hca : ContinuousOn a (Icc 0 T) := fun t ht => (ha t ht).continuousWithinAt
  have harr (t : ℝ) (ht : t ∈ Icc 0 T) : ‖a t‖ ≤ R := by
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le hca
      (fun s hs => semigroupRightDerivative_of_Icc hs (ha s (Ico_subset_Icc_self hs)))
      (δ := ‖x‖) (by rw [ha₀])
      (K := (M' : ℝ)) (ε := 0) (fun s hs => by
        rw [add_zero]
        exact ((B s).le_opNorm _).trans (mul_le_mul (hb s (Ico_subset_Icc_self hs))
          (semigroupRadialCutoff_norm_le_self hR _) (norm_nonneg _) M'.2)) t ht
    rw [sub_zero, gronwallBound_ε0] at hg
    exact (hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 M'.2)) (norm_nonneg _))).trans (le_add_of_nonneg_right zero_le_one)
  have hfull (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt a (B t (a t)) (Icc 0 T) t := by
    simpa only [b, semigroupRadialCutoff_eq hR (harr t ht)] using ha t ht
  refine ⟨a, ha₀, hfull, fun a' ha'₀ ha' t ht => ?_⟩
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (a' - a) (B s (a' s - a s)) (Ici s) s := by
    rw [map_sub]
    exact semigroupRightDerivative_of_Icc hs
      ((ha' s (Ico_subset_Icc_self hs)).sub (hfull s (Ico_subset_Icc_self hs)))
  have hca' : ContinuousOn a' (Icc 0 T) := fun s hs => (ha' s hs).continuousWithinAt
  have hz : (a' - a) t = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hca'.sub hca)
    hd (by simp only [Pi.sub_apply, ha'₀, ha₀, sub_self])
    (fun s hs => ((B s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb s (Ico_subset_Icc_self hs)) (norm_nonneg _))) t ht
  exact sub_eq_zero.mp hz

end Phi44Eps.Proofs.Reversible.Flow
