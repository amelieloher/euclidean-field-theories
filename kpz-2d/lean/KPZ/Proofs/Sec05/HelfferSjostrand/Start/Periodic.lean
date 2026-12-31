module

public import KPZ.Defs.Heights
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
public import KPZ.Proofs.Foundations.Flow.Primitive.Profiles
public import KPZ.Statements.Transform

/-!
# Periodic spatial derivatives

Translation leaves each spatial derivative periodic. Its norm can therefore
be bounded on a compact fundamental region for the flow in (2.2).
-/

open Set
open scoped ENNReal

namespace KPZ.Foundations.SmoothStart

/-- The spatial derivatives inherit the periods of a height. -/
public theorem jet_periodic {f : Plane → ℝ} {l : ℝ≥0∞}
    (hf : IsPeriodic l f) (j : ℕ) (x a : Plane) (ha : a ∈ lattice l) :
    iteratedFDeriv ℝ j f (x + a) = iteratedFDeriv ℝ j f x := by
  rw [← iteratedFDeriv_comp_add_right j a x, show (fun y => f (y + a)) = f from
    funext (hf a ha)]

/-- Each spatial derivative of a smooth periodic height is bounded. -/
public theorem exists_jet_bound {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : IsPeriodic l f) (hs : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have he := jet_periodic hf j x (torusRep l x - x) (WeightAux.torusRep_sub_mem l x)
  rw [add_sub_cancel] at he
  rw [← he]
  exact (hC _ (mem_closedBall_zero_iff.mpr (Tools.norm_torusRep_le hl hlt x))).trans
    (le_max_left _ _)

/-- A coordinate box containing representatives of every point of the torus. -/
public theorem exists_coordinate_box {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    ∃ L > 0, ∃ o : Fin 2 → ℝ, ∀ x : Plane,
      ∃ z ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), Primitive.plane (z - o) = torusRep l x := by
  let R := max 1 ‖Primitive.plane.symm.toContinuousLinearMap‖ * l.toReal
  let o : Fin 2 → ℝ := fun _ => R
  have hR : 0 < R := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (ENNReal.toReal_pos hl.ne' hlt.ne)
  refine ⟨2 * R, by positivity, o, fun x => ⟨Primitive.plane.symm (torusRep l x) + o, ?_, ?_⟩⟩
  · have H (i : Fin 2) : |Primitive.plane.symm (torusRep l x) i| ≤ R :=
      (norm_le_pi_norm (Primitive.plane.symm (torusRep l x)) i).trans
        ((Primitive.plane.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul (le_max_right _ _) (Tools.norm_torusRep_le hl hlt x)
            (norm_nonneg _) (by positivity)))
    constructor <;> intro i
    · change 0 ≤ Primitive.plane.symm (torusRep l x) i + R
      linarith only [(abs_le.mp (H i)).1]
    · change Primitive.plane.symm (torusRep l x) i + R ≤ 2 * R
      linarith only [(abs_le.mp (H i)).2]
  · simp only [add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]

end KPZ.Foundations.SmoothStart
