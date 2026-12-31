module

public import SigmaModel.Defs.Cost.Testing
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Moments of the finite rotation matrix action used at L7582–L7587. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PointCopy

open FormCalc

/-- A fixed finite matrix acting on square-integrable rotation coefficients gives
measurable rotation coordinates with the same moment order, at measurable spins. -/
theorem action_moments {Ω Λ : Type*} [MeasurableSpace Ω] [Fintype Λ]
    {R n : ℕ} [NeZero R] {μ : Measure Ω} {p : ℝ≥0∞}
    (J : Matrix (LiftLabel (Site R R) n) Λ ℝ)
    (F : Ω → Λ → ℝ) (q : Ω → Config (Site R R) n)
    (hF : Measurable F) (hq : Measurable q)
    (hm : ∀ a, MemLp (fun h => F h a) p μ) :
    ∀ I, Measurable (fun h => costOneAction J (F h) (q h) I) ∧
      MemLp (fun h => costOneAction J (F h) (q h) I) p μ := by
  classical
  let G (a : LiftLabel (Site R R) n) (h : Ω) := (J *ᵥ F h) a
  have hG a : Measurable (G a) ∧ MemLp (G a) p μ := by
    unfold G Matrix.mulVec dotProduct
    exact ⟨Finset.measurable_fun_sum _ fun c _ =>
      measurable_const.mul ((measurable_pi_apply c).comp hF),
      memLp_finsetSum _ fun c _ => (hm c).const_mul _⟩
  intro I
  let v (τ : Bg.RotPlane n) (z : Sph n) := (Bg.planeGenerator τ (z : Amb n)) (I 0).2
  have hv (τ : Bg.RotPlane n) : Continuous (v τ) := by
    unfold v
    fun_prop
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hq' : Measurable (fun h => q h (I 0).1) := (measurable_pi_apply _).comp hq
  have hv' (τ : Bg.RotPlane n) :
      MemLp (fun h => v τ (q h (I 0).1)) ∞ μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hv τ).continuousOn
    exact memLp_top_of_bound ((hv τ).measurable.comp hq').aestronglyMeasurable C
      (Filter.Eventually.of_forall fun h => hC _ (Set.mem_univ _))
  have he : (fun h => costOneAction J (F h) (q h) I) =
      fun h => ∑ τ : Bg.RotPlane n, G ((I 0).1, τ) h * v τ (q h (I 0).1) := by
    funext h
    simp [costOneAction, oneArr, liftGenerator, G, v]
  rw [he]
  exact ⟨Finset.measurable_fun_sum _ fun τ _ =>
    (hG ((I 0).1, τ)).1.mul ((hv τ).measurable.comp hq'),
    memLp_finsetSum _ fun τ _ => (hG ((I 0).1, τ)).2.mul (hv' τ)⟩

end SigmaModel.PointCopy
