module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Angle
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Samplewise jet localization

For L3967–L3979 and L4036–L4039. The source jet in an angle integral
is needed at the sampled argument; the other factors have polynomial sample bounds.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix
namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore ContinuousLinearMap

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The samplewise angle test uses the source's jet only at its sampled argument. -/
theorem sampled_local_jet (r : ℕ) {T B : ℝ} (hT : 1 ≤ T)
    {m : E → I → ℝ} {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)}
    {p : E × (I → ℝ)} (hp : ‖p‖ ≤ T)
    (hm : JetAt r m p.1 T) (hR : JetAt r R p.1 T)
    {f : E × (I → ℝ) → ℝ} (i : I) (θ : ℝ) (ξ : EuclideanSpace ℝ I)
    (hf : JetAt r f (p.1, gaussianAngle (m p.1) p.2 (R p.1 ξ) θ) B) :
    JetAt r (fun y : E × (I → ℝ) =>
      (R y.1 ξ) i * f (y.1, gaussianAngle (m y.1) y.2 (R y.1 ξ) θ)) p
      (2 ^ r * r.factorial * B * (8 * T * (1 + ‖ξ‖)) ^ (r + 1)) := by
  let V := 8 * T * (1 + ‖ξ‖)
  have hV : 1 ≤ V := by dsimp [V]; nlinarith [norm_nonneg ξ]
  have hmp := JetAt.affine (fst ℝ E (I → ℝ)) 0
    (by simpa using hm : JetAt r m (0 + fst ℝ E (I → ℝ) p) T)
  rw [max_eq_left (ContinuousLinearMap.norm_fst_le ..), one_pow, mul_one] at hmp
  have hm' : JetAt r (fun y : E × (I → ℝ) => m y.1) p T := by simpa using hmp
  have hRp := JetAt.affine (fst ℝ E (I → ℝ)) 0
    (by simpa using hR : JetAt r R (0 + fst ℝ E (I → ℝ) p) T)
  rw [max_eq_left (ContinuousLinearMap.norm_fst_le ..), one_pow, mul_one] at hRp
  let A : (EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.apply ℝ (I → ℝ) ξ
  have hA : ‖A‖ ≤ ‖ξ‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun D => by
    change ‖D ξ‖ ≤ ‖ξ‖ * ‖D‖
    rw [mul_comm]
    exact D.le_opNorm ξ
  have hn : JetAt r (fun y : E × (I → ℝ) => R y.1 ξ) p (T * ‖ξ‖) := by
    have hRp' : JetAt r (fun y : E × (I → ℝ) => R y.1) p T := by simpa using hRp
    exact (hRp'.map A).mono (by rw [mul_comm T]; gcongr)
  have hw : JetAt r (fun y : E × (I → ℝ) => y.1) p T :=
    (JetAt.linear (fst ℝ E (I → ℝ)) p).mono (by
      calc
        _ ≤ 1 * max 1 ‖p‖ := by gcongr; exact ContinuousLinearMap.norm_fst_le ..
        _ ≤ T := by simpa using max_le hT hp)
  have hz : JetAt r (fun y : E × (I → ℝ) => y.2) p T :=
    (JetAt.linear (snd ℝ E (I → ℝ)) p).mono (by
      calc
        _ ≤ 1 * max 1 ‖p‖ := by gcongr; exact ContinuousLinearMap.norm_snd_le ..
        _ ≤ T := by simpa using max_le hT hp)
  have hcz := ((hz.sub hm').smul (Real.cos θ)).mono
    (mul_le_of_le_one_left (by positivity : 0 ≤ T + T) (Real.abs_cos_le_one θ))
  have hsn := (hn.smul (Real.sin θ)).mono
    (mul_le_of_le_one_left (by positivity : 0 ≤ T * ‖ξ‖) (Real.abs_sin_le_one θ))
  have harg : JetAt r (fun y : E × (I → ℝ) =>
      (y.1, gaussianAngle (m y.1) y.2 (R y.1 ξ) θ)) p V := by
    refine ((hw.pair ((hm'.add hcz).add hsn)).mono (max_le ?_ ?_)).congr ?_
    · dsimp [V]; nlinarith [norm_nonneg ξ]
    · dsimp [V]; nlinarith [norm_nonneg ξ]
    · exact Filter.Eventually.of_forall fun y => by simp only [Bg.Homotopy.angle_eq]
  have hcomp := harg.comp hf
  rw [max_eq_right hV] at hcomp
  let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [L] using norm_le_pi_norm x i
  have hcoord : JetAt r (fun y : E × (I → ℝ) => (R y.1 ξ) i) p V := by
    refine (hn.map L).mono ((mul_le_of_le_one_left (by positivity) hL).trans ?_)
    dsimp [V]; nlinarith [norm_nonneg ξ]
  refine (hcoord.mul hcomp).mono ?_
  change 2 ^ r * V * (r.factorial * B * V ^ r) ≤
    2 ^ r * r.factorial * B * V ^ (r + 1)
  rw [pow_succ]
  ring_nf
  exact le_rfl

end
end SigmaModel.LiftInverseSource
