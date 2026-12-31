module

public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Proofs.Lift.Uncut.Readback
public import SigmaModel.Proofs.Lift.InverseSource.Frame

/-! PinSourceDivergence, L4436–L4457. Recover the common-coordinates point
from the fixed-output parent chart. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg LiftUncutSmoothProof LiftPushforward LiftFlatScore LiftFlat
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem parent_norm (e : Sph n) (V : Config (Coarse D) n)
    (hV : D.chart.IsCoherent e V) (z : D.InputCoord → ℝ) (x : Fine D) :
    ‖siteVector x z‖ ≤ (n + 1 : ℝ) * ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ := by
  have ha : -1 < inner ℝ (V (D.chart.parent x) : Amb n) (e : Amb n) := by
    rw [real_inner_comm]
    exact lt_trans (by norm_num) (hV _).1
  have he := LiftVelocity.coordinatesAt_frame_transpose D.chart e V z x
  rw [(show siteVector x z = coordinatesAt z x from by ext j; exact siteVector_apply x z j)]
  calc
    _ = ‖shortestRotation (V (D.chart.parent x)) e (coordinatesAt z x)‖ :=
      ((ShortestRotation.proof n (V (D.chart.parent x)) e ha).1 _).symm
    _ = ‖coordinatesAt ((D.chart.commonFrame e V)ᵀ *ᵥ z) x‖ := by rw [he]
    _ ≤ _ := norm_coordinatesAt_le _ _

theorem parent_plateau (e : Sph n) (V : Config (Coarse D) n)
    (hV : D.chart.IsCoherent e V) (hr : ChartReady D)
    (hn : (n+1 : ℝ) ≤ Real.log D.strength) (z : D.InputCoord → ℝ)
    (hz : ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ ≤ Real.log D.strength ^ 55) :
    ∀ x, ‖spinChartProject (V (D.chart.parent x)) z x‖ < Real.log D.strength ^ 60 := by
  intro x
  have hs : 1 < Real.log D.strength := by linarith [hr.log_ge]
  calc
    _ ≤ ‖siteVector x z‖ := project_norm_le D.chart V z x
    _ ≤ (n+1 : ℝ) * ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ :=
      parent_norm D e V hV z x
    _ ≤ Real.log D.strength * Real.log D.strength ^ 55 :=
      mul_le_mul hn hz (norm_nonneg _) (by positivity)
    _ = Real.log D.strength ^ 56 := by rw [pow_succ]; ring
    _ < _ := pow_lt_pow_right₀ hs (by decide)

theorem common_point (e : Sph n) (V : Config (Coarse D) n)
    (hV : D.chart.IsCoherent e V) (hr : ChartReady D)
    (S : ChartScale D.chart) (hn : (n+1 : ℝ) ≤ Real.log D.strength)
    (z : D.InputCoord → ℝ)
    (hz : ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ ≤ Real.log D.strength ^ 55) :
    let p : D.CommonCoords :=
      (ambientOutput D e (ambientConfig (Sum.elim (D.chart.read V z) V)),
        (D.chart.commonFrame e V)ᵀ *ᵥ z)
    p ∈ D.commonBox 55 ∧ D.commonRead e p = (D.chart.read V z, V) ∧
      LiftCoherentPair D e (D.chart.read V z) V := by
  classical
  let q := D.chart.read V z
  let v : Config (JointSite D) n := Sum.elim q V
  let w := ambientOutput D e (ambientConfig v)
  let R := D.chart.commonFrame e V
  let p : D.CommonCoords := (w, Rᵀ *ᵥ z)
  have hs : 1 < Real.log D.strength := by linarith [hr.log_ge]
  have hsite (x : Fine D) : ‖siteVector x z‖ ≤ Real.log D.strength ^ 56 := by
    calc
      _ ≤ (n+1 : ℝ) * ‖Rᵀ *ᵥ z‖ := parent_norm D e V hV z x
      _ ≤ Real.log D.strength * Real.log D.strength ^ 55 :=
        mul_le_mul hn hz (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hproj (x : Fine D) :
      ‖spinChartProject (V (D.chart.parent x)) z x‖ ≤ Real.log D.strength ^ 60 :=
    (project_norm_le D.chart V z x).trans ((hsite x).trans
      (pow_le_pow_right₀ hs.le (by decide)))
  have hw : D.chart.outputAt e w = V :=
    output_readback D e v (noise_pos hr).ne' (fun j => (hV j).1)
  have hR := LiftInverseSource.commonFrame_orthogonal D.chart e V
    (fun x => lt_trans (by norm_num) (hV (D.chart.parent x)).1)
  have hR' : R * Rᵀ = 1 := by
    ext i j
    have he := congrFun (congrFun hR.2 i) j
    by_cases hij : i = j <;> simpa only [Matrix.one_apply, R, hij, ite_true, ite_false] using he
  change p ∈ D.commonBox 55 ∧ D.commonRead e p = (q,V) ∧ LiftCoherentPair D e q V
  refine ⟨⟨output_norm D e v hr hV, ?_⟩, ?_, ?_⟩
  · change ‖p.2‖ ≤ Real.log D.strength ^ (55 : ℝ)
    rw [show (55 : ℝ) = ((55 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hz
  · change (D.chart.read (D.chart.outputAt e w)
      (D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ (Rᵀ *ᵥ z)),
      D.chart.outputAt e w) = (q,V)
    rw [hw, Matrix.mulVec_mulVec, hR', Matrix.one_mulVec]
  · refine ⟨hV, read_height_pos D.chart V S z hproj, ?_⟩
    rw [coordinates_read D.chart V S z hproj]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi := PiLp.norm_apply_le (siteVector i.1 (D.chart.tangent V *ᵥ z)) i.2
    have hcoord := siteVector_apply i.1 (D.chart.tangent V *ᵥ z) i.2
    have hi' : ‖(D.chart.tangent V *ᵥ z) i‖ ≤
        ‖siteVector i.1 (D.chart.tangent V *ᵥ z)‖ := by
      simpa only [← hcoord] using hi
    rw [projection_site] at hi'
    change ‖(D.chart.tangent V *ᵥ z) i‖ ≤ _
    have hp : ‖ambientProj (V (D.chart.parent i.1)) (siteVector i.1 z)‖ ≤
        ‖siteVector i.1 z‖ := by
      have he := project_norm_le D.chart V z i.1
      rw [chartProject_eq] at he
      exact he
    exact hi'.trans (hp.trans ((hsite i.1).trans
      ((pow_le_pow_right₀ hs.le (by decide : 56 ≤ 60)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)))))

end

end SigmaModel.PinSourceDivergenceProof
