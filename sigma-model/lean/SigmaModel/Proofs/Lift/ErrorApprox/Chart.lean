module

public import SigmaModel.Proofs.Lift.Velocity.Chart
public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
public import SigmaModel.Proofs.Lift.FlatCost.Read
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-! Recovery of a coherent completion in the common coordinates of L4052–L4058. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftErrorApproxProof

open Bg LiftFlat

private theorem projected_coordinates {I : Type*} {n : ℕ} (e : Sph n)
    (q : Config I n) (g : ℝ) (x : I) :
    spinProj e (coordinatesAt (fun i : I × Fin n =>
      (g • spinProj e (q i.1 : Amb n) : Amb n) i.2) x) =
      g • spinProj e (q x : Amb n) := by
  have h : coordinatesAt (fun i : I × Fin n =>
      (g • spinProj e (q i.1 : Amb n) : Amb n) i.2) x =
      g • spinProj e (q x : Amb n) := by rfl
  rw [h, Bg.ZonalWeighted.proj_smul]
  congr 1
  change spinProj e (q x : Amb n) -
    inner ℝ (e : Amb n) (spinProj e (q x : Amb n)) • (e : Amb n) = _
  rw [show inner ℝ (e : Amb n) (spinProj e (q x : Amb n)) = 0 from
    Bg.ZonalWeighted.height_proj e (q x : Amb n), zero_smul, sub_zero]

theorem common_completion {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (e : Sph n) (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (hs : (n + 1 : ℝ) ≤ Real.log D.strength) (hs1 : 1 ≤ Real.log D.strength)
    (hg : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2 * Real.log D.strength ^ 60) < 1)
    (hV : D.chart.IsCoherent e V)
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (hz : ‖D.chart.coordinates q V‖ ≤ Real.log D.strength ^ 2) :
    ∃ p ∈ D.commonBox 55, D.commonRead e p = (q, V) := by
  classical
  let s := Real.log D.strength
  let g := spinNoise D.strength
  let w : D.OutputCoord → ℝ := fun i => (g⁻¹ • spinProj e (V i.1 : Amb n) : Amb n) i.2
  let y := D.chart.coordinates q V
  let z := (D.chart.commonFrame e V)ᵀ *ᵥ y
  have hs0 : 0 < s := by linarith
  have hm (k l : ℕ) (h : k ≤ l) : s ^ k ≤ s ^ l := pow_le_pow_right₀ hs1 h
  have hw : ‖w‖ ≤ s ^ 45 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    exact (PiLp.norm_apply_le _ _).trans (hV j.1).2
  have hanti (x) : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) :=
    (by norm_num : (-1 : ℝ) < 0).trans (hV _).1
  have hy (x) : ‖coordinatesAt y x‖ ≤ s ^ 3 := by
    refine (norm_coordinatesAt_le y x).trans ?_
    calc
      _ ≤ s * s ^ 2 := mul_le_mul hs hz (norm_nonneg _) hs0.le
      _ = _ := by ring
  have hz' : ‖z‖ ≤ s ^ 55 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have he := LiftVelocity.coordinatesAt_frame_transpose D.chart e V y j.1
    have hn : ‖coordinatesAt z j.1‖ = ‖coordinatesAt y j.1‖ := by
      rw [show z = _ from rfl, he]
      apply (Bg.ShortestRotation.proof n (V (D.chart.parent j.1)) e _).1
      rw [real_inner_comm]
      exact hanti _
    exact (PiLp.norm_apply_le (coordinatesAt z j.1) j.2).trans
      (hn ▸ (hy j.1).trans (hm 3 55 (by decide)))
  have hreadV : D.chart.outputAt e w = V := by
    funext j
    apply Subtype.ext
    have hp := projected_coordinates e V g⁻¹ j
    have hh := (hV j).2
    have hsm : |g| * ‖spinProj e (coordinatesAt w j)‖ ≤ 1 := by
      rw [show spinProj e (coordinatesAt w j) = _ from hp, abs_of_pos hg]
      calc
        _ ≤ g * s ^ 45 := mul_le_mul_of_nonneg_left hh hg.le
        _ ≤ g * (2 * s ^ 60) := mul_le_mul_of_nonneg_left
          ((hm 45 60 (by decide)).trans (by linarith [pow_nonneg hs0.le 60])) hg.le
        _ ≤ 1 := hsmall.le
    rw [LiftFlat.output_graph D.chart e w j hsm, hp]
    exact (LiftFlat.graph_repr e (V j) (hV j).1.le
      (by change spinProj e (V j : Amb n) = g • (g⁻¹ • spinProj e (V j : Amb n))
          rw [smul_smul, mul_inv_cancel₀ hg.ne', one_smul])).symm
  have hreadQ : D.chart.read V y = q := by
    funext x
    have hsize : ‖g⁻¹ • spinProj (V (D.chart.parent x)) (q x : Amb n)‖ ≤ (s ^ 3) ^ 20 := by
      rw [← pow_mul]
      exact (hy x).trans (hm 3 60 (by decide))
    have hsmall' : |g| * (2 * (s ^ 3) ^ 20) < 1 := by
      rw [abs_of_pos hg, ← pow_mul]
      exact hsmall
    exact SpinContraction.chart_readout_recovers (V (D.chart.parent x)) q x
      (pow_pos hs0 3) hg.ne' hsmall' (hq x).le hsize
  refine ⟨(w,z), ⟨hw, by simpa using hz'⟩, ?_⟩
  unfold LiftStepData.commonRead
  dsimp only
  rw [hreadV, LiftVelocity.frame_mul_transpose D.chart e V hanti, hreadQ]

open Classical in
theorem completed_divergence {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (e : Sph n) (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (hs : (n+1:ℝ) ≤ Real.log D.strength) (hs1 : 1 ≤ Real.log D.strength)
    (hg : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2*Real.log D.strength^60) < 1)
    (hV : D.chart.IsCoherent e V)
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (hz : ‖D.chart.coordinates q V‖ ≤ Real.log D.strength^2)
    (out : Config ((liftAux L D.strength).Grp 1) n → ℝ) (A B : ℝ)
    (hB : LiftJetLe 1 {w | ‖w‖ ≤ Real.log D.strength^45} B
      (fun w => out (D.chart.outputAt e w)))
    (hA : LiftJetLe 1 (D.commonBox 55) A (fun p =>
      let v := D.commonRead e p
      liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
        D.uncut (Pi.single α 1) v.1 v.2 - out v.2)) :
    |liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V) D.uncut
      (Pi.single α 1) q V - out V| ≤ A ∧ |out V| ≤ B := by
  obtain ⟨p,hp,hread⟩ := common_completion D e q V hs hs1 hg hsmall hV hq hz
  have ha := hA.2 0 (by decide) p hp
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at ha
  rw [hread] at ha
  have hb := hB.2 0 (by decide) p.1 hp.1
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
  have he : D.chart.outputAt e p.1 = V := congrArg Prod.snd hread
  exact ⟨ha,he ▸ hb⟩

end SigmaModel.LiftErrorApproxProof
