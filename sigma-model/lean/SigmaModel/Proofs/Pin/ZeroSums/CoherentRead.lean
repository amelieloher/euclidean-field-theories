module

public import SigmaModel.Defs.Lift.Coherent
public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets

/-! Clipped input readouts stay within the coherent chart of L4409–L4411. -/

public section

namespace SigmaModel.PinZeroSums

open Bg
open scoped RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem read_coherent (hs : 1 ≤ Real.log D.strength) (hg : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (e : Sph n) (V : Config ((liftAux L D.strength).Grp 1) n)
    (hV : D.chart.IsCoherent e V) (z : LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) :
    LiftCoherentPair D e (D.chart.read V z) V := by
  let σ := Real.log D.strength ^ 3
  have hσ : 0 < σ := pow_pos (zero_lt_one.trans_le hs) _
  have hσpow : σ ^ 20 = Real.log D.strength ^ 60 := by
    dsimp [σ]
    rw [← pow_mul]
  let g := spinNoise D.strength
  have hgraph (x : (liftAux L D.strength).Grp 0) :
      (D.chart.read V z x : Amb n) = spinGraphChart (V (D.chart.parent x))
        (g • spinChartClip σ (spinChartProject (V (D.chart.parent x)) z x)) :=
    (SpinOutput.chart_point_graph _ hg.le hσ hsmall).1 _
  have hnorm (x : (liftAux L D.strength).Grp 0) :
      ‖spinChartClip σ (spinChartProject (V (D.chart.parent x)) z x)‖ ≤ 2 * σ ^ 20 :=
    (SpinOutput.clip_properties _ hσ).2.1 _
  have hnorm' (x : (liftAux L D.strength).Grp 0) :
      ‖g • spinChartClip σ (spinChartProject (V (D.chart.parent x)) z x)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left (hnorm x) hg.le).trans_lt hsmall
  refine ⟨hV, ?_, ?_⟩
  · intro x
    rw [hgraph, spinGraphChart, inner_add_right, real_inner_smul_right]
    have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (g • spinChartClip σ (spinChartProject (V (D.chart.parent x)) z x)).property
    rw [ht, real_inner_self_eq_norm_sq, show ‖(V (D.chart.parent x) : Amb n)‖ = 1 by simp]
    simp only [one_pow, mul_one, add_zero]
    have hn := norm_nonneg (g • spinChartClip σ (spinChartProject (V (D.chart.parent x)) z x))
    exact Real.sqrt_pos.mpr (by nlinarith [hnorm' x])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    let p := V (D.chart.parent a.1)
    let w := spinChartClip σ (spinChartProject p z a.1)
    have hp : ‖(p : Amb n)‖ = 1 := by simp
    have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
    have he : Bg.spinProj (p : Amb n) (spinGraphChart p (g • w)) = (g • w : SpinTangent p) := by
      simp [Bg.spinProj, spinGraphChart, inner_add_right, real_inner_smul_right, ht, hp]
    change ‖(g⁻¹ • Bg.spinProj (p : Amb n) (D.chart.read V z a.1 : Amb n) : Amb n) a.2‖ ≤ _
    rw [hgraph, he]
    change ‖(g⁻¹ • (g • (w : Amb n)) : Amb n) a.2‖ ≤ _
    rw [smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
    exact (PiLp.norm_apply_le _ _).trans ((hnorm a.1).trans_eq (by rw [hσpow]))

end

end SigmaModel.PinZeroSums
