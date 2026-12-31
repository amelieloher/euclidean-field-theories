module

public import SigmaModel.Proofs.Pin.ZeroSums.KernelSums
public import SigmaModel.Proofs.Pin.ZeroSums.LocalTensor
public import SigmaModel.Proofs.Pin.ZeroSums.Tensor
public import SigmaModel.Proofs.Pin.SourceModerate.Proof
public import SigmaModel.Proofs.Pin.Brackets.Constants
public import SigmaModel.Proofs.Lift.UncutEquivariance.Closed.LiftUncutEquivariance
public import SigmaModel.Proofs.Lift.Equivariance.Closed.LiftOneEquivariance
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! PinPatchZeroSums, L4528–L4531. The physical bracket cancels on a constant
outgoing plane, and the common chart inverse, pushforward, cutoff and fold preserve
this cancellation in each of the two outgoing sites. -/

public section

namespace SigmaModel

open Bg Bg.Homotopy Filter PinZeroSums LiftUncutSmoothProof
open scoped Matrix Topology RealInnerProductSpace

noncomputable section

private def geometry {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (X : TorusChain) (i : ℕ) (φ : ℝ → ℝ) (hgrid : D.grid = ordinaryGrid φ L)
    (hper : LiftPatchPeriod D X i) (hr : ChartReady D)
    (hlog : 32 ≤ Real.log D.strength) (hnext : D.strength / 2 ≤ D.nextStrength) :
    LiftOneSmoothProof.Geometry D X i 2 := by
  have hscale : spinNoise D.strength * Real.log D.strength ^ 60 < 1 :=
    hr.scale_small.trans_le (inv_le_one_of_one_le₀ (by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  rw [spinNoise, inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hr.positive), mul_one] at hscale
  refine ⟨φ, hgrid, hper, by linarith, by linarith, by norm_num, ?_, hscale.le⟩
  norm_num
  exact hlog.trans (le_self_pow₀ hr.hs (by decide))

private theorem clip_small {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    (hr : ChartReady D) :
    spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1 := by
  have hδ : (8 * (n + 2 : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have h : spinNoise D.strength * Real.log D.strength ^ 60 < (2 : ℝ)⁻¹ :=
    hr.scale_small.trans_le hδ
  rw [← pow_mul, show 3 * 20 = (60 : ℕ) by decide]
  linarith

/-- Both site sums vanish on the actual quotient period. -/
theorem PinPatchZeroSums.proof : PinPatchZeroSums.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hBpoly hc hcC J J' Cjet
  by_cases hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2
  · obtain ⟨be, hbe, hEquiv⟩ := LiftUncutEquivariance.proof n hn L hL
      φ A F σpoly Bpoly d Cjet J
    obtain ⟨bc, hbc, hCut⟩ := LiftOneEquivariance.proof n hn L hL
      φ A F σpoly Bpoly d Cjet J
    obtain ⟨_, hSm⟩ := LiftUncutSmooth.proof n hn L hL φ A F σpoly Bpoly d c C hc hcC 0
    obtain ⟨_, bs, _, hbs, hSmooth⟩ := hSm J Cjet
    obtain ⟨_, hSm'⟩ := LiftOneSmooth.proof n hn L hL φ A F σpoly
      Bpoly d c C 2 hc hcC (by norm_num) 0
    obtain ⟨_, bsc, _, hbsc, hSmoothCut⟩ := hSm' J Cjet
    obtain ⟨_, hM⟩ := PinSourceModerate.proof n L hn hL φ A F σpoly Bpoly d c C
      hσ hBpoly hc hcC 0
    obtain ⟨_, bm, _, hbm, hModerate⟩ := hM J Cjet
    obtain ⟨bt, hbt, hChart⟩ := LiftFlatScore.chart_threshold n
    have ht : ∀ᶠ b : ℝ in atTop, Real.exp 1 < b ∧
        max 32 (L : ℝ) ≤ Real.log b ∧ be ≤ b ∧ bc ≤ b ∧ bs ≤ b ∧ bsc ≤ b ∧
        bm ≤ b ∧ bt ≤ b := by
      filter_upwards [eventually_gt_atTop (Real.exp 1),
        Real.tendsto_log_atTop.eventually_ge_atTop (max 32 (L : ℝ)),
        eventually_ge_atTop be, eventually_ge_atTop bc, eventually_ge_atTop bs,
        eventually_ge_atTop bsc, eventually_ge_atTop bm, eventually_ge_atTop bt]
        with b hb hl he hc hs hsc hm ht
      exact ⟨hb, hl, he, hc, hs, hsc, hm, ht⟩
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp ht
    refine ⟨b₀, (hb₀ b₀ le_rfl).1, ?_⟩
    intro D hD hJ hupper hlocal hspec X i hper hnext hnext' q V a b Y Z
    obtain ⟨hbig, hlog, he, hcut, hs, hsc, hm, ht⟩ := hb₀ D.strength hD
    have hr : ChartReady D :=
      ⟨(Real.exp_pos 1).trans hbig, by linarith [le_max_left (32 : ℝ) (L : ℝ)],
        (hChart D.strength ht).2⟩
    have hP := raw_cov_posDef D c C hc hcC hupper hspec
    have hW := raw_polynomial_jets D hn hr hlocal
    have hE := hEquiv D he hJ hlocal hP
    have hS := fun e x a p hp => (hSmooth D hs hJ hlocal hupper hspec e x a p hp).1
    have H := geometry D X i φ hlocal.1 hper hr
      ((le_max_left _ _).trans hlog) hnext
    have hread := uncut_read_sums D PinBracketConstants.proof hr.hs (noise_pos hr)
      (clip_small hr) hE hS
    have hjets (e : Sph n) V (hV : D.chart.IsCoherent e V) S j :
        HasPolynomialJets (fun z => D.pinChartSource V S z j) := by
      apply clipped_test_jets D.chart V (zero_lt_one.trans_le hr.hs)
      · exact (hModerate D hm hJ hupper hlocal hspec e V hV S j).1
      · intro u v huv
        unfold LiftStepData.pinChartSource
        rw [huv]
    have hUncut (e : Sph n) V' q' (hV : D.chart.IsCoherent e V')
        (a b : Bg.RotPlane n) (Y Z : (liftAux L D.strength).Grp 1) x y :
        (∑ u, D.pinUncutTensor J' q' V' (.inr ((u,a),(Z,b))) x y) = 0 ∧
        (∑ v, D.pinUncutTensor J' q' V' (.inr ((Y,a),(v,b))) x y) = 0 := by
      constructor
      · exact uncut_tensor_sum_zero D J' q' V' (fun u => .inr ((u,a),(Z,b)))
          (fun z x => (hread e V' hV z a b Y Z x).1)
          (fun u j => hjets e V' hV _ j) (hP V') (hW V').1 x y
      · exact uncut_tensor_sum_zero D J' q' V' (fun v => .inr ((Y,a),(v,b)))
          (fun z x => (hread e V' hV z a b Y Z x).2)
          (fun v j => hjets e V' hV _ j) (hP V') (hW V').1 x y
    refine ⟨fun x y => local_tensor_sums D X i J' H ((le_max_right _ _).trans hlog)
      hUncut q V x y a b Y Z, ?_⟩
    have hUC := (hSmoothCut D hsc hJ hlocal hupper hspec
      (by linarith) hnext' X i hper).1
    exact cut_sums PinBracketConstants.proof (D.kernel X i) hUC
      (hCut D hcut hJ hlocal hP X i hper) q V a b Y Z
  · refine ⟨Real.exp 2, Real.exp_lt_exp.mpr (by norm_num), ?_⟩
    intro D _ _ _ hlocal
    exact False.elim (hσ (fun p hp => (hlocal.2.2.2.2.1 p hp).1))

end

end SigmaModel
