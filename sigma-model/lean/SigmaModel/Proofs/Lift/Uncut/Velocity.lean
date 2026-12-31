module

public import SigmaModel.Proofs.Lift.Uncut.Series
public import SigmaModel.Proofs.Lift.Uncut.JetClosure
public import SigmaModel.Proofs.Lift.Uncut.ScoreJets
public import SigmaModel.Proofs.Lift.Uncut.GaussianData
public import SigmaModel.Proofs.Loc.Score.Scales

/-! Common-frame inverse velocity, with uniform strength exponents,
L3958–L3967 and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Matrix

noncomputable section

variable {n L : ℕ} [NeZero L]

@[expose] def commonVelocity (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel (Coarse D) n) (p : D.CommonCoords) : InputCoord D → ℝ :=
  liftInverseScalar (commonCov D e p.1) (commonMean D e p.1)
    (fun z => commonPerturbation D e (p.1,z)) (fun z => commonSource D e α (p.1,z))
    D.order p.2

/-- All finite jets on the wide box, without a quantitative strength requirement. -/
theorem velocity_smooth (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (Cjet : ℕ → ℝ) (D : LiftStepData n L)
    (hready : ChartReady D) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (α : LiftLabel (Coarse D) n) (p : D.CommonCoords)
    (hp : ‖p.1‖ < radius D) : ContDiffAt ℝ (⊤ : ENat) (commonVelocity D e α) p := by
  classical
  apply contDiffAt_infty.mpr
  intro r
  obtain ⟨Es, hs⟩ := commonSource_jets n L r hn φ A F σpoly Bpoly d
  obtain ⟨Bs, hBs, hsource⟩ := hs Cjet
  obtain ⟨Ew, hw⟩ := commonScore_jets n L r hn φ A F σpoly Bpoly d
  obtain ⟨Bw, hBw, hscore⟩ := hw Cjet
  obtain ⟨G, M, hG, hgauss⟩ := gaussian_data_jets n L r hn φ A F c C hc hcC
  let T := 1 + G + Bw*D.strength^Ew + Fintype.card (InputCoord D)
  have hbpos := hready.positive
  have hBw' : 0 ≤ Bw*D.strength^Ew := by positivity
  have hcard' : 0 ≤ (Fintype.card (InputCoord D) : ℝ) := by positivity
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hGT : G ≤ T := by dsimp [T]; linarith
  obtain ⟨K, E, hK, hrate⟩ := Tools.liftInverseScalar_param_rate T 0 M r 0 D.order hT
  let S : Set (OutputCoord D → ℝ) := Metric.ball 0 (radius D)
  have hS : ∀ w ∈ S, ‖w‖ ≤ radius D := fun w hw => by
    have hh : ‖w‖ < radius D := by simpa [S, Metric.mem_ball, dist_zero_right] using hw
    exact hh.le
  have hg w (hw : w ∈ S) := hgauss D hready hl.2.1 hl.1 hl.2.2.1 hupper hspec e w (hS w hw)
  have hcard : (Fintype.card (InputCoord D) : ℝ) ≤ T * Real.log D.strength^0 := by
    simp only [pow_zero, mul_one]
    dsimp [T]
    linarith [show 0 ≤ Bw*D.strength^Ew by positivity]
  have h := hrate (Real.log D.strength) (Bs*D.strength^Es) 1 S
    (commonCov D e) (commonMean D e)
    (fun w => Tools.gaussianSampleFactor c⁻¹ (commonCov D e w))
    (commonPerturbation D e) (commonSource D e α) hready.hs (by positivity) le_rfl
    Metric.isOpen_ball hcard (fun w hw => (hg w hw).2.2)
    (fun w hw => (hg w hw).1.mono (mul_le_mul_of_nonneg_right hGT (by positivity [hready.hs])))
    (fun w hw => (hg w hw).2.1.mono (mul_le_mul_of_nonneg_right hGT (by positivity [hready.hs])))
    (fun i w hw z k hk => (lower_jet (hscore D hready hl e (w,z) (hS w hw) i) hk).mono (by
      simp only [pow_zero, one_pow, mul_one]
      dsimp [T]
      linarith))
    (fun w hw z k hk => (lower_jet (hsource D hready hl e α (w,z) (hS w hw)) hk).mono (by simp))
  have hp' : p.1 ∈ S := by simpa [S, Metric.mem_ball, dist_zero_right] using hp
  exact contDiffAt_pi.mpr fun i => (h i p hp').1

/-- The wide chart contains the closed coherence box in its interior. -/
theorem small_norm_lt_radius (D : LiftStepData n L) (h : ChartReady D)
    {w : OutputCoord D → ℝ} (hw : ‖w‖ ≤ Real.log D.strength^45) : ‖w‖ < radius D :=
  hw.trans_lt (pow_lt_pow_right₀ (by linarith [h.log_ge]) (by decide))

/-- The finite inverse has a strength exponent independent of the inverse order. -/
theorem velocity_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) :
    ∃ E : ℕ, ∀ J (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → ChartReady D → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e α (p : D.CommonCoords), ‖p.1‖ ≤ Real.log D.strength^45 →
        LiftFlatScore.JetAt r (commonVelocity D e α) p (K * D.strength^E) := by
  classical
  obtain ⟨Es, hs⟩ := commonSource_jets n L r hn φ A F σpoly Bpoly d
  obtain ⟨Ew, hw⟩ := commonScore_jets n L r hn φ A F σpoly Bpoly d
  obtain ⟨a, ha⟩ := commonScore_value n L hn hL φ A F σpoly Bpoly d hσ
  obtain ⟨G, M, hG, hgauss⟩ := gaussian_data_jets n L r hn φ A F c C hc hcC
  refine ⟨Es+Ew*r+1, fun J Cjet => ?_⟩
  obtain ⟨Bs, hBs, hsource⟩ := hs Cjet
  obtain ⟨Bw, hBw, hscore⟩ := hw Cjet
  obtain ⟨Bv, T, hBv, hT, hvalue⟩ := ha Cjet
  let H := 1 + G + Bv + 4*(L:ℝ)^2*n
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  have hGH : G ≤ H := by
    dsimp [H]
    linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  have hVH : Bv ≤ H := by
    dsimp [H]
    linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  obtain ⟨K, E, hK, hrate⟩ := Tools.liftInverseScalar_param_rate H 80 M r a J hH
  have hev := LocScore.logPower_eventually_le (E : ℝ) (a := 1) (ε := 1)
    zero_lt_one zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp hev
  let W := max 1 Bw
  have hW : 1 ≤ W := le_max_left _ _
  refine ⟨K*Bs*W^r, max T U, by positivity, hT.trans_le (le_max_left _ _), ?_⟩
  intro D hb hready hJ hl hupper hspec e α p hp
  let s := Real.log D.strength
  have hs' : 1 ≤ s := hready.hs
  have hb' := hready.hb
  have hbpos := hready.positive
  let R₀ := W*D.strength^Ew
  have hR₀ : 1 ≤ R₀ := one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ hb')
  let S : Set (OutputCoord D → ℝ) := Metric.ball 0 (s^45)
  have hS : ∀ w ∈ S, ‖w‖ ≤ s^45 := fun w hw => by
    have hh : ‖w‖ < s^45 := by simpa [S, Metric.mem_ball, dist_zero_right] using hw
    exact hh.le
  have hwide w (hw : w ∈ S) := (small_norm_lt_radius D hready (hS w hw)).le
  have hg w (hw : w ∈ S) :=
    hgauss D hready hl.2.1 hl.1 hl.2.2.1 hupper hspec e w (hwide w hw)
  have hcard : (Fintype.card (InputCoord D) : ℝ) ≤ H * s^80 :=
    (LiftChartBounds.aux_card_le n L hs').trans (mul_le_mul_of_nonneg_right
      (by dsimp [H]; linarith) (by positivity))
  have hWjet i w (hw : w ∈ S) z k (hk : k ≤ r) :
      LiftFlatScore.JetAt k (commonScore D e i) (w,z) (H*s^a*R₀^k) := by
    have hj := lower_jet (hscore D hready hl e (w,z) (hwide w hw) i) hk
    by_cases hk0 : k = 0
    · subst k
      refine ⟨hj.1, fun j hj0 => ?_⟩
      have hj' : j = 0 := Nat.eq_zero_of_le_zero hj0
      subst j
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
      exact (hvalue D ((le_max_left _ _).trans hb) hl e (w,z) (hS w hw) i).trans
        (mul_le_mul_of_nonneg_right hVH (by positivity))
    · refine hj.mono ?_
      calc
        _ ≤ R₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ R₀^k := by simpa only [pow_one] using
          pow_le_pow_right₀ hR₀ (Nat.one_le_iff_ne_zero.mpr hk0)
        _ ≤ H*s^a*R₀^k := le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hs'))
  have h := hrate s (Bs*D.strength^Es) R₀ S
    (commonCov D e) (commonMean D e)
    (fun w => Tools.gaussianSampleFactor c⁻¹ (commonCov D e w))
    (commonPerturbation D e) (commonSource D e α) hs' (by positivity) hR₀
    Metric.isOpen_ball hcard (fun w hw => (hg w hw).2.2)
    (fun w hw => (hg w hw).1.mono (mul_le_mul_of_nonneg_right hGH (by positivity)))
    (fun w hw => (hg w hw).2.1.mono (mul_le_mul_of_nonneg_right hGH (by positivity)))
    hWjet (fun w hw z k hk =>
      (lower_jet (hsource D hready hl e α (w,z) (hwide w hw)) hk).mono
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR₀)))
  have hlog : s^E ≤ D.strength := by
    simpa [s, Real.rpow_natCast] using hU D.strength ((le_max_right _ _).trans hb)
  have hfinal i q (hq : ‖q.1‖ < s^45) :
      LiftFlatScore.JetAt r (fun v => commonVelocity D e α v i) q
        (K*Bs*W^r*D.strength^(Es+Ew*r+1)) := by
    have hh := h i q (by simpa [S, Metric.mem_ball, dist_zero_right] using hq)
    rw [← hJ] at hh
    refine hh.mono ?_
    calc
      _ ≤ K*(Bs*D.strength^Es)*D.strength*R₀^r := by gcongr
      _ = _ := by dsimp [R₀]; simp only [mul_pow, pow_add, pow_mul, pow_one]; ring
  have hsm := velocity_smooth hn φ A F σpoly Bpoly d c C hc hcC Cjet D
    hready hl hupper hspec e α p (small_norm_lt_radius D hready hp)
  refine SpinAuxPotential.jet_pi (by positivity) fun i => ?_
  exact extend_jet_closed_ball r (fun v => commonVelocity D e α v i) p (s^45) _
    (by positivity) hp ((contDiffAt_pi.mp hsm i).of_le (by simp)) (hfinal i)

end

end SigmaModel.LiftUncutSmoothProof

