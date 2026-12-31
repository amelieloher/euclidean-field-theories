module

public import SigmaModel.Proofs.Lift.Uncut.Frame
public import SigmaModel.Proofs.Lift.Uncut.ScoreJets
public import SigmaModel.Proofs.Lift.Uncut.Readback
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Tools.Jet.Conversions

/-! Fixed-output bounds for the vector inverse of L4463–L4472 and L4563. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinLocalResidual

open Bg LiftFlatScore LiftUncutSmoothProof LiftInverseSource LiftFlatProof LiftFlat

noncomputable section

private theorem frame_bound {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n))
    (z : X × Fin n → ℝ) :
    ‖D.commonFrame e V *ᵥ z‖ ≤ (n + 1 : ℝ) * ‖z‖ ∧
      ‖(D.commonFrame e V)ᵀ *ᵥ z‖ ≤ (n + 1 : ℝ) * ‖z‖ := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      _ ≤ ‖coordinatesAt (D.commonFrame e V *ᵥ z) i.1‖ := PiLp.norm_apply_le _ _
      _ = ‖coordinatesAt z i.1‖ := by
        rw [coordinatesAt_frame, (ShortestRotation.proof n e _ (h i.1)).1]
      _ ≤ _ := norm_coordinatesAt_le _ _
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      _ ≤ ‖coordinatesAt ((D.commonFrame e V)ᵀ *ᵥ z) i.1‖ := PiLp.norm_apply_le _ _
      _ = ‖coordinatesAt z i.1‖ := by
        rw [LiftVelocity.coordinatesAt_frame_transpose,
          (ShortestRotation.proof n (V (D.parent i.1)) e (by
            rw [real_inner_comm]; exact h i.1)).1]
      _ ≤ _ := norm_coordinatesAt_le _ _

private theorem coordDeriv_jet {I : Type} [Fintype I] [DecidableEq I]
    {f : (I → ℝ) → ℝ} {z : I → ℝ} {r : ℕ} {B : ℝ}
    (h : LiftFlatScore.JetAt (r+1) f z B) (i : I) : LiftFlatScore.JetAt r (coordDeriv i f) z B := by
  let v := (Pi.single i 1 : I → ℝ)
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have hv : ‖v‖ ≤ 1 := by simp [v, Pi.norm_single]
  have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    exact (L.le_opNorm v).trans (by
      simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  have hd : LiftFlatScore.JetAt r (fderiv ℝ f) z B :=
    ⟨ContDiffAt.fderiv_right_succ (by exact_mod_cast h.smooth), fun j hj => by
      rw [norm_iteratedFDeriv_fderiv]
      exact h.norm_le (j+1) (by omega)⟩
  exact ((hd.map A).mono (mul_le_of_le_one_left h.nonneg hA))

variable {n L : ℕ} [NeZero L]

private theorem raw_score_jet (D : LiftStepData n L) (e : Sph n)
    (V : Config (Coarse D) n) (w : OutputCoord D → ℝ)
    (hV : D.chart.outputAt e w = V)
    (hanti : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n))
    (z : InputCoord D → ℝ) (i : InputCoord D) (B : ℝ)
    (h : LiftFlatScore.JetAt 2 (commonPerturbation D e)
      (w, (D.chart.commonFrame e V)ᵀ *ᵥ z) B) :
    LiftFlatScore.JetAt 1 (coordDeriv i (D.chart.perturbation V)) z (B * (n+1:ℝ)^2) := by
  let R := (D.chart.commonFrame e V)ᵀ.mulVecLin.toContinuousLinearMap
  let T := (ContinuousLinearMap.inr ℝ (OutputCoord D → ℝ) (InputCoord D → ℝ)).comp R
  have hT : ‖T‖ ≤ (n+1:ℝ) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
    change max ‖(0 : OutputCoord D → ℝ)‖ ‖_‖ ≤ _
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact (frame_bound D.chart e V hanti u).2
  have hpoint (u : InputCoord D → ℝ) :
      (w,0) + T u = (w, (D.chart.commonFrame e V)ᵀ *ᵥ u) := by
    change (w + 0, 0 + (D.chart.commonFrame e V)ᵀ *ᵥ u) = _
    rw [add_zero, zero_add]
  have hh : LiftFlatScore.JetAt 2 (commonPerturbation D e) ((w,0) + T z) B := by
    rw [hpoint]
    exact h
  have ht := hh.affine T (w,0)
  have he (u : InputCoord D → ℝ) :
      D.chart.perturbation V u = commonPerturbation D e ((w,0) + T u) := by
    rw [hpoint]
    change D.chart.perturbation V u =
      D.chart.perturbation (D.chart.outputAt e w)
        (D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ
          ((D.chart.commonFrame e V)ᵀ *ᵥ u))
    rw [hV, LiftVelocity.frame_mul_transpose D.chart e V hanti]
  have hj : LiftFlatScore.JetAt 2 (D.chart.perturbation V) z (B * (n+1:ℝ)^2) :=
    (ht.congr (Filter.Eventually.of_forall he)).mono
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg T |>.trans (le_max_right 1 _))
        (max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hT) 2) h.nonneg)
  exact coordDeriv_jet hj i

/-- The score with the output frozen has uniform polynomial jets on the whole
input coordinate space. This uses the clipped action rather than the open graph. -/
theorem raw_score_bounds (n L : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ) :
    ∃ K : ℝ, ∃ E : ℕ, 0 < K ∧ ∀ (D : LiftStepData n L),
      ChartReady D → D.IsLocal φ A F σpoly Bpoly d Cjet →
      ∀ (e : Sph n) V, D.chart.IsCoherent e V →
      ∀ z i, LiftFlatScore.JetAt 1 (coordDeriv i (D.chart.perturbation V)) z
        (K * D.strength ^ E) := by
  obtain ⟨E, h⟩ := commonPerturbation_jets n L 2 hn φ A F σpoly Bpoly d
  obtain ⟨K, hK, hj⟩ := h Cjet
  refine ⟨K*(n+1:ℝ)^2, E, by positivity, ?_⟩
  intro D hr hl e V hcoh z i
  let p : Config (JointSite D) n := Sum.elim (fun _ => e) V
  let w := ambientOutput D e (ambientConfig p)
  have hp : p ∘ Sum.inr = V := rfl
  have hV := output_readback D e p (noise_pos hr).ne' (fun j => (hcoh j).1)
  rw [hp] at hV
  have hw := output_norm D e p hr (by rwa [hp])
  have hanti x := lt_trans (by norm_num : (-1:ℝ) < 0) (hcoh (D.chart.parent x)).1
  have hjet := hj D hr hl e (w, (D.chart.commonFrame e V)ᵀ *ᵥ z)
    (hw.trans (pow_le_pow_right₀ hr.hs (by decide : 45 ≤ 60)))
  refine (raw_score_jet D e V w hV hanti z i _ hjet).mono ?_
  ring_nf
  exact le_rfl

private theorem raw_mean_eq (D : LiftStepData n L) (e : Sph n)
    (V : Config (Coarse D) n) (w : OutputCoord D → ℝ)
    (hV : D.chart.outputAt e w = V)
    (hanti : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n)) :
    D.chart.commonFrame e V *ᵥ commonMean D e w =
      liftGaussianMean (liftGaussianCov (Real.log D.strength) D.upper
        (D.chart.precision V)) (D.chart.drift V) := by
  classical
  let R := D.chart.commonFrame e V
  have horth : Rᵀ * R = 1 ∧ R * Rᵀ = 1 := by
    have hh := commonFrame_orthogonal D.chart e V hanti
    constructor
    · ext i j
      have he := congrArg (fun M : Matrix (InputCoord D) (InputCoord D) ℝ => M i j) hh.1
      by_cases h : i = j <;> simpa only [Matrix.one_apply, R, h, ite_true, ite_false] using he
    · ext i j
      have he := congrArg (fun M : Matrix (InputCoord D) (InputCoord D) ℝ => M i j) hh.2
      by_cases h : i = j <;> simpa only [Matrix.one_apply, R, h, ite_true, ite_false] using he
  have hcov : commonCov D e w =
      Rᵀ * liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V) * R := by
    unfold commonCov commonPrecision
    rw [hV]
    exact covariance_conjugate _ _ _ _ horth.1 horth.2
  have hlin : commonLinear D e w = Rᵀ *ᵥ D.chart.drift V := by
    unfold commonLinear
    rw [hV]
  unfold commonMean liftGaussianMean
  rw [hcov, hlin, Matrix.mulVec_neg]
  change -(R *ᵥ ((Rᵀ * _ * R) *ᵥ (Rᵀ *ᵥ _))) = _
  simp only [Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc, horth.2, Matrix.mul_one]
  rw [← Matrix.mul_assoc, horth.2, Matrix.one_mul]

theorem raw_mean_bounds (n L : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K : ℝ, ∃ M : ℕ, 1 ≤ K ∧ ∀ (D : LiftStepData n L),
      ChartReady D → D.grid.IsRegular A → D.grid = ordinaryGrid φ L → IsForm F D.form →
      D.upper = C → (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e V, D.chart.IsCoherent e V →
        ‖liftGaussianMean (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V))
          (D.chart.drift V)‖ ≤ K * Real.log D.strength ^ M := by
  obtain ⟨K, M, hK, hgauss⟩ := gaussian_data_jets n L 0 hn φ A F c C hc hcC
  refine ⟨(n+1:ℝ)*K, M, by nlinarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  intro D hr hg hgrid hform hupper hspec e V hcoh
  let p : Config (JointSite D) n := Sum.elim (fun _ => e) V
  let w := ambientOutput D e (ambientConfig p)
  have hp : p ∘ Sum.inr = V := rfl
  have hV := output_readback D e p (noise_pos hr).ne' (fun j => (hcoh j).1)
  rw [hp] at hV
  have hw := output_norm D e p hr (by rwa [hp])
  have hanti x := lt_trans (by norm_num : (-1:ℝ) < 0) (hcoh (D.chart.parent x)).1
  have hmean := (hgauss D hr hg hgrid hform hupper hspec e w
    (hw.trans (pow_le_pow_right₀ hr.hs (by decide : 45 ≤ 60)))).1.norm_le 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at hmean
  rw [← raw_mean_eq D e V w hV hanti]
  exact (frame_bound D.chart e V hanti _).1.trans
    ((mul_le_mul_of_nonneg_left hmean (by positivity)).trans_eq (by ring))

end
end SigmaModel.PinLocalResidual

