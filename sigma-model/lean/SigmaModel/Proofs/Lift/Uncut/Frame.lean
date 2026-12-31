module

public import SigmaModel.Proofs.Lift.Uncut.Velocity
public import SigmaModel.Proofs.Lift.VectorPatch.Frame
public import SigmaModel.Proofs.Lift.UncutEquivariance.Source

/-! Orthogonal transport of the finite inverse, L3881, L3950 and L4016. -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore LiftInverseSource
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

open Classical in
/-- The common velocity is the raw inverse expressed in its fixed pole frame. -/
theorem velocity_frame (D : LiftStepData n L) (e : Sph n)
    (V : Config (Coarse D) n) (w : OutputCoord D → ℝ)
    (α : LiftLabel (Coarse D) n) (z : InputCoord D → ℝ)
    (hV : D.chart.outputAt e w = V)
    (hanti : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n))
    (hP : (LiftUncut.cov D V).PosDef)
    (hW : HasPolynomialJets (D.chart.perturbation V))
    (hf : HasPolynomialJets (LiftUncut.source D V (Pi.single α 1))) :
    commonVelocity D e α (w,(D.chart.commonFrame e V)ᵀ *ᵥ z) =
      (D.chart.commonFrame e V)ᵀ *ᵥ LiftUncut.velocity D V (Pi.single α 1) z := by
  classical
  let R := D.chart.commonFrame e V
  let P := LiftUncut.cov D V
  let m := LiftUncut.mean D V
  let f := LiftUncut.source D V (Pi.single α 1)
  have hR : Rᵀ * R = 1 ∧ R * Rᵀ = 1 := by
    have hh := commonFrame_orthogonal D.chart e V hanti
    constructor
    · ext i j
      have he := congrArg (fun M : Matrix (InputCoord D) (InputCoord D) ℝ => M i j) hh.1
      by_cases h : i = j <;> simpa only [Matrix.one_apply, R, h, ite_true, ite_false] using he
    · ext i j
      have he := congrArg (fun M : Matrix (InputCoord D) (InputCoord D) ℝ => M i j) hh.2
      by_cases h : i = j <;> simpa only [Matrix.one_apply, R, h, ite_true, ite_false] using he
  have hcov : commonCov D e w = Rᵀ * P * R := by
    unfold commonCov commonPrecision
    rw [hV]
    exact covariance_conjugate (Real.log D.strength) D.upper (D.chart.precision V)
      R hR.1 hR.2
  have hm : commonMean D e w = Rᵀ *ᵥ m := by
    unfold commonMean commonLinear
    rw [hcov, hV]
    change -((Rᵀ * P * R) *ᵥ (Rᵀ *ᵥ D.chart.drift V)) = Rᵀ *ᵥ (-(P *ᵥ D.chart.drift V))
    rw [Matrix.mulVec_neg]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR.2, Matrix.mul_one]
  have hpert : (fun y => commonPerturbation D e (w,y)) = D.chart.perturbation V ∘
      (fun y => R *ᵥ y) := by
    funext y
    unfold commonPerturbation
    simp only [hV, R, Function.comp_apply]
  have hsrc : (fun y => commonSource D e α (w,y)) = f ∘ (fun y => R *ᵥ y) := by
    funext y
    unfold commonSource
    rw [hV]
    rfl
  have hh := (LiftInverseFrame.proof P Rᵀ m (D.chart.perturbation V) f (fun _ _ => 0)
    hP (by simpa using hR.1) (by simpa using hR.2) hW hf
    (fun _ => Bg.Homotopy.jets_const 0) D.order z).1
  unfold commonVelocity LiftUncut.velocity
  rw [hcov, hm, hpert, hsrc]
  simpa only [Matrix.transpose_transpose, R, P, m, f] using hh

theorem raw_polynomial_jets (D : LiftStepData n L) (hn : 3 ≤ n)
    (hready : ChartReady D) {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass}
    {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ}
    (hl : D.IsLocal φ A F σpoly Bpoly d Cjet) :
    ∀ V : Config (Coarse D) n, HasPolynomialJets (D.chart.perturbation V) ∧
      ∀ α : LiftLabel (Coarse D) n,
        HasPolynomialJets (LiftUncut.source D V (Pi.single α 1)) := by
  classical
  have hs := hready.hs
  have hb := hready.hb
  have hlog := hready.log_ge
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1 := by
    rw [← pow_mul, show 3 * 20 = (60 : ℕ) by decide]
    have ht := hready.scale_small
    have ht' : (8 * (n + 2 : ℝ))⁻¹ ≤ (16:ℝ)⁻¹ := by
      exact inv_anti₀ (by norm_num : (0:ℝ) < 16)
        (show (16:ℝ) ≤ 8*(n+2:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
    change spinNoise D.strength * Real.log D.strength^60 < _ at ht
    have hh := ht.trans_le ht'
    norm_num at hh
    linarith
  obtain ⟨f, hf, htrace⟩ := LiftUncut.joint_extension D hn hl.2.1 hl.2.2.1
    hl.2.2.2.2.1 hl.2.2.2.2.2.2.1 (by linarith) hb
  exact fun V => ⟨LiftUncut.perturbation_jets D.chart V hg hs hsmall f hf htrace,
    fun α => LiftUncut.source_jets D V (Pi.single α 1) hg hs hsmall f hf htrace⟩

theorem raw_cov_posDef (D : LiftStepData n L) (c C : ℝ) (hc : 0 < c)
    (hcC : c ≤ C) (hupper : D.upper = C)
    (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) :
    ∀ V, (LiftUncut.cov D V).PosDef := by
  intro V
  have h := covariance_spectrum hc hcC _ (hspec V) (Real.log D.strength)
  have h' : MatrixInSpectralInterval C⁻¹ c⁻¹ (LiftUncut.cov D V) := by
    change MatrixInSpectralInterval _ _ (liftGaussianCov _ D.upper _)
    rw [hupper]
    exact h
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨h'.1, fun v hv => ?_⟩
  simp only [star_trivial]
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (hc.trans_le hcC))
    (Finset.sum_pos' (fun _ _ => sq_nonneg _) (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩))) (h'.2 v).1

end

end SigmaModel.LiftUncutSmoothProof

