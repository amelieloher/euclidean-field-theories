module

public import SigmaModel.Proofs.Lift.InverseSource.Compare
public import SigmaModel.Proofs.Lift.InverseSource.EvalCommon

/-! L4038–L4042. For a uniformly weighted cubic source, the finite
covariance and flat mean comparison retains the inverse-strength factor. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section

variable {n L : ℕ} [NeZero L]

private theorem flatMean_smooth (D : LiftStepData n L) (e : Sph n) (C : ℝ) :
    ContDiff ℝ (⊤ : ENat) (flatMean D e C) := by
  let M : Matrix D.InputCoord D.OutputCoord ℝ :=
    flatMeanMatrix D.chart e (flatCovariance D e C) D.fullKinetic
  have he : flatMean D e C = fun w => M *ᵥ w := by
    funext w
    exact (flatMeanMatrix_mulVec D.chart e (flatCovariance D e C) D.fullKinetic w).symm
  rw [he]
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ (⊤ : ENat) (fun w : D.OutputCoord → ℝ => ∑ j, M i j * w j)
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)

/-- Quantitative comparison of the common and flat Gaussian operators on a
degree-three polynomial. All constants depend only on the structural bounds. -/
theorem common_polynomial_compare (c C A B : ℝ) (d : ℕ)
    (hc : 0 < c) (hcC : c ≤ C) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ K : ℝ, ∃ e₀ : ℕ, 0 < K ∧
    ∀ (D : LiftStepData n L) (e : Sph n) (s : ℝ), s = Real.log D.strength → 1 < s →
      0 ≤ D.strength⁻¹ →
      (Fintype.card D.InputCoord : ℝ) ≤ A * s ^ 80 →
      |spinNoise D.strength| * (n : ℝ) * (s ^ 45 + 2) < 1 →
      (∀ w : D.OutputCoord → ℝ, ‖w‖ ≤ s ^ 45 →
        MatrixInSpectralInterval C⁻¹ c⁻¹ (commonCovariance D e C w) ∧
        MatrixInSpectralInterval C⁻¹ c⁻¹ (flatCovariance D e C) ∧
        JetAt 2 (commonCovariance D e C) w (A * s ^ d) ∧
        JetAt 2 (fun _ => flatCovariance D e C) w (A * s ^ d) ∧
        JetAt 2 (fun y => commonCovariance D e C y - flatCovariance D e C) w
          (D.strength⁻¹ * A * s ^ d) ∧
        JetAt 2 (commonMean D e C) w (A * s ^ d) ∧
        JetAt 2 (flatMean D e C) w (A * s ^ d) ∧
        JetAt 2 (fun y => commonMean D e C y - flatMean D e C y) w
          (D.strength⁻¹ * A * s ^ d)) →
      ∀ (f : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ),
        f.totalDegree ≤ 3 → liftPolyNorm (fun _ => 1) f ≤ B →
        ∀ i, LiftJetLe 2 (D.commonBox 55) (K * D.strength⁻¹ * s ^ e₀)
          (fun p => gaussianG0 (commonCovariance D e C p.1) (commonMean D e C p.1)
            (fun z => D.evalCommon f (p.1,z)) p.2 i -
            gaussianG0 (flatCovariance D e C) (flatMean D e C p.1)
              (fun z => D.evalCommon f (p.1,z)) p.2 i) := by
  let M := A + 3 ^ (3 : ℕ) * 2 ^ (9 : ℕ) * B
  let t := max d 135
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨K, e₀, hK, h⟩ := local_gaussian_compare C⁻¹ c⁻¹ M 80 t
    (inv_pos.mpr (hc.trans_le hcC)) (inv_anti₀ hc hcC) hM
  refine ⟨K, e₀, hK, ?_⟩
  intro D e s hslog hs hη hcard hsmall hdata f hdeg hf i
  let P := commonCovariance D e C
  let P₀ := fun _ : D.OutputCoord → ℝ => flatCovariance D e C
  let m := commonMean D e C
  let m₀ := flatMean D e C
  let F := D.evalCommon f
  have hA' : A ≤ M := by dsimp [M]; linarith [show 0 ≤ 3 ^ (3 : ℕ) * 2 ^ (9 : ℕ) * B by positivity]
  have hscale : A * s ^ d ≤ M * s ^ t :=
    mul_le_mul hA' (pow_le_pow_right₀ hs.le (le_max_left _ _)) (by positivity) hM.le
  have hscale' : 3 ^ (3 : ℕ) * 2 ^ (9 : ℕ) * B * s ^ 135 ≤ M * s ^ t := by
    apply mul_le_mul
    · dsimp [M]
      linarith
    · exact pow_le_pow_right₀ hs.le (le_max_right _ _)
    · positivity
    · exact hM.le
  have hcard' : (Fintype.card D.InputCoord : ℝ) ≤ M * s ^ 80 :=
    hcard.trans (mul_le_mul_of_nonneg_right hA' (by positivity))
  have hr : s ^ (45 : ℝ) = s ^ (45 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast s 45
  have hh := h s D.strength⁻¹ hs hη hcard' P P₀ m m₀ F
    (fun w hw => by
      change ‖w‖ ≤ s ^ (45 : ℝ) at hw
      rw [hr] at hw
      exact ⟨(hdata w hw).1, (hdata w hw).2.1⟩) ?_ ?_
    (jointPolynomial_smooth f) ?_ i
  · simpa only [LiftStepData.commonBox, ← hslog, Set.mem_ofPred_eq, hr] using hh
  · intro w hw
    rw [hr] at hw
    obtain ⟨hP, hm⟩ := common_gaussian_smooth D e C
      (outputDomain_of_norm D.chart e hw hsmall)
    exact ⟨hP, contDiffAt_const, hm, (flatMean_smooth D e C).contDiffAt⟩
  · intro w hw
    change ‖w‖ ≤ s ^ (45 : ℝ) at hw
    rw [hr] at hw
    obtain ⟨_, _, hp, hp₀, hdP, hm, hm₀, hdm⟩ := hdata w hw
    have hd := mul_le_mul_of_nonneg_left hscale hη
    refine ⟨hp.mono hscale, hp₀.mono hscale, hm.mono hscale, hm₀.mono hscale, ?_, ?_⟩
    · exact hdP.mono (by simpa only [mul_assoc] using hd)
    · exact hdm.mono (by simpa only [mul_assoc] using hd)
  · intro k hk w hw z
    change ‖w‖ ≤ s ^ (45 : ℝ) at hw
    rw [hr] at hw
    have hj := jointPolynomial_jet f hdeg 3 (fun _ => 1) (fun _ => le_rfl) hf hs.le
      (w,z) hw
    change ‖iteratedFDeriv ℝ k (fun p : D.CommonCoords => f.eval (Sum.elim p.2 p.1))
      (w,z)‖ ≤ _
    refine (hj.norm_le k hk).trans ?_
    calc
      _ ≤ M * s ^ t * (1 + ‖z‖) ^ 3 := by
        simpa using mul_le_mul_of_nonneg_right hscale'
          (by positivity : 0 ≤ (1 + ‖z‖) ^ (3 : ℕ))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg z])
          (le_trans (by decide : 3 ≤ 135) (le_max_right _ _))) (by positivity)

end

end SigmaModel.LiftInverseSource

