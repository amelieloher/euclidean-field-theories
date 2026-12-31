module

public import SigmaModel.Proofs.Exp.TransferBound.StepChart
public import SigmaModel.Proofs.Exp.WeightLaw.UniformLawMean

/-! Common bounds for the rotation of the spin and inverse frame (L7087–7092). -/

public section

namespace SigmaModel.WeightLaw

open DensityTransferBound GaussianCoordinates Filter
local notation "PointJet" => LiftFlatScore.JetAt
open scoped Topology

/-- A uniform jet budget for finitely many bounded directions, including the inverse frame. -/
theorem rotation_bounds (n : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ {G : Type} {j : ℕ} (A : Fin j → G → Skew n)
      (u : ℝ) (_hu : 0 ≤ u) (_hju : (j:ℝ)*u ≤ R)
      (_hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u*‖v‖)
      (V : Config G n),
      (∀ y, PointJet 8 (fun z => (rotateSpins A z V y : Amb n)) 0 J) ∧
      (∀ y, PointJet 8
        (fun z => (frameRotation A z y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        0 J) := by
  obtain ⟨C,hC,hf⟩ := frameRotation_derivative n 8
  obtain ⟨D,hD,hi⟩ := inverseFrame_derivative n 8
  let J := max D C * R^8
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le (hD.trans (le_max_left _ _))
    (one_le_pow₀ hR)
  refine ⟨J,hJ,?_⟩
  intro G j A u hu hju hA V
  constructor
  · intro y
    simp only [← frameRotation_spin]
    refine ⟨(frameRotation_smooth A y (V y : Amb n)).contDiffAt,fun k hk => ?_⟩
    have hh := hf A y (V y : Amb n) u hu (fun i v => hA i y v) k hk
    have hv : ‖(V y : Amb n)‖ = 1 := by simp
    rw [hv,mul_one] at hh
    exact hh.trans (mul_le_mul (le_max_right _ _)
      ((pow_le_pow_left₀ (by positivity) hju _).trans (pow_le_pow_right₀ hR hk))
      (by positivity) (hC.le.trans (le_max_right _ _)))
  · intro y
    obtain ⟨hs,hb⟩ := hi A y u hu (fun i v => hA i y v)
    exact ⟨hs.contDiffAt, fun k hk => (hb k hk).trans (mul_le_mul (le_max_left _ _)
      ((pow_le_pow_left₀ (by positivity) hju _).trans (pow_le_pow_right₀ hR hk))
      (by positivity) ((zero_le_one.trans hD).trans (le_max_left _ _)))⟩

/-- Frames start within the common chart, independently of the rotation directions. -/
theorem step_frames_near {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (I₀ I : Finset G)
    (V : Config G' n) (A : Fin j → G' → Skew n) :
    ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ i ∈ heldSites I₀ I,
      ‖stepFrames X I A z i (stepPoles X I V i : Amb n)-stepPoles X I V i‖ < 1/8 := by
  have h (i : I) : ContinuousAt (fun z => ‖stepFrames X I A z i
      (stepPoles X I V i : Amb n)-stepPoles X I V i‖) 0 :=
    ((frameRotation_smooth A (X.T.blockOf X.g X.T' i)
      (stepPoles X I V i : Amb n) (r := 1)).continuous.continuousAt.sub
      continuousAt_const).norm
  have he (i : I) : ∀ᶠ z in nhds (0 : Fin j → ℝ),
      ‖stepFrames X I A z i (stepPoles X I V i : Amb n)-stepPoles X I V i‖ < 1/8 :=
    (h i).eventually_lt continuousAt_const (by simp [stepFrames_zero])
  filter_upwards [Filter.eventually_all.mpr he] with z hz i _
  exact hz i

end SigmaModel.WeightLaw
