module

public import SigmaModel.Proofs.Lift.InverseSource.FrameInverse
public import SigmaModel.Proofs.Lift.InverseSource.AngleBounds
public import SigmaModel.Proofs.Lift.InverseSource.Closure

/-! L3967–L3979. Common-frame Gaussian data on the coherent output strip
provide the hypotheses of the scalar angle iteration bounds. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Tools Set Metric MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- The coherent output strip is the closed sup-norm ball of radius s^45. -/
@[expose] def outputBox (D : LiftStepData n L) : Set (D.OutputCoord → ℝ) :=
  closedBall 0 (Real.log D.strength ^ 45)

theorem outputBox_mem (D : LiftStepData n L) (w : D.OutputCoord → ℝ) :
    w ∈ outputBox D ↔ ‖w‖ ≤ Real.log D.strength ^ 45 :=
  mem_closedBall_zero_iff

theorem outputBox_interior_nonempty (D : LiftStepData n L) (hs : 0 < Real.log D.strength) :
    (interior (outputBox D)).Nonempty := by
  refine ⟨0, interior_mono ball_subset_closedBall ?_⟩
  rw [isOpen_ball.interior_eq]
  exact mem_ball_self (pow_pos hs _)

/-- All smooth parameter bounds required for one common-frame Gaussian. -/
structure CommonGaussianBudget (D : LiftStepData n L) (e : Sph n)
    (c C A : ℝ) (d : ℕ) : Prop where
  card : (Fintype.card D.InputCoord : ℝ) ≤ A * Real.log D.strength ^ 80
  small : |spinNoise D.strength| * (n : ℝ) * (Real.log D.strength ^ 45 + 2) < 1
  precise : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V)
  jets : ∀ w ∈ outputBox D,
    let s := Real.log D.strength
    let P := commonCovariance D e C
    let P₀ := flatCovariance D e C
    let m := commonMean D e C
    let m₀ := flatMean D e C
    let R := fun w => gaussianSampleFactor c⁻¹ (P w)
    MatrixInSpectralInterval C⁻¹ c⁻¹ (P w) ∧ MatrixInSpectralInterval C⁻¹ c⁻¹ P₀ ∧
    ‖m w‖ ≤ A * s ^ 45 ∧
    JetAt 2 P w (A * s ^ d) ∧ JetAt 2 (fun _ => P₀) w (A * s ^ d) ∧
    JetAt 2 (fun y => P y - P₀) w (D.strength⁻¹ * A * s ^ d) ∧
    JetAt 2 m w (A * s ^ d) ∧ JetAt 2 m₀ w (A * s ^ d) ∧
    JetAt 2 (fun y => m y - m₀ y) w (D.strength⁻¹ * A * s ^ d) ∧
    JetAt 2 R w (A * s ^ d)

theorem CommonGaussianBudget.posDef {D : LiftStepData n L} {e : Sph n}
    {c C A : ℝ} {d : ℕ} (h : CommonGaussianBudget D e c C A d)
    (hc : 0 < c) (hcC : c ≤ C) {w : D.OutputCoord → ℝ} (hw : w ∈ outputBox D) :
    (commonCovariance D e C w).PosDef := by
  have hdom := outputDomain_of_norm D.chart e
    ((outputBox_mem D w).mp hw |>.trans (by linarith)) h.small
  exact (LiftGaussian.proof c C hc hcC (commonPrecision D.chart e w)
    (Real.log D.strength) (commonPrecision_spectrum D.chart e h.precise hdom)).1

theorem CommonGaussianBudget.law {D : LiftStepData n L} {e : Sph n}
    {c C A : ℝ} {d : ℕ} (h : CommonGaussianBudget D e c C A d)
    (hc : 0 < c) (hcC : c ≤ C) [Nonempty D.InputCoord] {w : D.OutputCoord → ℝ}
    (hw : w ∈ outputBox D) :
    (stdGaussian (EuclideanSpace ℝ D.InputCoord)).map
      (gaussianSampleFactor c⁻¹ (commonCovariance D e C w)) =
        gaussianCoords 0 (commonCovariance D e C w) :=
  gaussianSampleFactor_law (inv_pos.mpr (hc.trans_le hcC)) (inv_anti₀ hc hcC)
    (h.jets w hw).1

/-- The global small score bounds apply to the entire interior output strip. -/
theorem common_angle_bounds (c C A : ℝ) (d : ℕ)
    (hc : 0 < c) (hcC : c ≤ C) (hA : 1 ≤ A) :
    ∃ K : ℝ, ∃ e₀ : ℕ, 0 < K ∧
      ∀ (D : LiftStepData n L) (e : Sph n) [Nonempty D.InputCoord],
      1 ≤ Real.log D.strength → A ≤ Real.log D.strength →
      CommonGaussianBudget D e c C A d →
      ∀ H : ℝ, 0 ≤ H →
      (∀ i, LiftJetLe 2 (outputBox D ×ˢ Set.univ) H
        (fun p => coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2)) →
      let s := Real.log D.strength
      let P := commonCovariance D e C
      let m := commonMean D e C
      AngleIterationBounds 2 3 (interior (outputBox D))
        (fun f p i => gaussianG0 (P p.1) (m p.1) (fun z => f (p.1,z)) p.2 i)
        (fun p i => coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2)
        (K * s ^ e₀) H (Real.exp (-(s ^ 55) ^ 2 / (4 * c⁻¹))) (3 * s ^ 55) (s ^ 58) := by
  let M := max d 58
  obtain ⟨K, e₀, hK, hangle⟩ := angle_iteration_bounds A c⁻¹ 80 M 2 3 hA (inv_pos.mpr hc)
  refine ⟨K, e₀, hK, ?_⟩
  intro D e _ hs hsA hdata H hH hscore s P m
  let R := fun w => gaussianSampleFactor c⁻¹ (P w)
  let S := interior (outputBox D)
  have hM : A * s ^ d ≤ A * s ^ M := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_left _ _))
      (zero_le_one.trans hA)
  have hrad : s ^ 58 ≤ A * s ^ M :=
    (pow_le_pow_right₀ hs (le_max_right _ _)).trans
      (le_mul_of_one_le_left (by positivity) hA)
  have hw (w : D.OutputCoord → ℝ) (hw : w ∈ S) :
      ‖w‖ ≤ s ^ 45 := (outputBox_mem D w).mp (interior_subset hw)
  refine hangle s (s ^ 55) (s ^ 58) H S P m R
    (fun p i => coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2) hs (by positivity) hH
    isOpen_interior hdata.card hrad (fun w hw' =>
      (hw w hw').trans ((pow_le_pow_right₀ hs (by decide : 45 ≤ 58)).trans hrad))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw'
    have hj := (hdata.jets w (interior_subset hw')).1
    have hnorm := spectral_entry_norm (inv_pos.mpr (hc.trans_le hcC)) (inv_anti₀ hc hcC)
      (P w) hj
    refine ⟨(hdata.posDef hc hcC (interior_subset hw')).posSemidef, fun i => ?_⟩
    exact (le_abs_self _).trans ((norm_le_pi_norm (P w i) i).trans
      ((norm_le_pi_norm (P w) i).trans hnorm))
  · intro w hw'
    calc
      ‖m w‖ ≤ A * s ^ 45 := (hdata.jets w (interior_subset hw')).2.2.1
      _ ≤ s * s ^ 45 := mul_le_mul_of_nonneg_right hsA (by positivity)
      _ ≤ s ^ 55 := by rw [← pow_succ']; exact pow_le_pow_right₀ hs (by decide)
  · exact fun w hw' => hdata.law hc hcC (interior_subset hw')
  · exact fun w hw' => ((hdata.jets w (interior_subset hw')).2.2.2.2.2.2.1).mono hM
  · exact fun w hw' => ((hdata.jets w (interior_subset hw')).2.2.2.2.2.2.2.2.2).mono hM
  · intro p hp i
    have hmem : p ∈ interior (outputBox D ×ˢ (Set.univ : Set (D.InputCoord → ℝ))) := by
      rw [interior_prod_eq, interior_univ]
      exact ⟨hp, mem_univ _⟩
    exact ⟨((hscore i).1 p (interior_subset hmem)).contDiffAt
      (mem_interior_iff_mem_nhds.mp hmem), fun j hj => (hscore i).2 j hj p
      (interior_subset hmem)⟩

end

end SigmaModel.LiftInverseSource
