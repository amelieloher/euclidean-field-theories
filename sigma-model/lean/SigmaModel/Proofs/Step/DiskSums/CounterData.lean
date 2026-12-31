module

public import SigmaModel.Proofs.Step.DiskSums.AnalyticSeries
public import SigmaModel.Proofs.Step.DiskSums.Interpolation
public import SigmaModel.Proofs.Exp.CentreMean.Jets
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

public section

/-! The counterterm jet series on a tested folded graph (L7012–L7019, L7030). -/


namespace SigmaModel.DiskSums

open Classical LocSiteSums

variable {n r : ℕ} {X : StepData} {D : ℂ → BulkPart ℂ n} {U : Set ℂ}
    {e v : Amb n} (hf : IsFrame e v)

/-- Common inputs to the disk extraction and differentiated counterterm series. -/
structure RawDisk (X : StepData) (D : ℂ → BulkPart ℂ n)
    {e v : Amb n} (hf : IsFrame e v) (r : ℕ) (U : Set ℂ) : Prop where
  open_set : IsOpen U
  order : 2 ≤ r ∧ r ≤ 8
  threshold : 0 < X.u'
  strength : 1 ≤ X.b
  regular : ∀ z ∈ U, (X.onPlane (D z)).smoothOut.IsRegular
    Periods.plane r X.M' X.u' 0 (X.eps ^ (1 / 4 : ℝ))
  jets : DiskSmoothJets Periods.plane X.u' r U (fun z => (X.onPlane (D z)).smoothOut)
  guard : ∀ z ∈ U, (X.restoration (D z) hf).RawTestsSummable ∧
    ‖(X.restoration (D z) hf).strength - (X.b : ℂ)‖ ≤ X.b / 4

namespace RawDisk

variable {hf : IsFrame e v}

theorem strength_ne_zero (H : RawDisk X D hf r U) {z : ℂ} (hz : z ∈ U) :
    (X.restoration (D z) hf).strength ≠ 0 := by
  intro hzero
  have hh := (H.guard z hz).2
  rw [hzero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [H.strength] : 0 ≤ X.b)] at hh
  linarith [H.strength]

theorem shift_holo (H : RawDisk X D hf r U) :
    DifferentiableOn ℂ (fun z => (X.restoration (D z) hf).shift) U := by
  apply DiskHolomorphic.shift_holo hf
  · intro Y P E μ
    exact (raw_test_holo hf H.order.1 H.threshold H.jets H.regular Y (P, E)).2 μ
  · intro a ha
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp H.open_set a ha
    have hC : Metric.closedBall a (d / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    have hmaj := (raw_test_majorants hf H.order.1 H.threshold H.jets H.regular
      (by linarith : 0 < d / 2) hC).2 0 0
    exact ⟨d / 2 / 2, by positivity,
      (Metric.ball_subset_ball (by linarith : d / 2 / 2 ≤ d / 2)).trans
        (Metric.ball_subset_closedBall.trans hC), hmaj⟩

theorem strength_holo (H : RawDisk X D hf r U) :
    DifferentiableOn ℂ (fun z => (X.restoration (D z) hf).strength) U := by
  change DifferentiableOn ℂ (fun z => (X.b : ℂ) + (X.restoration (D z) hf).shift) U
  exact (differentiableOn_const (X.b : ℂ)).add H.shift_holo

end RawDisk

/-- The fixed kinetic and polynomial families have tested budgets at the interpolation nodes. -/
structure ModelDisk (X : StepData) (R : Restoration ℂ n) : Prop where
  energy_local : R.energyRaw.IsLocal Periods.plane 8 X.u'
  energy_budget : ∃ N, R.energyRaw.NormLe Periods.plane 8 X.M' X.u' 0 N
  energy_slope : ∀ Y μ, Summable fun p : Key => ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖
  poly_budget : ∀ i : Fin 3, (R.polyRaw (strengthNode X.b i)).IsLocal Periods.plane 8 X.u' ∧
    ∃ N, (R.polyRaw (strengthNode X.b i)).NormLe Periods.plane 8 X.M' X.u' 0 N

/-- The three-spin argument of Count/TransferSmooth/BasisJets.lean, applied before folding. -/
theorem axis_smooth (μ : Fin 2) (Y : Lattice) {j : ℕ}
    (A : Fin j → Lattice → Skew n) (V : Config Lattice n) :
    ContDiffAt ℝ j (fun t => (axisSquare μ Y (rotateSpins A t V) : ℂ)) 0 := by
  let f (x : Lattice) (t : Fin j → ℝ) : Amb n := rotateSpins A t V x
  have hf (x : Lattice) : ContDiff ℝ j (f x) :=
    (ExpCentreMean.rotatedSpin_smooth A V x).of_le (by simp)
  have ht (x : Lattice) : ContDiff ℝ j (fun t => tang (f Y t) (f x t)) := by
    unfold tang
    exact (hf x).sub (((hf Y).inner ℝ (hf x)).smul (hf Y))
  have hn : toLattice (-step 0 0 μ) = -unitStep μ := by
    fin_cases μ <;> ext k <;> fin_cases k <;> decide
  have he (t : Fin j → ℝ) : (axisSquare μ Y (rotateSpins A t V) : ℂ) =
      ((‖tang (f Y t) (f (Y + unitStep μ) t)‖ ^ 2 +
        ‖tang (f Y t) (f (Y - unitStep μ) t)‖ ^ 2) / 4 : ℝ) := by
    simp [axisSquare, tangAt, f, Periods.extend, Periods.plane,
      toLattice_toPlane, toLattice_add, toLattice_step, sub_eq_add_neg, hn]
  simp_rw [he]
  apply ContDiff.contDiffAt
  exact Complex.ofRealCLM.contDiff.comp
    ((((ht _).norm_sq ℝ).add ((ht _).norm_sq ℝ)).div_const 4)

private theorem series_algebra (v shift energy : ℂ) (a d s : Fin 2 → ℂ)
    (w p : Fin 3 → ℂ) :
    v + (∑ μ, s μ * a μ) + (shift * (energy - ∑ μ, d μ * s μ) + ∑ i, w i * p i) =
      (((((v * 1 + (a 0 * s 0 + shift * (-d 0 * s 0))) +
        (a 1 * s 1 + shift * (-d 1 * s 1))) + shift * energy) +
        w 0 * p 0) + w 1 * p 1) + w 2 * p 2 := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  ring

theorem counter_interpolated (R : Restoration ℂ n) (F : TermFamily ℂ n Lattice)
    (b : ℝ) (hb : b ≠ 0) (hB : ({R with raw := F}).strength ≠ 0)
    (o : Lattice) (p : Key) (V : Config Lattice n) :
    let S := {R with raw := F}
    S.counter o p.1 p.2 V =
      (((((S.testValue (S.raw o p.1 p.2) * 1 +
        (S.testSlope 0 o (S.raw o p.1 p.2) * (axisSquare 0 o V : ℂ) +
          S.shift * (-R.testSlope 0 o (R.energyRaw o p.1 p.2) * (axisSquare 0 o V : ℂ)))) +
        (S.testSlope 1 o (S.raw o p.1 p.2) * (axisSquare 1 o V : ℂ) +
          S.shift * (-R.testSlope 1 o (R.energyRaw o p.1 p.2) * (axisSquare 1 o V : ℂ)))) +
        S.shift * R.energyRaw o p.1 p.2 V) +
        strengthWeight b S.strength 0 * R.polyRaw (strengthNode b 0) o p.1 p.2 V) +
        strengthWeight b S.strength 1 * R.polyRaw (strengthNode b 1) o p.1 p.2 V) +
        strengthWeight b S.strength 2 * R.polyRaw (strengthNode b 2) o p.1 p.2 V := by
  dsimp only
  rw [counter_update_parts R F o p V, polyRaw_interpolate R hb hB]
  exact series_algebra _ _ _ _ _ _ _ _

end SigmaModel.DiskSums
