module

public import SigmaModel.Proofs.Step.DiskHolomorphic.Series
public import SigmaModel.Proofs.Step.BulkTests.AngleJet

/-! Scalar extraction in RestoredDiskHolomorphic, L7005–L7019 and L7030. -/

public section

namespace SigmaModel.DiskHolomorphic

open Classical ObsJets DriftFiniteSide

variable {n : ℕ} {U : Set ℂ}

/-- A second angle test is one mixed rotation jet with the same direction twice. -/
theorem angle_second_eq {G : Type} {e v : Amb n} (h : IsFrame e v)
    (d : G → ℝ) (f : Config G n → ℂ)
    (hs : ContDiffAt ℝ 2 (fun t : ℝ => f fun x => tilt h (t * d x)) 0) :
    iteratedFDeriv ℝ 2
      (fun z => f (rotateSpins (fun (_ : Fin 2) x =>
        d x • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1) z
        (fun _ => tilt h 0))) 0 (fun i => Pi.single i 1) =
      iteratedDeriv 2 (fun t : ℝ => f fun x => tilt h (t * d x)) 0 := by
  let g : ℝ → ℂ := fun t => f fun x => tilt h (t * d x)
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := ∑ j : Fin 2, ContinuousLinearMap.proj j
  have hL (z : Fin 2 → ℝ) : L z = ∑ j, z j := by simp [L]
  have he : (fun z => f (rotateSpins (fun (_ : Fin 2) x =>
      d x • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1) z
      (fun _ => tilt h 0))) = g ∘ L := by
    funext z
    simp only [rotateSpins_angles h, Function.comp_apply, g, hL, Finset.sum_mul]
  obtain ⟨s, hsn, hgs⟩ := hs.contDiffOn le_rfl (by simp)
  obtain ⟨w, hws, hw, h0⟩ := mem_nhds_iff.mp hsn
  have hp : IsOpen (L ⁻¹' w) := hw.preimage L.continuous
  have h0L : (0 : Fin 2 → ℝ) ∈ L ⁻¹' w := by simpa using h0
  have hc := L.iteratedFDerivWithin_comp_right (hgs.mono hws) hw.uniqueDiffOn
    hp.uniqueDiffOn h0L (i := 2) (by norm_num)
  rw [iteratedFDerivWithin_of_isOpen 2 hp h0L,
    iteratedFDerivWithin_of_isOpen 2 hw h0L, map_zero] at hc
  rw [he, hc, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hl (i : Fin 2) : L (Pi.single i 1) = 1 := by simp [hL]
  simp only [hl, iteratedDeriv_eq_iteratedFDeriv]

variable {X₀ : StepData} {D : ℂ → BulkPart ℂ n} {r : ℕ}
variable {e v : Amb n} (h : IsFrame e v)

theorem testSlope_holo (hu : 0 < X₀.u') (hr : 2 ≤ r)
    (hJ : DiskSmoothJets Periods.plane X₀.u' r U
      (fun z => (X₀.onPlane (D z)).smoothOut))
    (hs : ∀ z ∈ U, ∀ Y P E V,
      (∀ f ∈ E, ‖Periods.plane.diff V f‖ < 4 * X₀.u') →
      ∀ m (A : Fin m → Lattice → Skew n),
        ContDiffAt ℝ r (fun t => (X₀.onPlane (D z)).smoothOut Y P E
          (rotateSpins A t V)) 0)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (μ : Fin 2) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).testSlope μ Y
      ((X₀.restoration (D z) h).raw Y P E)) U := by
  let d : Lattice → ℝ := fun x => (x μ - Y μ : ℤ)
  let A : Fin 2 → Lattice → Skew n := fun _ x =>
    d x • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1
  have hq : ∀ f ∈ E, ‖Periods.plane.diff (fun _ => tilt h 0) f‖ < 4 * X₀.u' := by
    intro f _
    simpa [Periods.diff] using (show 0 < 4 * X₀.u' by positivity)
  refine (hJ Y P E (fun _ => tilt h 0) hq 2 hr A).congr ?_
  intro z hz
  exact (angle_second_eq h d _ ((RawBulkTests.angleLine_contDiffAt h d
    (hs z hz Y P E _ hq 1)).of_le (by exact_mod_cast hr))).symm

theorem shift_holo
    (hSlope : ∀ Y P E μ, DifferentiableOn ℂ (fun z =>
      (X₀.restoration (D z) h).testSlope μ Y ((X₀.restoration (D z) h).raw Y P E)) U)
    (hSum : ∀ a ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
      DiskMajorized (Metric.ball a ε) (fun (p : Finset Lattice × Finset (EdgeOf Lattice)) z =>
        (X₀.restoration (D z) h).testSlope 0 0
          ((X₀.restoration (D z) h).raw 0 p.1 p.2))) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).shift) U :=
  DiskMajorized.differentiableOn_tsum (fun p => hSlope 0 p.1 p.2 0) hSum

theorem scalar_holo
    (hValue : ∀ Y P E V, DifferentiableOn ℂ
      (fun z => (X₀.onPlane (D z)).smoothOut Y P E V) U)
    (hSum : ∀ a ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
      DiskMajorized (Metric.ball a ε) (fun (p : Finset Lattice × Finset (EdgeOf Lattice)) z =>
        (X₀.restoration (D z) h).testValue ((X₀.restoration (D z) h).raw 0 p.1 p.2))) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).scalar) U :=
  DiskMajorized.differentiableOn_tsum (fun p => hValue 0 p.1 p.2 (fun _ => tilt h 0)) hSum

end SigmaModel.DiskHolomorphic
