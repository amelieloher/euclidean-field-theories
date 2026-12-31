module

public import SigmaModel.Proofs.Step.ChangeBounds.InputDefs
public import SigmaModel.Proofs.Step.NominalFold.RestorationIndependence

/-! Uniform inputs for ChangeComponentBounds, L2073–L2135. -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {n : ℕ} {Cl : StepClass}

theorem kineticInput_uniform (n : ℕ) (Cl : StepClass) :
    Uniformly n Cl fun _ _ X => KineticInput Cl X := by
  refine ⟨0, 0, 0, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P hP => ⟨0, fun H hH k hk X hX => ?_⟩⟩⟩⟩⟩
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  refine ⟨by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl, ?_⟩
  intro e S
  have hr := hO.bounded.root'.1 e
  rw [hO.step.2.2.2.2] at hr
  have h := (hr.1.sum_le_tsum S (fun f _ => by positivity)).trans hr.2
  simpa [hS, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane, Real.norm_eq_abs] using h

theorem raw_uniform (hE : ExpLogDisk.Stmt) (hU : RawUnitBonds.Stmt)
    (s : ℝ) (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ForBulk (disk := true) n Cl fun _ _ r _ _ _ _ _ X => RawInput s r X := by
  have hn2 : 2 ≤ n := by omega
  have H₀ : ForBulk (disk := true) n Cl fun _ _ r _ _ _ _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' s (X.eps ^ (1 / 4 : ℝ)) :=
    Uniformly.mono hn2 (ForDiskSteps.forBulk hn2 (hE n Cl s hn hCl hs))
      fun _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO =>
        (H 𝕜 G G' D X r δ κ w hO).1
  have H := H₀.and hn2 (hU n Cl hn hCl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  exact Uniformly.mono hn2 H fun _ _ _ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO =>
    ⟨(h 𝕜 G G' D X r δ κ w hO).1, (h 𝕜 G G' D X r δ κ w hO).2⟩

theorem energy_uniform (s : ℝ) (hn : 3 ≤ n)
    {C : ℝ} (h : Uniformly n Cl fun _ _ X₀ => ∀ (𝕜 : Type) [RCLike 𝕜]
      (e v : Amb n) (hf : IsFrame e v),
      let R := X₀.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) hf
      R.energyRaw.IsLocal Periods.plane 8 X₀.u' ∧
        R.energyRaw.NormLe Periods.plane 8 X₀.M' X₀.u' s (C*X₀.u'^2) ∧
        ∀ (μ : Fin 2) (Y : Lattice),
          HasSum (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
            R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1 ∧
          ∀ S : Finset (Finset Lattice × Finset (EdgeOf Lattice)),
            ∑ p ∈ S, Real.exp (s * Periods.plane.load X₀.M' p.1) *
              ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖ ≤ C) :
    ForBulk (disk := true) n Cl fun _ _ _ _ _ _ X₀ D _ => EnergyInput C s X₀ D := by
  refine Uniformly.mono (by omega) h ?_
  intro _ _ X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO e v hf
  have he := H 𝕜 e v hf
  change (X₀.restoration D hf).energyRaw.IsLocal Periods.plane 8 X₀.u' ∧
    (X₀.restoration D hf).energyRaw.NormLe Periods.plane 8 X₀.M' X₀.u' s (C*X₀.u'^2)
  rw [X₀.restoration_energyRaw_eq hf D (⟨0,0,0⟩ : BulkPart 𝕜 n)]
  exact ⟨he.1, he.2.1⟩

theorem poly_uniform (hN : NominalTerms.Stmt) (s : ℝ) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ForBulk (disk := true) n Cl fun m K _ _ _ _ X₀ D _ => PolyInput s m K X₀ D := by
  refine Uniformly.mono (by omega) (hN n Cl s hn hCl hs) ?_
  intro _ _ X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO e v hf B hb
  have hp := (H 𝕜 e v hf B hb).2.1
  rw [X₀.restoration_polyRaw_eq hf D (⟨0,0,0⟩ : BulkPart 𝕜 n)]
  exact hp

end SigmaModel.ChangeBudget


