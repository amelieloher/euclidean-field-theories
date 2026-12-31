module

public import SigmaModel.Proofs.Count.TransferSmooth.Frame
public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Proofs.Step.Structure.Inputs
public import SigmaModel.Statements.Exp.Scales

/-! # Uniform input estimates for CountTransferSmooth (L7062–L7077). -/

public section

namespace SigmaModel.CountTransfer

abbrev BulkFrame
    (Q : ∀ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      IsFrame e v → ℝ → ℕ → ℝ → StepData → BulkPart ℂ n → StepOn ℂ n G G' → Prop) :=
  CountContinuityFrame fun {n} {_ _} f T V Cl φ L H P Dlog W Kc C₀ =>
    3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧ Nonempty (TowerComparison n L φ Cl T V) ∧
    ∃ c m K, 1 ≤ K ∧ CountDepthDomain n φ L H C₀ (fun j U U' w _ =>
      ∀ i, 0 < i → let s : StepScales n := ⟨L,H,P,Dlog,i+j⟩
      ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
        a.Admitted U turnCodes s i 8 64 2 w → ∀ F : CountTower, F = T ∨ F = V →
          let X := F.stepData Cl s i b W Kc
          Q f c m K X a.bulk (X.onTorus U U' a.smooth a.cover))

abbrev RawQ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (_ : IsFrame e v) (_ : ℝ) (_ : ℕ) (_ : ℝ) (X : StepData) (D : BulkPart ℂ n)
    (Y : StepOn ℂ n G G') : Prop :=
  (∃ N, (X.onPlane D).smoothOut.IsRegular Periods.plane 8 X.M' X.u' 32 N) ∧
    (∃ N, Y.smoothOut.IsRegular Y.T' 8 X.M' X.u' 32 N)

theorem raw_frame (hLog : ExpLogDisk.Stmt) : BulkFrame @RawQ := by
  refine frame_of_bulk (@RawQ) ?_
  intro n Cl hn hCl
  refine ⟨0, Uniformly.mono (by omega : 2 ≤ n) (hLog n Cl 32 hn hCl (by norm_num)) ?_⟩
  intro m K X _ _ h G G' _ _ D Y δ κ w hO e v f
  obtain ⟨hData, hBulk, hRegular, _, hScale, _⟩ := hO
  have hP := StepData.isOver_plane hBulk hScale
  refine ⟨⟨_, (h ℂ Lattice Lattice (X.onPlane D) 8 δ κ hP.data hP.regular).1⟩, ?_⟩
  have hy := (h ℂ G G' Y 8 δ κ hData hRegular).1
  rw [show Y.M' = X.M' by exact congrArg StepData.M' hData,
    show Y.u' = X.u' by exact congrArg StepData.u' hData] at hy
  exact ⟨_,hy⟩

abbrev EnergyQ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (f : IsFrame e v) (c : ℝ) (_ : ℕ) (_ : ℝ) (X : StepData) (D : BulkPart ℂ n)
    (_ : StepOn ℂ n G G') : Prop :=
  let R := X.restoration D f
  0 < c ∧ R.energyRaw.IsLocal Periods.plane 8 X.u' ∧
    R.energyRaw.NormLe Periods.plane 8 X.M' X.u' 33 (c * X.u'^2)

private theorem energyRaw_eq {n : ℕ} {e v : Amb n} (f : IsFrame e v)
    (X : StepData) (D D' : BulkPart ℂ n) :
    (X.restoration D f).energyRaw = (X.restoration D' f).energyRaw := by
  unfold Restoration.energyRaw Restoration.squareGraph Restoration.graph Restoration.squareAvg
    Restoration.squarePart Restoration.rootPart StepData.restoration
  rfl

theorem energy_frame (hEnergy : EnergyTerms.Stmt) : BulkFrame @EnergyQ := by
  refine frame_of_bulk (@EnergyQ) ?_
  intro n Cl hn hCl
  obtain ⟨c,hc,h⟩ := hEnergy n Cl 33 hn hCl (by norm_num)
  refine ⟨c, Uniformly.mono (by omega : 2 ≤ n) h ?_⟩
  intro m K X _ _ h G G' _ _ D Y δ κ w hO e v f
  change 0 < c ∧ (X.restoration D f).energyRaw.IsLocal Periods.plane 8 X.u' ∧
    (X.restoration D f).energyRaw.NormLe Periods.plane 8 X.M' X.u' 33 (c * X.u'^2)
  rw [energyRaw_eq f X D (⟨0,0,0⟩ : BulkPart ℂ n)]
  exact ⟨hc, (h ℂ e v f).1, (h ℂ e v f).2.1⟩

abbrev PolyQ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (f : IsFrame e v) (_ : ℝ) (m : ℕ) (K : ℝ) (X : StepData) (D : BulkPart ℂ n)
    (_ : StepOn ℂ n G G') : Prop :=
  let R := X.restoration D f
  ∀ B : ℂ, ‖B - (X.b : ℂ)‖ ≤ X.b/4 →
    (R.polyRaw B).IsLocal Periods.plane 8 X.u' ∧
    (R.polyRaw B).NormLe Periods.plane 8 X.M' X.u' 33 (K * X.eps^2 * X.big^m) ∧
    ∀ B' : ℂ, ‖B' - (X.b : ℂ)‖ ≤ X.b/4 →
      (R.polyRaw B - R.polyRaw B').NormLe Periods.plane 8 X.M' X.u' 33
        (X.eps * X.u'^2 * ‖B-B'‖)

private theorem polyRaw_eq {n : ℕ} {e v : Amb n} (f : IsFrame e v)
    (X : StepData) (D D' : BulkPart ℂ n) (B : ℂ) :
    (X.restoration D f).polyRaw B = (X.restoration D' f).polyRaw B := by
  unfold Restoration.polyRaw Restoration.graph StepData.restoration
  rfl

theorem polynomial_frame (hNom : NominalTerms.Stmt) : BulkFrame @PolyQ := by
  refine frame_of_bulk (@PolyQ) ?_
  intro n Cl hn hCl
  refine ⟨0, Uniformly.mono (by omega : 2 ≤ n) (hNom n Cl 33 hn hCl (by norm_num)) ?_⟩
  intro m K X _ _ h G G' _ _ D Y δ κ w hO e v f B hB
  have he := polyRaw_eq f X D (⟨0,0,0⟩ : BulkPart ℂ n)
  change ((X.restoration D f).polyRaw B).IsLocal Periods.plane 8 X.u' ∧
    ((X.restoration D f).polyRaw B).NormLe Periods.plane 8 X.M' X.u' 33
      (K * X.eps^2 * X.big^m) ∧
    ∀ B' : ℂ, ‖B' - (X.b : ℂ)‖ ≤ X.b/4 →
      ((X.restoration D f).polyRaw B - (X.restoration D f).polyRaw B').NormLe
        Periods.plane 8 X.M' X.u' 33 (X.eps * X.u'^2 * ‖B-B'‖)
  simp_rw [he]
  exact ⟨(h ℂ e v f B hB).1, (h ℂ e v f B hB).2.1, (h ℂ e v f B hB).2.2.2⟩

abbrev GuardQ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (f : IsFrame e v) (_ : ℝ) (_ : ℕ) (_ : ℝ) (X : StepData) (D : BulkPart ℂ n)
    (_ : StepOn ℂ n G G') : Prop :=
  ‖(X.restoration D f).strength - (X.b : ℂ)‖ ≤ X.b/4

theorem guard_frame (hLog : ExpLogDisk.Stmt) (hLarge : LargeStep.Stmt) :
    BulkFrame @GuardQ := by
  refine frame_of_bulk (@GuardQ) ?_
  intro n Cl hn hCl
  refine ⟨0, Uniformly.step hLarge hn (hLog n Cl 0 hn hCl le_rfl)
    (fun _ => 4) (fun _ => 0) (fun _ _ => 65536) (fun _ K => K)
    (fun _ _ hK => hK) ?_⟩
  intro m K X hK hL h G G' _ _ D Y δ κ w hO e v f
  obtain ⟨_, hBulk, _, _, hScale, _⟩ := hO
  have hP := StepData.isOver_plane hBulk hScale
  have hraw := (h ℂ Lattice Lattice (X.onPlane D) 8 δ κ hP.data hP.regular).1
  have hL' : X.IsLarge 4 65536 := by simpa using hL
  exact StepRestoration.strength_guard (X.restoration D f) (by decide)
    hL' rfl rfl hraw

end SigmaModel.CountTransfer
