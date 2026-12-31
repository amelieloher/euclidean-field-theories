module

public import SigmaModel.Proofs.Step.DiskHolomorphic.ScalarBranch
public import SigmaModel.Proofs.Step.DiskHolomorphic.Smooth
public import SigmaModel.Proofs.Step.DiskHolomorphic.FixedGeometry
public import SigmaModel.Proofs.Step.NominalFold.EnergyInput
public import SigmaModel.Proofs.Step.BulkTests.Proof

/-! Smooth-jet branch of RestoredDiskHolomorphic (L7005–L7021, L7030). -/

public section

namespace SigmaModel.DiskHolomorphic

variable {n : ℕ} {X₀ : StepData} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem energy_uniform {Cl : StepClass} (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun X _ _ _ _ l => ∀ z ∈ l.U, ∃ B : ℝ,
      (l.R z).energyRaw.IsLocal Periods.plane 8 X.u' ∧
      (l.R z).energyRaw.NormLe Periods.plane 8 X.M' X.u' 0 B) := by
  obtain ⟨C, _, h⟩ := NominalFold.energy_tested_uniform n Cl 0 hn hc le_rfl
  refine Uniformly.mono (by omega) h ?_
  intro _ _ X _ _ h G G' _ _ l hl z hz
  obtain ⟨hL, hN⟩ := h ℂ l.e l.v l.frame
  let Dold : BulkPart ℂ n := ⟨0, 0, 0⟩
  have heq : (l.R z).energyRaw = (X.restoration Dold l.frame).energyRaw :=
    energyRaw_eq_inputs X (l.D z) Dold l.frame
  refine ⟨C * X.u' ^ 2, ?_, ?_⟩
  · rw [heq]
    exact hL
  · rw [heq]
    exact hN

/-- The tested energy budget supplies absolute affine sums by applying the raw
extraction theorem to the energy family. -/
private theorem energy_tests (R : Restoration ℂ n) {B : ℝ}
    (hu : 0 < R.u) (hE : R.energyRaw.IsRegular Periods.plane 8 R.M R.u 0 B) :
    ∀ Y μ, Summable (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖) := by
  let R' : Restoration ℂ n := {R with raw := R.energyRaw}
  have ht := RawBulkTests.proof ℂ n R' 8 0 B (by decide) hu le_rfl hE
  intro Y μ
  simpa only [Restoration.testSlope, R'] using (ht Y).2 μ

private theorem poly_uniform (hN : NominalTerms.Stmt) {Cl : StepClass}
    (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl (OnLines (n := n) fun X _ _ _ _ l => ∀ z ∈ l.U, ∃ B : ℝ,
      ((l.R z).polyRaw (l.R z).strength).IsLocal Periods.plane 8 X.u' ∧
      ((l.R z).polyRaw (l.R z).strength).NormLe Periods.plane 8 X.M' X.u' 0 B) := by
  refine Uniformly.mono (by omega) (hN n Cl 0 hn hc le_rfl) ?_
  intro m K X _ _ h G G' _ _ l hl z hz
  have H := h ℂ l.e l.v l.frame (l.R z).strength (l.guard z hz).2
  let Dold : BulkPart ℂ n := ⟨0, 0, 0⟩
  have heq : (l.R z).polyRaw (l.R z).strength =
      (X.restoration Dold l.frame).polyRaw (l.R z).strength :=
    polyRaw_eq_inputs X (l.D z) Dold l.frame (l.R z).strength
  refine ⟨K * X.eps ^ 2 * X.big ^ m, ?_, ?_⟩
  · rw [heq]
    exact H.1
  · rw [heq]
    exact H.2.1

private theorem counter_smoothLine {l : Line n X₀ G G'} {K : ℝ} (hl : l.Admitted K)
    (hu : 0 < X₀.u') {H : Type} [AddCommGroup H] (T : Periods H)
    (hr : RawRegular l) (z : ℂ) (hz : z ∈ l.U)
    {B B' : ℝ} (he : (l.R z).energyRaw.IsLocal Periods.plane 8 X₀.u')
    (heN : (l.R z).energyRaw.NormLe Periods.plane 8 X₀.M' X₀.u' 0 B)
    (hp : ((l.R z).polyRaw (l.R z).strength).IsLocal Periods.plane 8 X₀.u')
    (hpN : ((l.R z).polyRaw (l.R z).strength).NormLe Periods.plane 8 X₀.M' X₀.u' 0 B') :
    ∀ Y P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * X₀.u') →
      ∀ j (A : Fin j → H → Skew n),
        ContDiffAt ℝ l.r (fun t => T.foldTerms (l.R z).counter Y P E
          (rotateSpins A t V)) 0 := by
  let _ : Nonempty (Sph n) := ⟨tilt l.frame 0⟩
  have hM := (hr.plane z hz).scale_pos
  have hEreg := (TermFamily.isRegular_iff Periods.plane).mpr ⟨hM, he, heN⟩
  have hPreg := (TermFamily.isRegular_iff Periods.plane).mpr ⟨hM, hp, hpN⟩
  have hEf := FoldTermBound.proof ℂ n H T 8 X₀.M' X₀.u' 0 B
    (l.R z).energyRaw hu le_rfl hEreg
  have hPf := FoldTermBound.proof ℂ n H T 8 X₀.M' X₀.u' 0 B'
    ((l.R z).polyRaw (l.R z).strength) hu le_rfl hPreg
  intro Y P E V hV j A
  have hr8 : l.r ≤ 8 := (hl z hz).regular.order
  have heA := energy_tests (l.R z) hu hEreg
  exact fold_counter_smooth (l.guard z hz).1 heA Y P E V hV A
    ((hEf.1.smooth Y P E V hV j A).of_le (by exact_mod_cast hr8))
    ((hPf.1.smooth Y P E V hV j A).of_le (by exact_mod_cast hr8))
    (hEf.2 Y P E) (hPf.2 Y P E)

private abbrev SmoothResult (l : Line n X₀ G G') : Prop :=
  DiskSmoothJets Periods.plane X₀.u' l.r l.U (fun z => (X₀.nextBulk (l.D z) l.frame).smooth) ∧
    ∀ small, DiskSmoothJets l.T' X₀.u' l.r l.U (fun z =>
      splitRestoredTerms l.T' l.w small ((l.R z).smoothOn l.T' (l.X z).smoothOut))

private theorem smoothOutput {l : Line n X₀ G G'} {K : ℝ} (hl : l.Admitted K)
    (hu : 0 < X₀.u') (hR : RawRegular l)
    (hJp : PlaneJets l)
    (hJt : DiskSmoothJets l.T' X₀.u' l.r l.U (fun z => (l.X z).smoothOut))
    (hCp : DiskSmoothJets Periods.plane X₀.u' l.r l.U
      (fun z => Periods.plane.foldTerms (l.R z).counter))
    (hCt : DiskSmoothJets l.T' X₀.u' l.r l.U (fun z => l.T'.foldTerms (l.R z).counter))
    (hE : ∀ z ∈ l.U, ∃ B : ℝ,
      (l.R z).energyRaw.IsLocal Periods.plane 8 X₀.u' ∧
      (l.R z).energyRaw.NormLe Periods.plane 8 X₀.M' X₀.u' 0 B)
    (hP : ∀ z ∈ l.U, ∃ B : ℝ,
      ((l.R z).polyRaw (l.R z).strength).IsLocal Periods.plane 8 X₀.u' ∧
      ((l.R z).polyRaw (l.R z).strength).NormLe Periods.plane 8 X₀.M' X₀.u' 0 B) :
    SmoothResult l := by
  have hsm {H' : Type} [AddCommGroup H'] (T'' : Periods H') (z : ℂ) (hz : z ∈ l.U) :
      ∀ Y P E V, (∀ e ∈ E, ‖T''.diff V e‖ < 4 * X₀.u') →
        ∀ j (A : Fin j → H' → Skew n), ContDiffAt ℝ l.r
          (fun t => T''.foldTerms (l.R z).counter Y P E (rotateSpins A t V)) 0 := by
    obtain ⟨B, he, heN⟩ := hE z hz
    obtain ⟨B', hp, hpN⟩ := hP z hz
    exact counter_smoothLine hl hu T'' hR z hz he heN hp hpN
  have hp := restored_smooth_jets (X₀ := X₀) (D := l.D) l.frame hJp hCp
    (fun z hz => (hR.plane z hz).smooth) (fun z hz => hsm Periods.plane z hz)
  have ht := restored_smooth_jets (X₀ := X₀) (D := l.D) l.frame hJt hCt
    (fun z hz => (hR.torus z hz).smooth) (fun z hz => hsm l.T' z hz)
  refine ⟨?_, fun small => split_jets ht l.w small⟩
  simpa only [StepData.nextBulk, Restoration.bulk, StepData.restoration, Line.R] using hp

private theorem smoothAt {m : ℕ} {K : ℝ}
    (H : OnLines (n := n) (fun _ _ _ _ _ l => SmoothResult l) m K X₀) :
    DiskHolomorphicAt n K X₀ 1 := by
  unfold DiskHolomorphicAt
  intro G G' _ _ T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w U hU
  dsimp only
  intro hO e v hf hg
  let l : Line n X₀ G G' := ⟨T, T', D₀, D₁, F₀, F₁, K₀, K₁, r, δ, κ, w, U,
    hU, e, v, hf, hg⟩
  have hOl : l.Admitted K := by
    simpa only [Line.Admitted, Line.X, Line.D, l] using hO
  have h := H G G' l hOl
  have h0 : (1 : Fin 3) ≠ 0 := by decide
  simpa only [SmoothResult, Line.R, Line.D, Line.X, l, h0, ite_false, eq_self, ite_true] using h

theorem disk_one (hLog : ExpLogDisk.Stmt) (hNominal : NominalTerms.Stmt) :
    RestoredDiskHolomorphic.At 1 := by
  intro _ hJ _ _ hC _ n Cl hn hc
  have hn2 : 2 ≤ n := by omega
  have h₁ := onLines_and hn2 (jets_uniform hJ hn hc) (counterJets_uniform hC hn hc)
  have h₂ := onLines_and hn2 (rawRegular_uniform hLog hn hc) (energy_uniform hn hc)
  have h₃ := onLines_and hn2 h₁ (onLines_and hn2 h₂ (poly_uniform hNominal hn hc))
  have all := Uniformly.and hn2 (positive_uniform (Cl := Cl) hn2) h₃
    (fun _ _ _ _ _ _ _ _ _ h => h) (onLines_mono _)
  have h : Uniformly n Cl (OnLines (n := n) fun _ _ _ _ _ l => SmoothResult l) := by
    refine Uniformly.mono hn2 all ?_
    intro _ K X _ _ H G G' _ _ l hO
    obtain ⟨⟨⟨hJp, hJt⟩, hC⟩, ⟨hR, hE⟩, hP⟩ := H.2 G G' l hO
    obtain ⟨hCt, hCp⟩ := hC hJp
    exact smoothOutput hO H.1 hR hJp hJt hCp hCt hE hP
  exact Uniformly.mono hn2 h (fun _ _ _ _ _ H => smoothAt H)

end SigmaModel.DiskHolomorphic

