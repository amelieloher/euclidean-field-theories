module

public import SigmaModel.Statements.Step.RestoreParts
public import SigmaModel.Proofs.Step.NominalFold.ScaleInput
public import SigmaModel.Proofs.Step.Nominal.FormalBudget
public import SigmaModel.Statements.Step.RestoreAssembly

/-! Common input thresholds for restoration, L2094 and L2128–L2131. -/

public section

namespace SigmaModel.RestoreBoundsAux

/-- The nominal families and the energy extraction at the common step scales. -/
structure NominalData (n : ℕ) (X : StepData) (s Ce : ℝ) : Prop where
  sym : X.sym = Finset.univ ∨ X.sym = turnCodes
  energy : ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (h : IsFrame e v),
    let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
    R.energyRaw.IsLocal Periods.plane 8 X.u' ∧
      R.energyRaw.NormLe Periods.plane 8 X.M' X.u' s (Ce * X.u' ^ 2) ∧
      HasSum (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
        R.testSlope 0 0 (R.energyRaw 0 p.1 p.2)) 1
  poly : ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (h : IsFrame e v) (B : 𝕜),
    ‖B - (X.b : 𝕜)‖ ≤ X.b / 4 →
    let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
    (R.polyRaw B).IsLocal Periods.plane 8 X.u' ∧
      (∃ N, (R.polyRaw B).NormLe Periods.plane 8 X.M' X.u' s N) ∧
      ∀ B' : 𝕜, ‖B' - (X.b : 𝕜)‖ ≤ X.b / 4 →
        (R.polyRaw B - R.polyRaw B').NormLe Periods.plane 8 X.M' X.u' s
          (X.eps * X.u' ^ 2 * ‖B-B'‖)

private theorem constant_mono {Q : StepData → Prop} :
    IsMonotoneBound (fun _ _ X => Q X) := by
  intro _ _ _ _ _ _ _ _ _ h
  exact h

/-- Common constants for the nominal-family estimates. -/
theorem nominal_data (hE : EnergyTerms.Stmt) (hN : NominalTerms.Stmt)
    (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ∃ Ce : ℝ, 0 < Ce ∧ Uniformly n Cl (fun _ _ X => NominalData n X s Ce) := by
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨Ce, hCe, hE'⟩ := hE n Cl s hn hCl hs
  have hN' : Uniformly n Cl fun _ _ X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (h : IsFrame e v) (B : 𝕜),
        ‖B - (X.b : 𝕜)‖ ≤ X.b / 4 →
        let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
        (R.polyRaw B).IsLocal Periods.plane 8 X.u' ∧
        (∃ N, (R.polyRaw B).NormLe Periods.plane 8 X.M' X.u' s N) ∧
        ∀ B' : 𝕜, ‖B' - (X.b : 𝕜)‖ ≤ X.b / 4 →
          (R.polyRaw B - R.polyRaw B').NormLe Periods.plane 8 X.M' X.u' s
            (X.eps * X.u' ^ 2 * ‖B-B'‖) :=
    Uniformly.mono hn₂ (hN n Cl s hn hCl hs) fun _ _ _ _ _ h 𝕜 _ e v hf B hB =>
      ⟨(h 𝕜 e v hf B hB).1, ⟨_, (h 𝕜 e v hf B hB).2.1⟩, (h 𝕜 e v hf B hB).2.2.2⟩
  have hSym : Uniformly n Cl fun _ _ X => X.sym = Finset.univ ∨ X.sym = turnCodes := by
    refine ⟨0, 2, 0, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
      ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P hP =>
      ⟨2, fun H hH k hk X hX => hX.sym⟩⟩⟩⟩⟩
  have hBoth := (hE'.and hn₂ hN' constant_mono constant_mono).and hn₂
    hSym constant_mono constant_mono
  refine ⟨Ce, hCe, hBoth.mono hn₂ ?_⟩
  intro m K X hK hX h
  exact ⟨h.2, fun 𝕜 _ e v hf =>
    ⟨(h.1.1 𝕜 e v hf).1, (h.1.1 𝕜 e v hf).2.1,
      ((h.1.1 𝕜 e v hf).2.2 0 0).1⟩, h.1.2⟩

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}

/-- The required raw regularity on the plane and the given period, including all affine
test bonds of every nonzero bulk key. -/
structure RawData (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G')
    (r : ℕ) (s : ℝ) : Prop where
  plane : ∃ N, (X₀.onPlane D).smoothOut.IsRegular Periods.plane r X₀.M' X₀.u' s N
  torus : ∃ N, X.smoothOut.IsRegular X.T' r X₀.M' X₀.u' s N
  star : ∀ Y P E, (X₀.onPlane D).smoothOut Y P E ≠ 0 →
    ∀ μ, (Y, μ) ∈ E ∧ (Y - unitStep μ, μ) ∈ E

/-- The regularity and unit-bond inputs are available simultaneously for every regular torus. -/
theorem raw_data (hLog : ExpLogDisk.Stmt) (hStar : RawUnitBonds.Stmt)
    (n : ℕ) (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ForBulk (disk := true) n Cl (fun _ _ r _ _ _ X₀ D X => RawData X₀ D X r s) := by
  have hn₂ : 2 ≤ n := by omega
  have hlog : ForBulk (disk := true) n Cl fun {𝕜} _ {G G'} _ _ _ _ r _ _ _ X₀ D X =>
      ∃ N, X.smoothOut.IsRegular X.T' r X₀.M' X₀.u' s N :=
    Uniformly.mono hn₂ (ForDiskSteps.forBulk hn₂ (hLog n Cl s hn hCl hs)) (by
      intro _ _ _ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO
      have ht := (h 𝕜 G G' D X r δ κ w hO).1
      change X.smoothOut.IsRegular X.T' r X.toStepData.M' X.toStepData.u' s _ at ht
      rw [hO.data] at ht
      exact ⟨_, ht⟩)
  have hBoth := hlog.and hn₂ (hStar n Cl hn hCl)
    (by intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h; exact h)
    (by intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h; exact h)
  refine Uniformly.mono hn₂ hBoth ?_
  intro m K X₀ hK hX h 𝕜 _ G G' _ _ D X r δ κ w hO
  have ht := h 𝕜 G G' D X r δ κ w hO
  obtain ⟨_, hInput, _, _, hScale, _⟩ := hO
  have hP := StepData.isOver_plane hInput hScale
  have hp := h 𝕜 Lattice Lattice D (X₀.onPlane D) r δ κ w hP
  exact ⟨hp.1, ht.1, hp.2⟩

end SigmaModel.RestoreBoundsAux
