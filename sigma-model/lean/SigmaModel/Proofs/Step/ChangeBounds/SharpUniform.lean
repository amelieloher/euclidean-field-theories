module

public import SigmaModel.Proofs.Step.ChangeBounds.SharpInput
public import SigmaModel.Proofs.Step.ChangeBounds.InputSources
public import SigmaModel.Proofs.Step.UnitBonds.Primitive
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.Nominal.Proof

/-! Common uniform budgets, with direct affine extraction from the order-two
estimate of L1722–L1741 for use at L2133–L2135. -/

public section

namespace SigmaModel.ChangeBudget

/-- Inputs sufficient for the mask changes using the sharper log budget. -/
structure SharpInputs {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (Cl : StepClass) (Ce s : ℝ)
    (m : ℕ) (K : ℝ) (r : ℕ) (X₀ : StepData) (D : BulkPart 𝕜 n)
    (X : StepOn 𝕜 n G G') : Prop where
  raw : RawInput s r X
  sharp : X.smoothOut.IsRegular X.T' r X.M' X.u' s (K * X.eps^2 * X.big^m)
  energy : EnergyInput Ce s X₀ D
  poly : PolyInput s m K X₀ D
  kinetic : KineticInput Cl X₀

theorem sharp_uniform_inputs (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ∃ Ce : ℝ, 0 < Ce ∧
      ForBulk (disk := true) n Cl fun m K r _ _ _ X₀ D X =>
        SharpInputs Cl Ce s m K r X₀ D X := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Ce, hCe, hen⟩ := EnergyTerms.proof n Cl s hn hCl hs
  have hKin : ForBulk (disk := true) n Cl fun _ _ _ _ _ _ X₀ _ _ =>
      KineticInput Cl X₀ :=
    Uniformly.mono hn2 (kineticInput_uniform n Cl) fun _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _ _ _ => H
  have mSharp : BulkMono (disk := true) n fun m K r _ _ _ _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' s (K * X.eps^2 * X.big^m) := by
    intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h
    have hN : X.toStepData.IsNormal := by rw [hO.data]; exact hX
    exact h.mono (hN.error_le hm (zero_le_one.trans hK) hKK (by positivity))
  have mPoly : BulkMono (disk := true) n fun m K _ _ _ _ X₀ D _ =>
      PolyInput s m K X₀ D := by
    intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h e v hf B hb
    exact (h e v hf B hb).mono (hX.error_le hm (zero_le_one.trans hK) hKK (by positivity))
  have H₁ := (raw_uniform DiskSums.expLogInput RawUnitBonds.proof s hn hCl hs).and hn2
    (sharp_raw n Cl s hn hCl hs)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mSharp
  have H₂ := H₁.and hn2 (energy_uniform s hn hen)
    (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mSharp)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  have H₃ := H₂.and hn2 (poly_uniform (NominalTerms.proof_of NominalFold.largeStepInput)
    s hn hCl hs)
    (.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mSharp)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)) mPoly
  have H₄ := H₃.and hn2 hKin
    (.and (.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      mSharp) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)) mPoly)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  refine ⟨Ce, hCe, Uniformly.mono hn2 H₄ ?_⟩
  intro _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := H 𝕜 G G' D X r δ κ w hO
  exact ⟨h1,h2,h3,h4,h5⟩

end SigmaModel.ChangeBudget
