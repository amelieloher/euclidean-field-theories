module

public import SigmaModel.Proofs.Step.ChangeBounds.InputSources

/-! Common uniform budgets for ChangeComponentBounds, L2073–L2135. -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {n : ℕ} {Cl : StepClass}

theorem uniform_inputs (hE : ExpLogDisk.Stmt) (hU : RawUnitBonds.Stmt)
    (hRaw : RawError.Stmt) (hR : RestoreBounds.Stmt) (hEn : EnergyTerms.Stmt)
    (hN : NominalTerms.Stmt) (s : ℝ) (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ∃ Cs C₁ Ce : ℝ, 0 < Cs ∧ 1 ≤ C₁ ∧ 0 < Ce ∧
      ForBulk (disk := true) n Cl fun m K r δ _ _ X₀ D X =>
        Inputs Cl Cs C₁ Ce s m K r δ X₀ D X := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Cs, hCs, hraw⟩ := hRaw n Cl s hn hCl hs
  obtain ⟨C₁, hC₁, hshift⟩ := hR n Cl s hn hCl hs
  obtain ⟨Ce, hCe, hen⟩ := hEn n Cl s hn hCl hs
  have hErr : ForBulk (disk := true) n Cl fun m K r δ _ _ X₀ D X =>
      ErrorInput Cs s m K r δ X₀ D X := hraw
  have hShift : ForBulk (disk := true) n Cl fun _ K r _ _ _ X₀ D _ =>
      ShiftInput C₁ s K r X₀ D := by
    refine Uniformly.mono hn2 hshift ?_
    intro _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
    obtain ⟨h1,h2⟩ := H 𝕜 G G' D X r δ κ w hO
    exact ⟨h1, fun e v hf R₀ h0 h1 hp => (h2 e v hf R₀ h0 h1 hp).1⟩
  have hKin : ForBulk (disk := true) n Cl fun _ _ _ _ _ _ X₀ _ _ =>
      KineticInput Cl X₀ :=
    Uniformly.mono hn2 (kineticInput_uniform n Cl) fun _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _ _ _ => H
  have mErr : BulkMono (disk := true) n fun m K r δ _ _ X₀ D X =>
      ErrorInput Cs s m K r δ X₀ D X := by
    intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h e v hf
    exact (h e v hf).mono (add_le_add le_rfl
      (hX.error_le hm (zero_le_one.trans hK) hKK (by positivity)))
  have mShift : BulkMono (disk := true) n fun _ K r _ _ _ X₀ D _ =>
      ShiftInput C₁ s K r X₀ D := by
    intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h
    exact ⟨h.1.trans hKK, h.2⟩
  have mPoly : BulkMono (disk := true) n fun m K _ _ _ _ X₀ D _ =>
      PolyInput s m K X₀ D := by
    intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h e v hf B hb
    exact (h e v hf B hb).mono (hX.error_le hm (zero_le_one.trans hK) hKK (by positivity))
  have H₁ := (raw_uniform hE hU s hn hCl hs).and hn2 hErr
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mErr
  have H₂ := H₁.and hn2 hShift (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    mErr) mShift
  have H₃ := H₂.and hn2 (energy_uniform s hn hen)
    (.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mErr) mShift)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  have H₄ := H₃.and hn2 (poly_uniform hN s hn hCl hs)
    (.and (.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mErr)
      mShift) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)) mPoly
  have H₅ := H₄.and hn2 hKin
    (.and (.and (.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mErr)
      mShift) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)) mPoly)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  refine ⟨Cs, C₁, Ce, hCs, hC₁, hCe, Uniformly.mono hn2 H₅ ?_⟩
  intro _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := H 𝕜 G G' D X r δ κ w hO
  exact ⟨h1,h2,h3,h4,h5,h6⟩

end SigmaModel.ChangeBudget



