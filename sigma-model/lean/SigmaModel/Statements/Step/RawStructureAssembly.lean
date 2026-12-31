module

public import SigmaModel.Statements.Step.RestoreAssembly

/-!
# Raw support, symmetry and agreement

l.step.restore/periods, L2097–L2114 and L1752. Combine the geometry and the two list comparisons
with common thresholds for the profiles, charts and scale.
-/

@[expose] public section

namespace SigmaModel

/-- The raw family interface from its independent geometric and period checks. -/
theorem rawStructure (hU : RawUnitBonds.Stmt) (hC : RawCovariance.Stmt)
    (hF : RawAgreement.At false) (hK : RawAgreement.At true) : RawStructure.Stmt := by
  intro n Cl hn hcl
  have hn2 : 2 ≤ n := by omega
  have pass : ∀ {Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
      [AddCommGroup G] [AddCommGroup G'], ℕ → ℝ → ℝ → ℝ → StepData →
        BulkPart 𝕜 n → StepOn 𝕜 n G G' → Prop},
      BulkMono (disk := true) n (fun _ _ r δ κ w X₀ D X => Q r δ κ w X₀ D X) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h
  have h1 := (hF n Cl hn hcl).and hn2 (hK n Cl hn hcl) pass pass
  have h2 := (hC n Cl hn hcl).and hn2 h1 pass (pass.and pass)
  have h3 := (hU n Cl hn hcl).and hn2 h2 pass (pass.and (pass.and pass))
  exact Uniformly.mono hn2 h3 fun _ _ _ _ _ hc 𝕜 _ G G' _ _ D X r δ κ w hO => by
    obtain ⟨hu, hcov, hf, hk⟩ := hc 𝕜 G G' D X r δ κ w hO
    refine ⟨hu, hcov, fun P Z hs hsmall q => ?_⟩
    exact ⟨(hf P Z hs hsmall q).1, (hk P Z hs hsmall q).2⟩

end SigmaModel
