module

public import SigmaModel.Statements.Step.RawErrorAssembly

/-! Tested absolute folding at the nominal strength (L2081–L2095, L2114). -/

@[expose] public section


namespace SigmaModel


/-- The constant and scaled energy budget and the polynomial budget at the nominal strength.
The constant and energy use EnergyTerms and the scalar extraction estimate. The polynomial
uses NominalTerms after nominalStrengthDomain. -/
def NominalRegularityParts.Stmt : Prop :=
  EnergyTerms.Stmt → NominalTerms.Stmt → StepIncrementBound.Stmt → LargeStep.Stmt →
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    Uniformly n Cl fun m K X₀ =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (e v : Amb n) (h : IsFrame e v),
        let R := X₀.restoration D h
        let poly := R.polyRaw ((X₀.b : 𝕜) + (X₀.increment n : 𝕜))
        let F := R.nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
        let N := K * X₀.eps ^ 2 * X₀.big ^ m / 2
        0 < X₀.M' ∧
        ((F - poly).IsLocal Periods.plane 8 X₀.u' ∧
          (F - poly).NormLe Periods.plane 8 X₀.M' X₀.u' s N) ∧
        (poly.IsLocal Periods.plane 8 X₀.u' ∧
          poly.NormLe Periods.plane 8 X₀.M' X₀.u' s N)

theorem nominalRegularity (h : NominalRegularityParts.Stmt) (hE : EnergyTerms.Stmt)
    (hN : NominalTerms.Stmt) (hI : StepIncrementBound.Stmt) (hS : LargeStep.Stmt) :
    NominalRegularity.Stmt := by
  intro n Cl s hn hCl hs
  exact Uniformly.mono (by omega) (h hE hN hI hS n Cl s hn hCl hs)
    fun _ _ X₀ _ _ H 𝕜 _ D e v hf => by
      obtain ⟨hM, hF, hP⟩ := H 𝕜 D e v hf
      obtain ⟨hl, hb⟩ := TermFamily.addTestedBounds hF hP
      simp only [sub_add_cancel, add_halves] at hl hb
      exact (TermFamily.isRegular_iff _).2 ⟨hM, hl, hb⟩

/-- Apply the fold bound after establishing nominal regularity and threshold positivity. -/
theorem nominalFoldAbsolute (hN : NominalRegularity.Stmt) (hF : FoldTermBound.Stmt)
    (hS : LargeStep.Stmt) : NominalFoldAbsolute.Stmt := by
  intro n Cl hn hCl
  have h := hN n Cl 0 hn hCl le_rfl
  refine Uniformly.step hS hn h id id (fun _ _ => 1) (fun _ K => K)
    (fun _ _ hk => hk) ?_
  intro m K X₀ _ hL H 𝕜 _ G G' _ _ D X r δ κ w _ e v hf
  let : Nonempty (Sph n) := ⟨⟨e, by simpa using hf.norm_e⟩⟩
  have hu : 0 < X₀.u' := hL.ratioU.1.trans_le hL.ratioU.2.1
  exact (hF 𝕜 n G' X.T' 8 X₀.M' X₀.u' 0 (K * X₀.eps ^ 2 * X₀.big ^ m) _
    hu le_rfl (H 𝕜 D e v hf)).2

end SigmaModel
