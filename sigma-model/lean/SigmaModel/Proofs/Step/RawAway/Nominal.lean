module

public import SigmaModel.Statements.Step.ContractAssembly

/-! The nominal tail bound at the actual formal increment (L2081–L2092). -/

public section

namespace SigmaModel.RawAway

private theorem nominal_raw {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (F : TermFamily 𝕜 n Lattice) (d c : 𝕜) :
    ({R with raw := F} : Restoration 𝕜 n).nominal d c = R.nominal d c := by
  cases R
  funext Y P E V
  simp only [Restoration.nominal, Restoration.energyRaw, Restoration.polyRaw,
    Restoration.squareAvg, Restoration.squarePart, Restoration.rootPart,
    Restoration.squareGraph, Restoration.graph]
  rfl

/-- The nominal family uses the output polynomial, energy and constant.
Its raw input is irrelevant to those three terms. -/
private theorem nominal_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepData)
    (D D' : BulkPart 𝕜 n) {e v : Amb n} (h : IsFrame e v) (d c : 𝕜) :
    (X.restoration D h).nominal d c = (X.restoration D' h).nominal d c := by
  have he : X.restoration D' h = {X.restoration D h with raw := (X.onPlane D').smoothOut} := rfl
  rw [he]
  exact (nominal_raw (X.restoration D h) (X.onPlane D').smoothOut d c).symm

private theorem tailAtStrength (hN : NominalTerms.Stmt) (n : ℕ) (Cl : StepClass)
    (s : ℝ) (hn : 3 ≤ n) (hc : Cl.IsValid) (hs : 0 ≤ s) :
    Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v)
        (d c : 𝕜), ‖c‖ ≤ X.b / 4 →
        (((X.restoration D hf).nominal d c).away Periods.plane X.M').NormLe
          Periods.plane 8 X.M' X.u' s (K * X.eps ^ 6 * X.big ^ m) := by
  refine (hN n Cl s hn hc hs).mono (by omega) ?_
  intro m K X _ _ hnom 𝕜 _ D e v hf d c hclose
  have hB : ‖((X.b : 𝕜) + c) - (X.b : 𝕜)‖ ≤ X.b / 4 := by
    rwa [add_sub_cancel_left]
  have ht := (hnom 𝕜 e v hf _ hB).2.2.1 d
  simp only [add_sub_cancel_left] at ht
  rw [nominal_eq X D ⟨0, 0, 0⟩ hf]
  exact ht

/-- Use the actual nominal strength in the plane away estimate. -/
theorem nominalTail (hN : NominalTerms.Stmt) (hI : StepIncrementBound.Stmt)
    (hS : LargeStep.Stmt) (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hc : Cl.IsValid) (hs : 0 ≤ s) :
    Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v),
        (((X.restoration D hf).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)).away
          Periods.plane X.M').NormLe Periods.plane 8 X.M' X.u' s
            (K * X.eps ^ 6 * X.big ^ m) := by
  have hn2 : 2 ≤ n := by omega
  have h := (nominalStrengthDomain hI hS n Cl hn hc).and hn2
    (tailAtStrength hN n Cl s hn hc hs) (fun _ _ _ _ _ _ _ _ _ h => h) ?_
  rotate_left
  · intro m m' K K' X hx hm hK hKK h 𝕜 _ D e v hf d c hB
    exact (h 𝕜 D e v hf d c hB).mono (hx.error_le hm (by linarith) hKK (by positivity))
  refine h.mono hn2 ?_
  intro m K X _ _ ⟨hi, hnom⟩ 𝕜 _ D e v hf
  apply hnom 𝕜 D e v hf
  simpa only [RCLike.norm_ofReal] using hi

end SigmaModel.RawAway
