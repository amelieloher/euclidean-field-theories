module

public import SigmaModel.Proofs.Step.Structure.Prepared
public import SigmaModel.Proofs.Step.Structure.Translation
public import SigmaModel.Proofs.Step.Structure.SmallTransport

/-! Restored agreement for the smooth family (L2108–L2114, L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

/-- The raw-minus-counter family agrees on every small key, before gathering. -/
theorem difference_agrees [Nonempty (Sph n)] (X₀ : StepData) (D : BulkPart 𝕜 n)
    (X : StepOn 𝕜 n G G') {r : ℕ} {w : ℝ} (hP : Prepared X₀ D X r w)
    (e v : Amb n) (hf : IsFrame e v) :
    let R := X₀.restoration D hf
    (⟨0, R.raw - R.counter, 0⟩ : BulkPart 𝕜 n).Agrees X.T' w
      (X.smoothOut - X.T'.foldTerms R.counter) 0 := by
  let R := X₀.restoration D hf
  obtain ⟨⟨N, hcounter⟩, _, _⟩ := hP.counter e v hf
  have htrans := counter_translate R (fun a Y P E V =>
    (hP.raw.cov.translate a Y P E V).1)
  have hw' : 2 < w := by linarith [hP.period, Nat.cast_nonneg (α := ℝ) X₀.M']
  change (⟨0, R.raw - R.counter, 0⟩ : BulkPart 𝕜 n).Agrees X.T' w
    (X.smoothOut - X.T'.foldTerms R.counter) 0
  intro P E hs he V
  refine ⟨?_, rfl⟩
  intro Y hY
  change X.smoothOut (X.T'.proj Y) (P.image X.T'.proj) (E.image X.T'.projEdge) V -
    X.T'.foldTerms R.counter (X.T'.proj Y) (P.image X.T'.proj) (E.image X.T'.projEdge) V =
      R.raw Y P E (fun x => V (X.T'.proj x)) - R.counter Y P E (fun x => V (X.T'.proj x))
  rw [(hP.raw.agrees P E hs he V).1 Y hY,
    fold_small X.T' hcounter htrans hw' hP.long hs hY he]
  rfl

/-- Gathering preserves the preceding exact agreement. -/
theorem smooth_agrees [Nonempty (Sph n)] (X₀ : StepData) (D : BulkPart 𝕜 n)
    (X : StepOn 𝕜 n G G') {r : ℕ} {w : ℝ} (hP : Prepared X₀ D X r w)
    (e v : Amb n) (hf : IsFrame e v) :
    let R := X₀.restoration D hf
    (⟨0, R.smoothOn Periods.plane R.raw, 0⟩ : BulkPart 𝕜 n).Agrees X.T' w
      (R.smoothOn X.T' X.smoothOut) 0 := by
  let R := X₀.restoration D hf
  obtain ⟨⟨N, hc⟩, _, _⟩ := hP.counter e v hf
  have hfold := (FoldTermBound.proof 𝕜 n G' X.T' r R.M R.u 0 N R.counter
    hP.threshold le_rfl hc).1
  have hf' := ((TermFamily.isRegular_iff _).mp hP.raw.smooth).2.1.sub
    ((TermFamily.isRegular_iff _).mp hfold).2.1
  have hh := ((TermFamily.isRegular_iff _).mp hP.plane.smooth).2.1.sub
    ((TermFamily.isRegular_iff _).mp hc).2.1
  have h := gather_agrees X.T' hP.period hP.long hf' hh
    (difference_agrees X₀ D X hP e v hf)
  change (⟨0, R.smoothOn Periods.plane R.raw, 0⟩ : BulkPart 𝕜 n).Agrees X.T' w
    (R.smoothOn X.T' X.smoothOut) 0
  unfold Restoration.smoothOn
  rw [Periods.foldTerms_plane]
  exact h

theorem restoredAgreement_smooth (hLog : ExpLogDisk.Stmt) (hRaw : RawStructure.Stmt)
    (hE : EnergyTerms.Stmt) (hN : NominalTerms.Stmt) : RestoredAgreement.At false := by
  intro n Cl hn hCl
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine Uniformly.mono (by omega) (prepared hLog hRaw hE hN n Cl hn hCl) ?_
  intro _ _ X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO e v hf
  exact smooth_agrees X₀ D X (H 𝕜 G G' D X r δ κ w hO) e v hf

end SigmaModel.StepRestoration
