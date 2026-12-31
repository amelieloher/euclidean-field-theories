module

public import SigmaModel.Statements.Step.RestoredDiskAssembly
public import SigmaModel.Proofs.Step.DiskReality.Raw
public import SigmaModel.Proofs.Step.DiskReality.Restore

/-! RestoredDiskReality (L2116–L2137, L6974–L7030).
The real input property is preserved by the literal update, including the two restrictions
by geometry. No scale estimate is needed for this property. -/

public section

namespace SigmaModel

open DiskReality

theorem RestoredDiskReality.proof : RestoredDiskReality.Stmt := by
  intro n Cl _ _
  refine ⟨0, 0, 0, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, ?_⟩
  intro W hW
  refine ⟨1, le_rfl, ?_⟩
  intro Kc hKc
  refine ⟨1, le_rfl, ?_⟩
  intro P hP
  refine ⟨0, ?_⟩
  intro H hH k hk X₀ hstep G G' _ _ D X r δ κ w hO e v hf
  dsimp only
  intro ht hb hReal
  obtain ⟨hvol, hFs, hKs, hF, hK⟩ := hReal
  have hplane := raw_fixed (X₀.onPlane D)
    (fun o P E V => Complex.conj_eq_iff_im.mpr (hFs o P E V))
    (fun P E V => Complex.conj_eq_iff_im.mpr (hKs P E V))
  have htorus := raw_fixed X
    (fun o P E V => Complex.conj_eq_iff_im.mpr (hF o P E V))
    (fun P E V => Complex.conj_eq_iff_im.mpr (hK P E V))
  let R := X₀.restoration D hf
  have hr : ∀ o P E V, (starRingEnd ℂ) (R.raw o P E V) = R.raw o P E V := hplane.1
  have hv : (starRingEnd ℂ) (X₀.volOut n D.vol) = X₀.volOut n D.vol := by
    simp [StepData.volOut, Complex.conj_eq_iff_im.mpr hvol]
  have hbulk := bulk_fixed R hr hv (X₀.onPlane D).coverOut hplane.2
  have hSmooth := smoothOn_fixed R hr X.T' X.smoothOut htorus.1
  have hCover := coverOn_fixed R hr X.T' X.smoothOut htorus.1 X.coverOut htorus.2
  refine ⟨Complex.conj_eq_iff_im.mp (strength_fixed R hr), fun small => ?_⟩
  refine ⟨Complex.conj_eq_iff_im.mp hbulk.1,
    fun o P E V => Complex.conj_eq_iff_im.mp (hbulk.2.1 o P E V),
    fun P E V => Complex.conj_eq_iff_im.mp (hbulk.2.2 P E V), ?_, ?_⟩
  · intro o P E V
    unfold splitRestoredTerms
    split
    · exact Complex.conj_eq_iff_im.mp (hSmooth o P E V)
    · simp
  · intro P E V
    unfold splitRestoredCover
    split
    · exact Complex.conj_eq_iff_im.mp (hCover P E V)
    · simp

end SigmaModel
