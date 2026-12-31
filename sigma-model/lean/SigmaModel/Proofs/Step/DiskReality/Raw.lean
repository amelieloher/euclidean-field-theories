module

public import SigmaModel.Defs.Exp.Weight
public import SigmaModel.Proofs.Step.DiskReality.ComplexClosure

/-! Reality of the raw families in RestoredDiskReality (L6974–L6988, L7030).
The fixed geometric tests and the real sampling law allow conjugation through all integrals. -/

public section

open MeasureTheory

namespace SigmaModel.DiskReality

variable {n : ℕ} {G G' Λ : Type} [AddCommGroup G] [AddCommGroup G']

private theorem powerPart_fixed (r : Fin 3) {w : ℂ} (hw : (starRingEnd ℂ) w = w) :
    (starRingEnd ℂ) (StepOn.powerPart r w) = StepOn.powerPart r w := by
  classical
  unfold StepOn.powerPart
  split
  · exact hw
  · split <;> simp [map_div₀, map_pow, conj_normedExp, Complex.conj_ofNat, hw]

variable (X : StepOn ℂ n G G')

private theorem expo_fixed (hF : ∀ o P E V, (starRingEnd ℂ) (X.F o P E V) = X.F o P E V)
    (s : StepState n G G') (κ : TermKind) (o : G') (P : Finset G') :
    (starRingEnd ℂ) (X.expo s κ o P) = X.expo s κ o P := by
  classical
  cases κ
  case loc =>
    simp only [StepOn.expo]
    split <;> simp
  case smooth =>
    simp [StepOn.expo, StepOn.smoothExp, map_sum, hF]
  all_goals simp [StepOn.expo]

private theorem factor_fixed
    (hF : ∀ o P E V, (starRingEnd ℂ) (X.F o P E V) = X.F o P E V)
    (hK : ∀ P E V, (starRingEnd ℂ) (X.K P E V) = X.K P E V)
    (s : StepState n G G') (l : StepLabel G G') :
    (starRingEnd ℂ) (X.factor s l) = X.factor s l := by
  cases l <;> simp [StepOn.factor, hK, powerPart_fixed, expo_fixed X hF]

private theorem integrand_fixed
    (hF : ∀ o P E V, (starRingEnd ℂ) (X.F o P E V) = X.F o P E V)
    (hK : ∀ P E V, (starRingEnd ℂ) (X.K P E V) = X.K P E V)
    (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n)
    (A : G' → Option Lattice) (q : Config G n) :
    (starRingEnd ℂ) (X.integrand B C V A q) = X.integrand B C V A q := by
  simp [StepOn.integrand, map_prod, factor_fixed X hF hK]

private theorem weight_fixed
    (hF : ∀ o P E V, (starRingEnd ℂ) (X.F o P E V) = X.F o P E V)
    (hK : ∀ P E V, (starRingEnd ℂ) (X.K P E V) = X.K P E V)
    (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n) :
    (starRingEnd ℂ) (X.weightIn B C V) = X.weightIn B C V := by
  classical
  unfold StepOn.weightIn
  split
  · simp [map_sum, conj_integral, integrand_fixed X hF hK]
  · simp

variable (S : Selections ℂ n G' Λ) (T : Periods G') (u : ℝ)

omit [AddCommGroup G'] in
private theorem tupleWeight_fixed
    (h : ∀ C V, (starRingEnd ℂ) (S.weight C V) = S.weight C V)
    (c : Bg.Polymer.Tuple (Finset Λ)) (V : Config G' n) :
    (starRingEnd ℂ) (S.tupleWeight c V) = S.tupleWeight c V := by
  simp [Selections.tupleWeight, map_prod, h]

private theorem smoothSummand_fixed
    (h : ∀ C V, (starRingEnd ℂ) (S.weight C V) = S.weight C V)
    (sel : Bg.Polymer.Tuple (Finset Λ) → Prop) (o : G') (P : Finset G')
    (E : Finset (EdgeOf G')) (c : Bg.Polymer.Tuple (Finset Λ)) (V : Config G' n) :
    (starRingEnd ℂ) (S.smoothSummand T sel o P E c V) = S.smoothSummand T sel o P E c V := by
  classical
  unfold Selections.smoothSummand
  split <;> simp [tupleWeight_fixed S h]

private theorem smoothOut_fixed
    (h : ∀ C V, (starRingEnd ℂ) (S.weight C V) = S.weight C V)
    (o : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n) :
    (starRingEnd ℂ) (S.smoothOut T u o P E V) = S.smoothOut T u o P E V := by
  classical
  unfold Selections.smoothOut Selections.smoothPart
  split <;> simp [Complex.conj_tsum, smoothSummand_fixed S T h]

private theorem corr_fixed
    (h : ∀ C V, (starRingEnd ℂ) (S.weight C V) = S.weight C V)
    (l : Selections.CorrKey G') (V : Config G' n) :
    (starRingEnd ℂ) (S.corr T u l V) = S.corr T u l V := by
  classical
  simp only [Selections.corr, map_sub, map_one, conj_normedExp]
  split <;> simp [map_sum, smoothOut_fixed S T u h]

private theorem member_fixed
    (h : ∀ C V, (starRingEnd ℂ) (S.weight C V) = S.weight C V)
    (C : Finset Λ) (V : Config G' n) :
    (starRingEnd ℂ) (S.member T u C V) = S.member T u C V := by
  classical
  unfold Selections.member
  split <;> simp [h]

private theorem coverSummand_fixed
    (h : ∀ C V, (starRingEnd ℂ) (S.weight C V) = S.weight C V)
    (P : Finset G') (J : Finset (EdgeOf G')) (D : Finset (Selections.CorrKey G' ⊕ Finset Λ))
    (V : Config G' n) :
    (starRingEnd ℂ) (S.coverSummand T u P J D V) = S.coverSummand T u P J D V := by
  classical
  unfold Selections.coverSummand
  split
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro x _
    cases x <;> simp [corr_fixed S T u h, member_fixed S T u h]
  · simp

private theorem coverOut_fixed
    (h : ∀ C V, (starRingEnd ℂ) (S.weight C V) = S.weight C V)
    (P : Finset G') (J : Finset (EdgeOf G')) (V : Config G' n) :
    (starRingEnd ℂ) (S.coverOut T u P J V) = S.coverOut T u P J V := by
  simp [Selections.coverOut, Complex.conj_tsum, coverSummand_fixed S T u h]

theorem raw_fixed
    (hF : ∀ o P E V, (starRingEnd ℂ) (X.F o P E V) = X.F o P E V)
    (hK : ∀ P E V, (starRingEnd ℂ) (X.K P E V) = X.K P E V) :
    (∀ o P E V, (starRingEnd ℂ) (X.smoothOut o P E V) = X.smoothOut o P E V) ∧
    (∀ P E V, (starRingEnd ℂ) (X.coverOut P E V) = X.coverOut P E V) := by
  have hw : ∀ C V, (starRingEnd ℂ) (X.selections.weight C V) = X.selections.weight C V :=
    fun C V => weight_fixed X hF hK _ C V
  exact ⟨smoothOut_fixed X.selections X.T' X.u' hw, coverOut_fixed X.selections X.T' X.u' hw⟩

end SigmaModel.DiskReality
