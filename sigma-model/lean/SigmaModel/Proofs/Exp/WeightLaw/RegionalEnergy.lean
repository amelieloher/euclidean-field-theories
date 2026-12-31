module

public import SigmaModel.Proofs.Exp.WeightLaw.EnergyVectors
public import SigmaModel.Proofs.Exp.WeightLaw.AffineRead

/-! # Entrywise energy bounds for a whole finite region at fixed scales (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- Common regional entry bounds. They apply to the quadratic and clipped energy data. -/
structure RegionalEntries (X : StepOn 𝕜 n G G') (K : ℝ) : Prop where
  one : 1 ≤ K
  c₀ : √X.S.c₀ ≤ K
  root : ∀ e f, ‖X.ker.root e f‖ ≤ K
  root' : ∀ e f, ‖X.ker.root' e f‖ ≤ K
  isoM : ∀ r s, ‖X.ker.isoM r s‖ ≤ K
  isoN : ∀ r s, ‖X.ker.isoN r s‖ ≤ K
  row : ∀ r x, ‖X.rowK r x‖ ≤ K

/-- Chosen directions, including a zero mean, have norm at most one. -/
theorem chosen_norm_le (X : StepOn 𝕜 n G G') (A : G' → Option Lattice)
    (q : Config G n) (Y : G') : ‖X.chosen A q Y‖ ≤ 1 := by
  unfold StepOn.chosen
  split
  · let a := X.g.mean fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)
    change ‖‖a‖⁻¹ • a‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖a‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  · simp

/-- The vector estimates apply uniformly in the physical spins and the draw choices. -/
theorem step_energy_vectors (X : StepOn ℝ n G G') (B : Finset G') (K : ℝ) (hK : 1 ≤ K) :
    ∃ A : ℝ, 1 ≤ A ∧ K ≤ A ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (Y : StepOn 𝕜 n G G'), Y.edges B = X.edges B →
      Y.T'.bondsIn B = X.T'.bondsIn B → Y.T'.plaquettesIn B = X.T'.plaquettesIn B →
      RegionalEntries Y K → 0 ≤ Y.u' →
      ∀ (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice) (clip : Bool),
      let D := Y.energyIn B clip q V (Y.chosen choice q)
      (∀ r, ‖D.X r‖ ≤ A) ∧ (∀ r, ‖D.X' r‖ ≤ A) ∧ (∀ y, ‖D.obs y‖ ≤ A) ∧
      (∀ r, ‖D.ζ r‖ ≤ A) ∧ (∀ r, ‖D.zw r‖ ≤ A) ∧ (∀ h, ‖D.Nζ h‖ ≤ A) := by
  classical
  obtain ⟨A,hA,hAK,h⟩ := energy_vectors_bound (I := X.edges B)
    (J := X.T'.bondsIn B) (Q := B) (H := (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B)
    (n := n) K hK
  refine ⟨A,hA,hAK,?_⟩
  intro 𝕜 _ Y he hb hp hY hu V q choice clip D
  rw [← he,← hb,← hp] at h
  apply h D hY.c₀ hu
  · exact fun e f => hY.root e f
  · exact fun e f => hY.root' e f
  · exact fun r s => hY.isoM _ _
  · exact fun r s => hY.isoN _ _
  · exact fun e => LocBonds.chord_le_two q _ _
  · exact fun e => LocBonds.chord_le_two V _ _
  · intro y
    change ‖(V y : Amb n)-Y.chosen choice q y‖ ≤ 2
    refine (norm_sub_le _ _).trans ?_
    have h := chosen_norm_le Y choice q y
    have hv : ‖(V y : Amb n)‖ = 1 := by simp
    linarith
  · intro f
    unfold D StepOn.energyIn
    dsimp only
    split
    · unfold Periods.mask
      split <;> norm_num
    · norm_num

end SigmaModel.WeightLaw
