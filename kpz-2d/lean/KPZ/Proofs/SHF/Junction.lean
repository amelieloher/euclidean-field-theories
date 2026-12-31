module

public import KPZ.Statements.SHF.Junction
import KPZ.Proofs.SHF.Junction.Reveal
import KPZ.Proofs.SHF.Junction.Fine
import KPZ.Proofs.SHF.Junction.Profile
import KPZ.Proofs.Closed.RemovalPartRatio

/-!
# Theorem 3.1 of the SHF paper (`t.junction`)

Proofs of the five parts of `KPZ.SHF.Junction.Stmt` (`paper-shf/sections/03-junction.tex`,
Theorem 3.1):
* the mean and the fine bound (e.junction.fine): `junction_partMean`, `junction_partFine`
  (`Junction/Fine.lean`);
* the moments of `Λ_J` (e.Lambda.moments): `junction_partProfile` (`Junction/Profile.lean`);
* the junction estimate (e.junction): the fine bound and the first moment of `Λ_J`;
* the inverse moments: Lemma 8.5 of the original paper (`KPZ.removal_partRatio`) with the factor `G = 1`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem 3.1, the junction estimate** (e.junction): `E[(Ξ-1)² | F_J] ≤ C / (1 + log(2/ς))`. -/
public theorem junction_partCoarse : Junction.partCoarse.Stmt := by
  intro η V' hV
  obtain ⟨C, hC, hfine⟩ := junction_partFine η V' hV
  obtain ⟨C₁, hC₁, hprof⟩ := junction_partProfile η V' hV 1 one_pos
  refine ⟨C * C₁, mul_pos hC hC₁, ?_⟩
  intro d v hw l hl hdl Ω mΩ P _ ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗 hνH hExt hInd
    hmass B hB
  have hB' : MeasurableSet[𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ)] B :=
    (le_sup_left : 𝓗.1 ≤ _) B hB
  have h1 := hfine d v hw l hl hdl Ω P ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗 hνH hExt
    hInd hmass B hB'
  have h2 := hprof d v hw l hl hdl Ω P ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗 hνH hExt
    hInd hmass B hB
  simp only [ENNReal.rpow_one] at h2
  have hL : 0 < 1 + Real.log (4 / (b - a)) := by
    have : 0 ≤ Real.log (4 / (b - a)) :=
      Real.log_nonneg ((one_le_div (by linarith)).2 hD4)
    linarith
  refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hC.le hL.le)]
  congr 2
  ring

/-- **Theorem 3.1, the inverse moments**: `E[Ξ^{-p} | F_J] ≤ C(p)`. -/
public theorem junction_partInverse : Junction.partInverse.Stmt := by
  intro η V' hV p hp
  obtain ⟨C, hC, hratio⟩ := KPZ.removal_partRatio η V' hV p hp
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl hdl Ω mΩ P _ ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗 hνH hExt hInd
    hmass B hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hpos⟩ :=
    junction_reveal hξ η hw.d_pos hw.v_pos hdl hst hI ν hsa hab hbt 𝓗 hνH hExt hInd hmass
  have hI1 : ∀ᵐ ω ∂P, pathMass η d v ξ I s t ν 1 ω ≠ 0 ∧ pathMass η d v ξ I s t ν 1 ω ≠ ⊤ := by
    filter_upwards [hpos] with ω hω
    rw [← mass_eq_pathMass]
    exact ⟨hω.1, hω.2.1⟩
  have hI2 : ∀ᵐ ω ∂P, pathMass η d v ξ (I \ middleHalf a b) s t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ (I \ middleHalf a b) s t ν 1 ω ≠ ⊤ := by
    filter_upwards [hpos] with ω hω
    rw [← mass_eq_pathMass]
    exact ⟨hω.2.2.1, hω.2.2.2⟩
  have h := hratio d v hw l hl hdl Ω P ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗 hνH hExt
    hInd 1 (Or.inl rfl) hI1 hI2 B hB
  rw [mass_eq_pathMass, mass_eq_pathMass]
  exact (lintegral_mono fun ω => le_add_self).trans h

/-- **Theorem 3.1 (`t.junction`)** of the SHF paper, all parts. -/
public theorem junction : Junction.Stmt :=
  ⟨junction_partMean, junction_partFine, junction_partCoarse, junction_partProfile,
    junction_partInverse⟩

end KPZ.SHF
