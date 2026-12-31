module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S9.LinearLoss.Truncate
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.LateLaw.Rotate
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S1314.SpecificHeat.JetMass

/-!
# Solutions of the linear equation as jets

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5381–5395). At a fixed length a solution of e.therm.linear has the properties that the expansion of Step 4 uses (`isGoodJet_of_solution`), the combinations `a T - b F` have them too
(`isGoodJet_sub`), the first derivative of an even function vanishes at zero, and the second one at zero depends on the difference of two sites only.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open LinearLoss

variable {ε R : ℝ} {g : ℝ≥0∞} {lam : ℝ}

theorem isGoodJet_of_solution {T : ℝ → SourceJet} {r R₁ : ℝ} (h : IsSourceSolution ε g lam T r R₁) (hr : 1 ≤ r) (hR : R ∈ Set.Ico r R₁) : IsGoodJet ε R (T R) where
  one_le := hr.trans hR.1
  jet := h.jet R hR
  isLocal := h.isLocal R hR
  norm l hl := by
    obtain ⟨M, hM, h1⟩ := h.norm_bdd l hl R hR.2
    exact (h1 R ⟨hR.1, le_rfl⟩).trans_lt hM

theorem isGoodJet_sub {T F : SourceJet} (hT : IsGoodJet ε R T) (hF : IsGoodJet ε R F) (a b : ℝ) : IsGoodJet ε R fun l h q => a * T l h q - b * F l h q := by
  have hs (T : SourceJet) (hT : IsGoodJet ε R T) (a : ℝ) : IsSourceJet fun l h q => a * T l h q := by
    refine ⟨fun l hl f hf q hq σ => ?_, fun l hl f hf q hq i u v b c hu hv => ?_, fun l hl f hf q hq q' hq' => (hT.jet.deriv l hl f hf q hq q' hq').const_mul a⟩
    · rw [hT.jet.symm l hl f hf q hq σ]
    · rw [hT.jet.linear l hl f hf q hq i u v b c hu hv]
      ring
  have h1 := hs T hT a
  have h2 := hs F hF b
  refine ⟨hT.one_le, ⟨fun l hl f hf q hq σ => ?_, fun l hl f hf q hq i u v b' c hu hv => ?_, fun l hl f hf q hq q' hq' => ?_⟩, fun ψ hψ l hl f hf q hq => ?_, fun l hl => ?_⟩
  · rw [hT.jet.symm l hl f hf q hq σ, hF.jet.symm l hl f hf q hq σ]
  · rw [hT.jet.linear l hl f hf q hq i u v b' c hu hv, hF.jet.linear l hl f hf q hq i u v b' c hu hv]
    ring
  · exact (h1.deriv l hl f hf q hq q' hq').sub (h2.deriv l hl f hf q hq q' hq')
  · exact ((hT.isLocal ψ hψ l hl f hf q hq).const_mul a).sub ((hF.isLocal ψ hψ l hl f hf q hq).const_mul b)
  · have e : jetForm ε R (fun l h q => a * T l h q - b * F l h q) l = jetForm ε R (fun l h q => a * T l h q) l - jetForm ε R (fun l h q => b * F l h q) l := rfl
    rw [jetNorm, e]
    refine (LateFixed.formNorm_sub_le _ (measurable_jetSup (T := fun l h q => a * T l h q) hT.one_le fun h hh => h1.linear l hl h hh)).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact (GrowthRate.jetNorm_mul R a T l).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hT.norm l hl))
    · exact (GrowthRate.jetNorm_mul R b F l).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF.norm l hl))

theorem order_one_zero {T : SourceJet} (h : IsEvenJet T) (q : Fin 1 → Field) (hq : ∀ i, (q i).support.Finite) : T 1 0 q = 0 := by
  have h0 : IsSource (0 : Field) := ⟨0, fun x => by simp⟩
  have := h 1 le_rfl 0 h0 q hq
  rw [neg_zero, pow_one] at this
  linarith

theorem pair_shift {T : SourceJet} (h : IsInvariantJet T) (x y : Site) : T 2 0 ![Pi.single x 1, Pi.single y 1] = T 2 0 ![Pi.single 0 1, Pi.single (y - x) 1] := by
  have h0 : IsSource (0 : Field) := ⟨0, fun x => by simp⟩
  have hq : ∀ i, ((![Pi.single 0 1, Pi.single (y - x) 1] : Fin 2 → Field) i).support.Finite := by
    intro i
    fin_cases i
    · exact (Set.finite_singleton (0 : Site)).subset (Pi.support_single_subset)
    · exact (Set.finite_singleton (y - x)).subset (Pi.support_single_subset)
  rw [← h x 2 one_le_two 0 h0 _ hq]
  congr 1
  funext i
  fin_cases i
  · funext z
    simp [Pi.single_apply, sub_eq_zero]
  · funext z
    simp [Pi.single_apply]

end Phi44Eps.Proofs.SpecificHeat
