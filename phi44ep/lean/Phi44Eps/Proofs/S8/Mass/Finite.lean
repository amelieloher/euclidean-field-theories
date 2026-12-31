module

public import Phi44Eps.Statements.S8.ResponseStatements
import Phi44Eps.Proofs.S8.Mass.Compare
import Phi44Eps.Proofs.S8.Mass.Quartic
import Phi44Eps.Proofs.S8.Replica.Main
import Phi44Eps.Proofs.S8.Response.Main
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Insertion and bare mass for `g < ∞`

Paper `paper/phi44eps.tex`, line 2360, Lemma 8.2(i). `-∂_λ log χ_R = 𝒯(0)/χ_R`; the upper bound is `exists_diagonal_le`, the lower bound follows from e.crit.S (`exists_total_le`) and `exists_response_le`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open InsertionMass

/-- **Lemma 8.2(i), Insertion and bare mass** (line 2360). -/
theorem insertionAndMassQuartic : Phi44Eps.InsertionAndMass.partQuartic.Stmt := by
  filter_upwards [responseLowerBound] with Cw ⟨_, _, C₁, h⟩
  refine (h.and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono fun K _ ⟨⟨εs, hεs, h1⟩, ⟨_, hδ⟩, _, hK⟩ => ?_
  obtain ⟨A, hA, hS⟩ := exists_total_le hK
  obtain ⟨B, hB, hθ⟩ := exists_response_le hK C₁
  obtain ⟨C, hC, hdiag⟩ := exists_diagonal_le hK
  refine ⟨(B * (1 + A))⁻¹, by positivity, C, min εs (1 / 10), lt_min hεs (by norm_num), fun ε h0 hε g lam hgb hg R hR hw => ?_⟩
  have hp : IsFlowParam ε g lam := ⟨h0, (hε.trans_le (min_le_right _ _)).le, hgb⟩
  have hR0 : 0 < R := one_pos.trans_le (hK.trans hR)
  obtain ⟨hI, -, -, -, hu⟩ := h1 ε h0 (hε.trans_le (min_le_left _ _)) g lam hgb K.Rstar R le_rfl hR hw
  have w0 := hw K.Rstar ⟨le_rfl, hR⟩
  have w1 := hw R ⟨hR, le_rfl⟩
  have hX := hI.chi_pos
  have hd : HasDerivAt (fun l => cutChi ε g l R) (-pairSum ε g lam R 0) lam := (replicaDerivatives ε (range hp) g lam R hgb hR0 w1.chi_lt_top).2.2.2.2.2.1 hg
  refine ⟨hI, hd.differentiableAt, ?_⟩
  rw [(hd.log hX.ne').deriv, neg_div, neg_neg]
  have hT := pairSum_nonneg hp hR0 w1.chi_lt_top 0
  have hG : 1 ≤ 1 + g.toReal := le_add_of_nonneg_right ENNReal.toReal_nonneg
  constructor
  · have h2 := hθ ε g lam R hp hR w1.chi_lt_top hX hu
    have h3 := (hS ε g lam R hp hg hR w0.chi_lt_top (w0.mass.trans hδ) w1.chi_lt_top (w1.mass.trans hδ)).2
    have h4 : response ε g lam R K.Rstar * cutChi ε g lam R ≤ B * (1 + A) * (1 + g.toReal) * pairSum ε g lam R 0 := by
      refine h2.trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB.le
      have h5 := mul_le_mul_of_nonneg_right hG hT
      linarith only [h3, h5]
    rw [← mul_inv, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hX]
    linarith only [h4]
  · rw [div_le_iff₀ hX, mul_assoc]
    exact hdiag ε g lam R hp hR w1.chi_lt_top hX

end Phi44Eps.Proofs
