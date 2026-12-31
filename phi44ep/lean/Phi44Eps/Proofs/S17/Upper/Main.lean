module

public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Statements.S17.SharpJunction
public import Phi44Eps.Statements.S17.FastPart
import Phi44Eps.Proofs.S17.Upper.CellDerivative
import Phi44Eps.Proofs.S17.Upper.InputsExist
import Phi44Eps.Proofs.S17.Upper.LongCell
import Phi44Eps.Proofs.S17.Upper.Masses
import Phi44Eps.Proofs.S17.Upper.Scales
import Phi44Eps.Proofs.S17.Upper.ShortCell

/-!
# The remainder in one cell (e.junc.cell)

Paper `paper/phi44eps.tex`, line 7422, Steps 3 and 4 of the proof of Proposition 17.8 (lines 7430–7476). The order of the constants: `c₁`, then the constants of e.junc.near and the exponents of
Lemma 17.7 and Proposition 17.6(iii), then `k`, `Λ`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

open Upper

/-- **The remainder in one cell** (`Phi44Eps.UpperJunctionCell.Stmt`, e.junc.cell, line 7422). Proposition 17.6(i) is not used. -/
theorem upperJunctionCell_of (h1 : Phi44Eps.FastPartAtLongLengths.Stmt) (h2 : Phi44Eps.SharpLowerJunction.partFast.Stmt) (_h3 : Phi44Eps.SharpLowerJunction.partResponse.Stmt) :
    Phi44Eps.UpperJunctionCell.Stmt := by
  intro K
  obtain ⟨c, ⟨C₁, C₂, hI⟩, ⟨Cl, hl⟩, ⟨Cf, hf⟩⟩ := ((exists_cellInputs K).and ((h1 K).and (h2 K))).exists
  refine ((hI (max Cl Cf)).and (hl.and hf)).mono ?_
  rintro J M Rmax ⟨I, L, F⟩ T κ hT hg h u x₀ hsize hu hsupp R s hs
  have hΛ0 := I.Λ_pos
  have hΛ1 := I.one_le
  have hs₀ := I.two_le
  obtain ⟨hκ, -, hℓ4, hℓt, -⟩ := scales I.adm (by linarith only [I.k_large]) hΛ1 hg
  have hs0 : 0 < s := by linarith only [hs₀, hs.1]
  have hs1 : M.s₀ < s := by linarith only [hs₀, hs.1]
  have hℓ0 : 0 < M.length (.ofReal T) κ := by linarith only [hs₀, hℓ4]
  have ht0 : 0 < M.slowLength J T κ := hℓ0.trans_le hℓt
  have hstar (b' : M.Fld) : 0 ≤ starNormSq (c / 8) R x₀ b' := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine ⟨(cellDerivative I.adm J T hκ hs1 hs.2 h u).1, ?_⟩
  rcases le_total s (M.slowLength J T κ) with hst | hst
  · refine (short_cell I hT hg hsize hu hsupp (fun b' hb' => (F T κ hT hg h b' x₀ hsize hb').2.trans ?_) hs.1 hst).trans_eq ?_
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ1 ?_) (Real.rpow_nonneg hℓ0.le _)) (hstar b')
      linarith only [le_max_right Cl Cf]
    · rw [min_eq_right ((div_le_one ht0).2 hst), mul_assoc (J.Λ ^ (-5 : ℝ) * _)]
  · have hw := (cell_wave I hT hg hu hsupp).1
    obtain ⟨L1, L2⟩ := L T κ hT hg h (M.cellWave J T κ u) x₀ hsize hw s ⟨hst, hs.2⟩
    refine (long_cell I hT hg hsize hu hsupp hst hs.2 L1 (L2.trans (ENNReal.ofReal_le_ofReal ?_))).trans_eq ?_
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ1 ?_) (Real.rpow_nonneg hℓ0.le _)) (hstar _)
      linarith only [le_max_left Cl Cf]
    · rw [min_eq_left ((one_le_div ht0).2 hst), Real.one_rpow, mul_one, mul_assoc (J.Λ ^ (-5 : ℝ))]

end Phi44Eps.Proofs
