module

public import SigmaModel.Statements.Del.Profiles
public import SigmaModel.Proofs.Hist.Rotation.Invariance
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# DelInsertionFinite
P2:L6268. The unnormalised insertion cost is finite for bounded tests.
-/

public section

namespace SigmaModel

open Del Hist MeasureTheory
open scoped ENNReal

theorem DelInsertionFinite.proof : DelInsertionFinite.Stmt := by
  intro ψ _ frame _ D s _ _ R _ _ μ _ f _ hf faces
  obtain ⟨K, _, hK⟩ := hf
  have hdiff (x y : Spins R 3) : ‖f x - f y‖ ^ 2 ≤ (K + K) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hK x) (hK y))) 2
  let B : ℝ≥0∞ := ∫⁻ _ : Sph 2, ENNReal.ofReal ((K + K) ^ 2) ∂sphUnif 2
  have hB : B < ⊤ := lintegral_const_lt_top ENNReal.ofReal_ne_top
  have haverage (p : Site R R) (q : Spins R 3) :
      (∑ sign : Fin 2, ∫⁻ v, ENNReal.ofReal
        (‖f (insertionMap ψ (D*s) s frame p (baseSite D s p) v sign q) - f q‖ ^ 2)
        ∂sphUnif 2) / 2 ≤ (B + B) / 2 := by
    gcongr
    rw [Fin.sum_univ_two]
    exact add_le_add
      (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (hdiff _ _))
      (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (hdiff _ _))
  unfold insertionCostOn
  apply ENNReal.sum_lt_top.mpr
  intro p _
  exact (lintegral_mono (haverage p)).trans_lt
    (lintegral_const_lt_top (ENNReal.div_lt_top (ENNReal.add_lt_top.mpr ⟨hB, hB⟩).ne
      (by norm_num)).ne)

end SigmaModel
