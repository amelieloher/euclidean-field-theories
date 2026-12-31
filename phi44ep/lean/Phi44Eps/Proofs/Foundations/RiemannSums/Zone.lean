module

public import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
public import Phi44Eps.Proofs.Foundations.RiemannSums.Cells

/-!
# Momenta of the torus as points of the unit torus

The momentum `2πk/N` is sent to the corner `k/N mod 1` (`momentumQuotient_torusMomentum`), integrals over two copies of the Brillouin zone are integrals over the
product of two unit tori (`setIntegral_brillouinZone_prod_comp`), and the symbol of the Laplacian is a continuous function on the unit torus (`exists_lapSymbol_lift`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.RiemannSums

open Phi44Eps.Proofs.Fourier

theorem momentumQuotient_torusMomentum {N : ℕ} [NeZero N] (k : TorusSite N) : momentumQuotient (torusMomentum k) = gridPoint k := by
  funext i
  rw [momentumQuotient, gridPoint, ZMod.toAddCircle_apply]
  congr 1
  have : torusMomentum k i = 2 * Real.pi * ((k i).val : ℝ) / N := rfl
  rw [this, mul_div_assoc, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

theorem momentumQuotient_add (p q : Space) : momentumQuotient (p + q) = momentumQuotient p + momentumQuotient q := by
  funext i
  simp [momentumQuotient, add_div]

/-- Integrals over two copies of the zone of functions on the product of two unit tori. -/
theorem setIntegral_brillouinZone_prod_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) → E} (hG : StronglyMeasurable G) :
    ∫ p in brillouinZone ×ˢ brillouinZone, G (momentumQuotient p.1, momentumQuotient p.2) = (2 * Real.pi) ^ 6 • ∫ t, G t := by
  have hq := measurable_momentumQuotient
  have hmap : ((volume : Measure (Space × Space)).restrict (brillouinZone ×ˢ brillouinZone)).map (Prod.map momentumQuotient momentumQuotient) =
      ENNReal.ofReal ((2 * Real.pi) ^ 6) • (volume : Measure (UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3))) := by
    have hpi : (0 : ℝ) ≤ (2 * Real.pi) ^ 3 := by positivity
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.map_prod_map _ _ hq hq, map_momentumQuotient,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul hpi, ← pow_add, ← Measure.volume_eq_prod]
  have h := integral_map (μ := (volume : Measure (Space × Space)).restrict (brillouinZone ×ˢ brillouinZone))
    (hq.prodMap hq).aemeasurable (f := G) hG.aestronglyMeasurable
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  exact h.symm

theorem continuous_lapSymbol : Continuous lapSymbol := by
  unfold lapSymbol
  fun_prop

theorem lapSymbol_nonneg (p : Space) : 0 ≤ lapSymbol p :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _))

/-- The symbol of the Laplacian as a continuous function on the unit torus. -/
theorem exists_lapSymbol_lift :
    ∃ ℓ : C(UnitAddTorus (Fin 3), ℝ), (∀ p, ℓ (momentumQuotient p) = lapSymbol p) ∧ ∀ t, 0 ≤ ℓ t := by
  obtain ⟨ℓ, hℓ⟩ := exists_continuous_lift continuous_lapSymbol fun p z => by
    have h (i : Fin 3) : (p + (2 * Real.pi) • siteToSpace z) i = p i + z i * (2 * Real.pi) := by simp [siteToSpace, mul_comm]
    simp only [lapSymbol, h, Real.cos_add_int_mul_two_pi]
  refine ⟨ℓ, hℓ, fun t => ?_⟩
  obtain ⟨p, rfl⟩ := momentumQuotient_surjective t
  rw [hℓ]
  exact lapSymbol_nonneg p

end Phi44Eps.Proofs.RiemannSums
