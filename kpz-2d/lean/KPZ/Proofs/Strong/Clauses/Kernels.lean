module

public import KPZ.Statements.Strong.Clauses.Kernels
import KPZ.Proofs.Strong.Clauses.KernelsShort
import KPZ.Proofs.Strong.Clauses.KernelsCut
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Closed.ScaledKernelEstimatesHolds

/-! # Paper 2, Lemma 8.2 (the rescaled kernels), with the weight `δ/3` and the `L^p` bound on `N_T`

(i) is the short-gain bound with the exponent `α = δ/3 ≤ δ/(2+2c_*)` (`short_bound_le`); (ii) is
the confinement with the `L^p` bounds on its radius (`cut_confinement_Lp`) and the convergence of
the error from Lemma 11.2 of the original paper (`scaled_kernel_estimates_holds`); (iii) is that Lemma 11.2.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Lemma 8.2 of paper 2**. -/
public theorem rescaledKernels : RescaledKernels.Stmt := by
  intro η Cw δ cStar G hCw hg p ε hp hε hε1
  have hδ := hg.1
  have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
  have hδ3 : δ / 3 ≤ δ / (2 + 2 * cStar) :=
    div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith [hg.2.2.1])
  obtain ⟨C₁, hC₁, hshort⟩ :=
    KernelClauses.short_bound_le periodicBoxBounds hCw hg (by positivity) hδ3 hp hε hε1
  obtain ⟨C₀, _, h₀⟩ := scaled_kernel_estimates_holds η Cw δ cStar G hCw hg p ε hp hε hε1
  refine ⟨max C₁ C₀, hC₁.trans_le (le_max_left _ _), fun S hS => ⟨?_, ?_, ?_⟩⟩
  · intro s τ hτ hτε
    dsimp only
    have hh := hshort S hS s τ hτ hτε
    refine ⟨hh.mono (fun _ hn => hn.1), limsup_le_of_le (h := hh.mono fun _ hn => hn.2.trans ?_)⟩
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ.le _))
  · intro M s u t hM hs ht
    obtain ⟨N, hN, hLp, hconf⟩ :=
      KernelClauses.cut_confinement_Lp periodicBoxBounds hCw hg hS hM hs ht
    obtain ⟨-, -, -, he⟩ := (h₀ S hS).2.1 M s u t hM hs ht
    obtain ⟨B, hB⟩ := hLp p hp
    exact ⟨N, hN, (limsup_le_of_le (h := hB)).trans_lt ENNReal.ofReal_lt_top, hconf, he⟩
  · intro M s t s' t' τ hM hst hst' ht hτε
    dsimp only
    have hh := ((h₀ S hS).2.2 M s t s' t' τ hM hst hst' ht hτε)
    have hτ : 0 ≤ τ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht
    refine ⟨hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (Real.rpow_nonneg hτ _)

end KPZ.Strong
