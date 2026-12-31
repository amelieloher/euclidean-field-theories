module

public import KPZ.Statements.Sec11.Kernels
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec11.Kernels.CutLimit

/-! Lemma 11.2, estimates for the rescaled two-ended kernels. -/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 11.2 follows from the torus box estimate and the uniform growth balances. -/
public theorem scaled_kernel_estimates_holds_of (h : PeriodicBoxBounds.Stmt) :
    scaled_kernel_estimates.Stmt := by
  intro η Cw δ cStar G hCw hg p ε hp hε hε1
  obtain ⟨C₁, hC₁, hshort⟩ := KernelEstimates.short_bound h hCw hg hp hε hε1
  obtain ⟨C₂, _, hmod⟩ := KernelEstimates.modulus_bound h hCw hg hp hε hε1
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro S hS
  refine ⟨?_, ?_, ?_⟩
  · intro s τ hτ hτε
    dsimp only
    have hh := hshort S hS s τ hτ hτε
    refine ⟨hh.mono (fun _ hn => hn.1), limsup_le_of_le (h := hh.mono fun _ hn => hn.2.trans ?_)⟩
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ.le _))
  · intro M s u t hM hs ht
    obtain ⟨N, hN, ha, he⟩ := KernelEstimates.cut_limit h hCw hg hS hM hs ht
    exact ⟨N, hN, ha, he⟩
  · intro M s t s' t' τ hM hst hst' ht hτε
    dsimp only
    have hh := hmod S hS M s t s' t' τ hM hst hst' ht hτε
    have hτ : 0 ≤ τ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht
    refine ⟨hh.mono (fun _ hn => hn.1), limsup_le_of_le (h := hh.mono fun _ hn => hn.2.trans ?_)⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      (Real.rpow_nonneg hτ _))

end KPZ
