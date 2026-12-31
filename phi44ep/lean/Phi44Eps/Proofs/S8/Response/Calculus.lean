module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The derivatives in `R` and in `s` may be exchanged

Paper `paper/phi44eps.tex`, line 2327: "the equations of Proposition 7.1 hold for every small `s`, and we can differentiate them". The function is of class `C²` on a rectangle `[a,b] × [0,s₁]`, and the
derivative in `s` is taken at the side `s = 0`.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace Phi44Eps.Proofs.InsertionResponse

variable {F : ℝ × ℝ → ℝ} {a b s₁ R : ℝ}

private theorem slice_s (hs : 0 < s₁) {G : ℝ × ℝ → ℝ} {G' : ℝ × ℝ →L[ℝ] ℝ} {r : ℝ} (hr : r ∈ Icc a b)
    (h : HasFDerivWithinAt G G' (Icc a b ×ˢ Icc 0 s₁) ((r, 0) : ℝ × ℝ)) : HasDerivWithinAt (fun s => G (r, s)) (G' (0, 1)) (Ici 0) 0 := by
  have h1 : HasDerivWithinAt (fun s : ℝ => (r, s)) ((0 : ℝ), (1 : ℝ)) (Icc 0 s₁) 0 := (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  have h2 : MapsTo (fun s : ℝ => (r, s)) (Icc 0 s₁) (Icc a b ×ˢ Icc 0 s₁) := fun s hs' => ⟨hr, hs'⟩
  exact (h.comp_hasDerivWithinAt (0 : ℝ) h1 h2).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs)

private theorem slice_r {G : ℝ × ℝ → ℝ} {G' : ℝ × ℝ →L[ℝ] ℝ} {s : ℝ} (hs : s ∈ Icc 0 s₁) (hR : R ∈ Ioo a b)
    (h : HasFDerivWithinAt G G' (Icc a b ×ˢ Icc 0 s₁) (R, s)) : HasDerivAt (fun r => G (r, s)) (G' (1, 0)) R := by
  have h1 : HasDerivWithinAt (fun r : ℝ => (r, s)) ((1 : ℝ), (0 : ℝ)) (Icc a b) R := (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have h2 : MapsTo (fun r : ℝ => (r, s)) (Icc a b) (Icc a b ×ˢ Icc 0 s₁) := fun r hr => ⟨hr, hs⟩
  exact (h.comp_hasDerivWithinAt R h1 h2).hasDerivAt (Icc_mem_nhds hR.1 hR.2)

/-- The derivative in `s` at `s = 0`. -/
theorem hasDerivWithinAt_slice (hs : 0 < s₁) (hF : ContDiffOn ℝ 2 F (Icc a b ×ˢ Icc 0 s₁)) {r : ℝ} (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun s => F (r, s)) (fderivWithin ℝ F (Icc a b ×ˢ Icc 0 s₁) (r, 0) (0, 1)) (Ici 0) 0 :=
  slice_s hs hr (hF.differentiableOn (by norm_num) (r, 0) ⟨hr, le_rfl, hs.le⟩).hasFDerivWithinAt

/-- The derivative in `R` at an interior point. -/
theorem hasDerivAt_slice {s : ℝ} (hs : s ∈ Icc 0 s₁) (hR : R ∈ Ioo a b) (hF : DifferentiableWithinAt ℝ F (Icc a b ×ˢ Icc 0 s₁) (R, s)) :
    HasDerivAt (fun r => F (r, s)) (fderivWithin ℝ F (Icc a b ×ˢ Icc 0 s₁) (R, s) (1, 0)) R := slice_r hs hR hF.hasFDerivWithinAt

/-- **The derivatives in `R` and in `s` may be exchanged**, at `s = 0` and at an interior point `R` of the interval of lengths. -/
theorem exchange_derivatives (hs : 0 < s₁) (hF : ContDiffOn ℝ 2 F (Icc a b ×ˢ Icc 0 s₁)) (hR : R ∈ Ioo a b) {h : ℝ → ℝ}
    (hh : ∀ᶠ s in 𝓝[≥] (0 : ℝ), HasDerivAt (fun r => F (r, s)) (h s) R) :
    DifferentiableWithinAt ℝ h (Ici 0) 0 ∧ HasDerivAt (fun r => derivWithin (fun s => F (r, s)) (Ici 0) 0) (derivWithin h (Ici 0) 0) R := by
  have hab : a < b := hR.1.trans hR.2
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 s₁ with hK
  have hd : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hs)
  have hRK : ((R, 0) : ℝ × ℝ) ∈ K := ⟨Ioo_subset_Icc_self hR, le_rfl, hs.le⟩
  have h1 : DifferentiableOn ℝ (fderivWithin ℝ F K) K := (hF.fderivWithin hd (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have h2 := (h1 (R, 0) hRK).hasFDerivWithinAt
  -- the derivative in `R` as a function of `s`
  have e1 : h =ᶠ[𝓝[≥] 0] fun s => fderivWithin ℝ F K (R, s) (1, 0) := by
    filter_upwards [hh, Icc_mem_nhdsGE hs] with s h3 h4
    exact h3.unique (slice_r h4 hR (hF.differentiableOn (by norm_num) (R, s) ⟨Ioo_subset_Icc_self hR, h4⟩).hasFDerivWithinAt)
  have d1 : HasDerivWithinAt h (fderivWithin ℝ (fderivWithin ℝ F K) K (R, 0) (0, 1) (1, 0)) (Ici 0) 0 := by
    have h3 := h2.clm_apply (hasFDerivWithinAt_const ((1 : ℝ), (0 : ℝ)) (R, (0 : ℝ)) K)
    refine HasDerivWithinAt.congr_of_eventuallyEq ((slice_s hs (Ioo_subset_Icc_self hR) h3).congr_deriv (by simp)) e1 (e1.self_of_nhdsWithin self_mem_Ici)
  -- the derivative in `s` as a function of `R`
  have d2 : HasDerivAt (fun r => derivWithin (fun s => F (r, s)) (Ici 0) 0) (fderivWithin ℝ (fderivWithin ℝ F K) K (R, 0) (1, 0) (0, 1)) R := by
    have h3 := h2.clm_apply (hasFDerivWithinAt_const ((0 : ℝ), (1 : ℝ)) (R, (0 : ℝ)) K)
    refine ((slice_r ⟨le_rfl, hs.le⟩ hR h3).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hR.1 hR.2] with r hr
    exact (hasDerivWithinAt_slice hs hF hr).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hsymm : IsSymmSndFDerivWithinAt ℝ F K (R, 0) := by
    refine (hF (R, 0) hRK).isSymmSndFDerivWithinAt (by simp) hd ?_ hRK
    rw [hK, interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hs.ne]
    exact hRK
  refine ⟨d1.differentiableWithinAt, ?_⟩
  rw [d1.derivWithin (uniqueDiffWithinAt_Ici 0), hsymm (0, 1) (1, 0)]
  exact d2

end Phi44Eps.Proofs.InsertionResponse
