module

public import YMFlow.M2.Proofs.Output.Coef
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# The forms `G'_{h,l}` are symmetric

The mixed derivatives at `0` of the smooth `P^Λ_j` do not depend on the order of the directions
(`iteratedFDeriv_comp_perm`, copied from GaugeDiff); their limits `G'_{h,l}` are symmetric forms.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem iteratedFDeriv_line_perm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℝ} {l : ℕ}
    (hP : ContDiff ℝ l P) (v : Fin l → E) (σ : Equiv.Perm (Fin l)) :
    iteratedFDeriv ℝ l (fun t : Fin l → ℝ => P (∑ i, t i • v (σ i))) 0 (fun i => Pi.single i 1) =
      iteratedFDeriv ℝ l (fun t : Fin l → ℝ => P (∑ i, t i • v i)) 0 (fun i => Pi.single i 1) := by
  set g := fun t : Fin l → ℝ => P (∑ i, t i • v i) with hg
  let Lσ : (Fin l → ℝ) →L[ℝ] (Fin l → ℝ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ.symm k)
  have hL : ∀ t k, Lσ t k = t (σ.symm k) := fun _ _ => rfl
  have e : (fun t : Fin l → ℝ => P (∑ i, t i • v (σ i))) = g ∘ Lσ := by
    funext t
    simp only [Function.comp, hg, hL]
    congr 1
    have := Equiv.sum_comp σ (fun k => t (σ.symm k) • v k)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  have hgc : ContDiff ℝ l g := by
    have := hP.comp (lineL v).contDiff
    convert this using 1
    funext t
    simp [lineL_apply, hg]
  rw [e, Lσ.iteratedFDeriv_comp_right hgc 0 le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  have h1 : (fun i => Lσ (Pi.single i 1)) = (fun k => (Pi.single k (1 : ℝ) : Fin l → ℝ)) ∘ σ := by
    funext i k
    simp only [hL, Function.comp, Pi.single_apply, Equiv.symm_apply_eq]
  rw [h1, Lib.LatticeSym.iteratedFDeriv_comp_perm l g 0 hgc.contDiffAt σ]

/-- **`G'_{h,l}` is a symmetric form.** -/
theorem gprime_symm {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h l : ℕ) : (GprimeZ K H q (W 0).kernel (actionForms W) h l).IsSymm := by
  intro σ es Xs
  refine hy.gprime_eq W hW H h l es (es ∘ σ) Xs (Xs ∘ σ) 0 fun Lc _ => ?_
  unfold dirDeriv
  simp only [zero_add]
  exact iteratedFDeriv_line_perm (contDiff_torusPj K hy.hHG.1 W H Lc (class_of hy.hDN W hW) _)
    (fun i => atLink (projLink Lc (es i)) (Xs i)) σ

end YMFlow.M2.Proofs.Output
