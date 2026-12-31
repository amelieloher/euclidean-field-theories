module

public import YMFlow.M2.Proofs.Remainder.TSym
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Admissible
public import YMFlow.Paper.Defs.Perturbative
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.PJ3
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.Taylor.Taylor28

/-!
# At the level `0` the differences of the terms of `𝓡_0` sum to zero

The normalized family of a family whose formal differences are invariant under the point symmetries
has the same differences (the average of the pulled differences, adapted from the M2 proof of
x.pertconv, `PertConv/SymLA.lean`, `diff_normLT`). The canonical Wilson family has the differences
`wilsonDiff` (`diff_canon`), which are invariant (`wilsonDiff_pull`); so `W̃_0` has the differences
`wilsonDiff`. At the level `0`, `E = 0`, `W_{0,0}` has the differences `wilsonDiff` and `W_{0,h}`,
`h ≠ 0`, has the differences `0`: the sum `β wilsonDiff + 0 - β wilsonDiff - 0` vanishes.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem summable_Wd {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {U V : Field ℤ (SU N)}
    (hUV : FinDiff U V) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      W.a t.2 (translate t.1 V) - W.a t.2 (translate t.1 U) := by
  set g : Pt ℤ × Finset (Link ℤ) → Field ℤ (SU N) → ℝ := fun t V => 1 * W.a t.2 (translate t.1 V)
    with hg
  have hdep : ∀ t, DependsOn (g t) (shiftLinks t.1 t.2 : Set (Link ℤ)) := fun t =>
    Lib.Taylor.dependsOn_const_mul (Lib.OneStep.dependsOn_translate t.1 (W.dep t.2)) 1
  have hloc : ∀ e, ∑' t, (if e ∈ shiftLinks t.1 t.2 then S0 (g t) else 0) ≠ ⊤ := locFin_W W 1
  have := summable_diff g (fun t => shiftLinks t.1 t.2) hdep hloc hUV
  refine this.congr fun t => ?_
  simp only [hg, one_mul]

/-- The normalized family has the same differences, if these are invariant under the point
symmetries. -/
theorem diff_normalize {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {U V : Field ℤ (SU N)}
    (hsym : ∀ σ : PointSym,
      W.diff ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V) = W.diff U V)
    (hUV : FinDiff U V) :
    ∑' t : Pt ℤ × Finset (Link ℤ), (normalizeFamily W.a t.2 (translate t.1 V) -
      normalizeFamily W.a t.2 (translate t.1 U)) = W.diff U V := by
  set D : PointSym → Pt ℤ × Finset (Link ℤ) → ℝ := fun σ t =>
    W.a t.2 (translate t.1 ((σ.toSym : Sym ℤ).pull V)) -
      W.a t.2 (translate t.1 ((σ.toSym : Sym ℤ).pull U))
  have hs : ∀ σ, Summable fun t => D σ (Lib.OneStep.Phi σ t) := fun σ =>
    (Lib.OneStep.Phi σ).summable_iff.2 (summable_Wd W (finDiff_symPull _ hUV))
  have hterm : ∀ t : Pt ℤ × Finset (Link ℤ), normalizeFamily W.a t.2 (translate t.1 V) -
      normalizeFamily W.a t.2 (translate t.1 U) =
        (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, D σ (Lib.OneStep.Phi σ t) := by
    intro t
    unfold normalizeFamily
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    show _ = W.a ((inversePointSym σ).imageSet t.2)
        (translate (Lib.LatticeSym.ap (inversePointSym σ) t.1) ((σ.toSym : Sym ℤ).pull V)) -
      W.a ((inversePointSym σ).imageSet t.2)
        (translate (Lib.LatticeSym.ap (inversePointSym σ) t.1) ((σ.toSym : Sym ℤ).pull U))
    rw [Lib.OneStep.pull_translate_inv, Lib.OneStep.pull_translate_inv]
    ring
  rw [tsum_congr hterm, tsum_mul_left, Summable.tsum_finsetSum fun σ _ => hs σ]
  have h1 : ∀ σ, ∑' t, D σ (Lib.OneStep.Phi σ t) = W.diff U V := fun σ => by
    rw [(Lib.OneStep.Phi σ).tsum_eq (D σ)]
    exact hsym σ
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by rw [card_pointSym]; norm_num), one_mul]

/-- `W̃_0` has the differences of Wilson's action. -/
theorem wLT0_diff (F : Flow K) (h0 : F.Def 0) {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    (wLT F 0 h0).diff U V = wilsonDiff U V := by
  obtain ⟨Bj, W₀, hW₀⟩ := Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos
  have e1 : (wLT F 0 h0).diff U V = ∑' t : Pt ℤ × Finset (Link ℤ),
      (normalizeFamily W₀.a t.2 (translate t.1 V) - normalizeFamily W₀.a t.2 (translate t.1 U)) := by
    unfold LocalTerms.diff
    rw [wLT_a, hW₀]
    rfl
  rw [e1, diff_normalize W₀ (fun σ => by
      rw [Lib.OneStep.diff_canon W₀ hW₀, Lib.OneStep.diff_canon W₀ hW₀]
      exact Lib.OneStep.wilsonDiff_pull σ U V) hUV, Lib.OneStep.diff_canon W₀ hW₀]

theorem eG_zero (F : Flow K) (h0 : F.Def 0) (i : Lib.Misc.EIdx F 0) (V : Field ℤ (SU N)) :
    Lib.Misc.eG F 0 h0 i V = 0 := by
  simp only [Lib.Misc.eG, Lib.Misc.Gfun, Flow.adm, F.data0_E, Pi.zero_apply, mul_zero]

/-- **At the level `0` the differences of the terms sum to zero.** -/
theorem rem0_diff {q : ℕ} (Fd : PertFlow K q) (F : Flow K) (h0 : F.Def 0)
    {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    ∑' i, (remG F 0 h0 q (Fd.W 0) i V - remG F 0 h0 q (Fd.W 0) i U) = 0 := by
  obtain ⟨_, hi0, hih, _⟩ := Fd.isFlow
  rw [rem_diff_eq F 0 h0 q (Fd.W 0) hUV, wLT0_diff F h0 hUV]
  simp only [eG_zero, sub_self, tsum_zero, add_zero]
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun h _ => by
    rw [hih h.succ (by simp) U V hUV, mul_zero], hi0 U V hUV]
  simp

end YMFlow.M2.Proofs.Remainder
