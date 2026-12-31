module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.Completion.Bound
public import YMFlow.M2.Proofs.Completion.CoverRaw
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Paper.Defs.Perturbative
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc32
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep09
import YMFlow.Lib.OneStep.OneStep10

/-!
# l.completion (Lemma 6.9)

For `l = m + 2`, l.curls (at the degree `m + 1 ≥ 1`) gives the form `𝓕 = Φ(F)` in plaquette fields with
`F = 𝓕(curl, …, curl)`. The raw family `X ↦ Σ_{ps} t_ps` (`rawFam`, 06:436) has the cover forms `0`
below the order `l` and `F` at the order `l` (`CoverRaw`), and the bound `R_j ‖𝓕‖_{ν'} ≤ R_j C ‖F‖_ν` at
the rate `ν'/4` (`Bound`). Its normalization (M1 `normalizeFamily`: centering at the flat field and
averaging over the point symmetries) vanishes at the flat field, is invariant under the symmetries
(`Symm`), and has the averaged cover forms, which are those of the raw family since `F` is invariant.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ}

theorem normalize_one (b : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) :
    normalizeFamily b Y 1 = 0 := by
  unfold normalizeFamily
  simp [Lib.LatticeSym.pull_one']

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M2.Curls.Stmt) → _root_.YMFlow.M2.Completion.Stmt N := by
  intro N hC l hl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  obtain ⟨Φ, hΦ⟩ := hC (m + 1) (by omega)
  haveI : NeZero (m + 2) := ⟨by omega⟩
  refine ⟨normL ∘ₗ rawFamL ∘ₗ Φ N, fun ν hν => ?_⟩
  obtain ⟨ν₁, C₁, hν₁, hC₁, hΦν⟩ := hΦ ν hν
  choose R hRpos hR using fun j => raw_summable (N := N) (l := m + 2) ν₁ hν₁ j
  refine ⟨ν₁ / 4, by positivity, fun j => 2 * Real.exp (ν₁ / 4) * (R j * C₁),
    fun j => by have := hRpos j; positivity, ?_⟩
  intro F hSymm hfin hgrad hT hS hConj
  obtain ⟨hT𝓕, hfac, hw, hconj⟩ := hΦν N F hT hfin hgrad (fun _ => Or.inl (hS _))
  have hsum : ∀ j, (∑' X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (ν₁ / 4 * dOrigin X)) *
      cNorm (rawFam (Φ N F) X) X j) ≤ ENNReal.ofReal (R j * C₁ * (F.wnorm ν).toReal) := by
    intro j
    refine (hR j (Φ N F)).trans ?_
    calc ENNReal.ofReal (R j) * PForm.wnorm ν₁ (Φ N F)
        ≤ ENNReal.ofReal (R j) * (ENNReal.ofReal C₁ * F.wnorm ν) := by gcongr
      _ = ENNReal.ofReal (R j * C₁ * (F.wnorm ν).toReal) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (hRpos j).le hC₁.le), ENNReal.ofReal_mul (hRpos j).le,
          ENNReal.ofReal_toReal hfin, mul_assoc]
  let W0 := rawLT (Φ N F) (hconj hConj) (c := ν₁ / 4) (by positivity) _ hsum
  let W1 := Lib.OneStep.widenLT (Lib.OneStep.normLT W0) (fun j => 2 * Real.exp (ν₁ / 4) * (R j * C₁) * (F.wnorm ν).toReal)
    (fun j => le_of_eq (by ring))
  let W : LocalAction N (ν₁ / 4) (fun j => 2 * Real.exp (ν₁ / 4) * (R j * C₁) * (F.wnorm ν).toReal) :=
    { W1 with
      flat := fun X => normalize_one (rawFam (Φ N F)) X
      symm := fun Θ U V _ => Lib.Misc.diff_symPull W1 (fun τ Y V => Lib.OneStep.normalize_pull (rawFam (Φ N F)) τ Y V) Θ U V }
  have hWa : W.a = normalizeFamily W0.a := rfl
  refine ⟨W, rfl, fun k hk1 _ es => Lib.OneStep.coverFormSummable W.toLocalTerms k hk1 es, ?_, ?_⟩
  · intro k hk1 hkl
    rw [hWa, Lib.OneStep.coverForm_normalize_avg W0 k hk1]
    rw [show W0.a = rawFam (Φ N F) from rfl, coverForm_rawFam_lt (Φ N F) k hk1 hkl, Lib.OneStep.avgForm_zero]
  · rw [hWa, Lib.OneStep.coverForm_normalize_avg W0, show W0.a = rawFam (Φ N F) from rfl,
      coverForm_rawFam_top (Φ N F) hT𝓕 F hfac hSymm _ (fun es => Lib.OneStep.summable_sm W0 _ (by omega) es),
      Lib.OneStep.avgForm_eq F hS]

end YMFlow.M2.Proofs.Completion
