module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Heat
public import YMFlow.Paper.Defs.S11
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor11

/-!
# YMFlow.Lib.LatticeSym.LatticeSym04

Library subject `LatticeSym`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.FieldMaxwell.Decay`
- `YMFlow.M2.Proofs.Vertices.NormG`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem normalize_one (b : YMFlow.Lib.OneStep.Fam N) (Y : Finset (Link ℤ)) : normalizeFamily b Y 1 = 0 := by
  unfold normalizeFamily
  simp [pull_one']

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {N : ℕ}

theorem abs_le_pdist (x : Pt ℤ) (a : Dir) : |((x a : ℤ) : ℝ)| ≤ (pdist x 0 : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast YMFlow.Lib.Series.natAbs_le_pdist_Scaling x a

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow YMFlow.M2
open scoped ENNReal NNReal
variable {N : ℕ} {ε : ℝ}

theorem pdist_pos_dep (K : Construction N ε) (f : Link ℤ) (k : FineZ K.b ⊕ Link ℤ) (hk : k ∈ YMFlow.Lib.Taylor.depZ K f) :
    pdist (YMFlow.M2.posZ K.b k) (coarseZ K.b f.1) ≤ K.R₀ * K.b := by
  rcases hk with rfl | ⟨x, rfl, hx⟩
  · show pdist (coarseZ K.b f.1) (coarseZ K.b f.1) ≤ _
    unfold pdist
    simp [CoordAbs.cabs]
  · show pdist x.1.1 (coarseZ K.b f.1) ≤ _
    have : pdist x.1.1 (coarseZ K.b f.1) = pdist (x.1.1 - coarseZ K.b f.1) 0 := by
      unfold pdist; simp
    rw [this]; exact hx

theorem posDiam_le (K : Construction N ε) (f : Link ℤ) {d : ℕ} (es : Fin d → FineZ K.b ⊕ Link ℤ)
    (h : ∀ k, es k ∈ YMFlow.Lib.Taylor.depZ K f) : YMFlow.M2.posDiam (YMFlow.M2.posZ K.b) es ≤ 2 * (K.R₀ * K.b) := by
  unfold YMFlow.M2.posDiam
  refine Finset.sup_le fun st _ => (YMFlow.pdist_triangle _ (coarseZ K.b f.1) _).trans ?_
  have h1 := pdist_pos_dep K f _ (h st.1)
  have h2 := pdist_pos_dep K f _ (h st.2)
  rw [pdist_comm' (coarseZ K.b f.1)]
  omega

end YMFlow.Lib.LatticeSym
