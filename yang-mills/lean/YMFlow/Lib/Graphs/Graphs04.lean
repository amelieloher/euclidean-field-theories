module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# YMFlow.Lib.Graphs.Graphs04

Library subject `Graphs`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.ThirdGauge.Near`
- `YMFlow.M2.Proofs.CovOps.Cop`
- `YMFlow.M2.Proofs.BypartsP.PhiMeas`
- `YMFlow.M2.Proofs.GaussEquation.Psd`
- `YMFlow.M2.Proofs.Output.LapInt`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The links with base point in `e.1 + [-ρ, ρ]⁴`. -/
def nearFin (ρ : ℕ) (e : Link ℤ) : Finset (Link ℤ) :=
  (ballLinks ρ).image fun g => (g.1 + e.1, g.2)

theorem card_nearFin_le {x : ℝ} (hx : 1 ≤ x) (e : Link ℤ) :
    ((nearFin ⌊x⌋₊ e).card : ℝ) ≤ 324 * x ^ 4 := by
  have h1 : (nearFin ⌊x⌋₊ e).card ≤ (2 * ⌊x⌋₊ + 1) ^ 4 * 4 :=
    Finset.card_image_le.trans (card_ballLinks _).le
  have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h3 : ((nearFin ⌊x⌋₊ e).card : ℝ) ≤ (2 * x + 1) ^ 4 * 4 := by
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    gcongr
  refine h3.trans ?_
  have : 2 * x + 1 ≤ 3 * x := by linarith
  calc (2 * x + 1) ^ 4 * 4 ≤ (3 * x) ^ 4 * 4 := by gcongr
    _ = 324 * x ^ 4 := by ring

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open scoped Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem inTree_link (b : ℕ) (z : Pt ℤ) (a : CellIdx b N) : inTree b (a.link z) ↔ inTree b (a.link 0) := by
  simp only [inTree, CellIdx.link, Int.mul_add_emod_self_left]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
variable {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_zeroTree {b : ℕ} {L : ℕ+} :
    Measurable (zeroTree (N := N) b (L := L)) := by
  refine measurable_pi_lambda _ fun e => ?_
  unfold zeroTree
  by_cases he : inTreeT b e
  · simp only [he, if_true]; exact measurable_const
  · simp only [he, if_false]; exact measurable_pi_apply e

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Matrix
variable {N : ℕ} {ε : ℝ}

theorem applyJT_tree (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (B : Field (Torus Lc) (Lie N))
    {e : Link (Torus Lf)} (he : inTreeT p.b e) : applyJT (jmapT p Lc Lf K) B e = 0 := by
  unfold applyJT
  exact Finset.sum_eq_zero fun f _ => by rw [(YMFlow.Lib.Graphs.jmapT_tree (p := p) (Lc := Lc) (Lf := Lf) (K := K) he), zero_smul]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem mem_nearFin {x : ℝ} {e f : Link ℤ} (h : (ldist e f : ℝ) ≤ x) : f ∈ nearFin ⌊x⌋₊ e := by
  have h1 : ldist e f ≤ ⌊x⌋₊ := Nat.le_floor h
  refine Finset.mem_image.2 ⟨(f.1 - e.1, f.2), ?_, by simp⟩
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
    and_true]
  intro k
  have := (YMFlow.Lib.LatticeSym.natAbs_le_pdist e.1 f.1 k).trans h1
  simp only [Pi.sub_apply]
  omega

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem treeOne_eq_extT (b : ℕ) {L : ℕ+} (U : Field (Torus L) (SU N)) :
    treeOne b U = YMFlow.Lib.Resolvent.treeExt b L (fun f => U f.1) := by
  funext e
  by_cases he : inTreeT b e <;> simp [treeOne, YMFlow.Lib.Resolvent.treeExt, he]

end YMFlow.Lib.Graphs
