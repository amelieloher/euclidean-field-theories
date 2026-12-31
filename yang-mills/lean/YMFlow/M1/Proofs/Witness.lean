module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Volume
public import YMFlow.M1.Proofs.Witness.Core
public import Mathlib.Data.ZMod.Basic
import YMFlow.Lib.Misc.Misc04

/-!
# Statement 9.5 (s:witness): a continuous witness of the covariance

Proof of note:2062-2068. `Core.coreA`: `|p - p_k| < a/24` uniformly turns the covariance `≥ a` under `ν_k`
into `≥ a/2` under `p`; `Core.coreB`: the gauge average of an `L¹`-approximation, clamped to `[0, 2]`,
has covariance `≥ a/4` since `p ≤ e^{2|β|P_𝒴}`. The hypothesis `Y₀ ∩ (Y₀ + v) = ∅` is not used.
-/

public section

namespace YMFlow.M1.Witness

open MeasureTheory Filter Topology YMFlow YMFlow.InfVol

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N) → (_root_.YMFlow.Marginal.Stmt N) →
    _root_.YMFlow.Witness.Stmt N := by
  intro N hHaar hMarg β L₂ μ L hdvd hLtop hconv Y₀ v _ a ha hev
  obtain ⟨hLinv, hRinv, -⟩ := hHaar.1
  obtain ⟨hk, p, hpc, hpb, hpmap, hpunif⟩ :=
    hMarg β L₂ μ L hdvd hLtop hconv (Y₀ ∪ shiftLinks v Y₀)
  obtain ⟨B, hB⟩ := Lib.Misc.exists_bound (Y₀ ∪ shiftLinks v Y₀)
  have e2 : ∀ᶠ k in atTop, Set.InjOn (proj (L k)) (YMFlow.Marginal.plaqPoints (Y₀ ∪ shiftLinks v Y₀)) :=
    (hLtop.eventually_gt_atTop B).mono fun k hk => hB (L k) hk
  have e3 := Metric.tendstoUniformly_iff.1 hpunif (a / 24) (by positivity)
  obtain ⟨k, ⟨Hk, hHm, hHb, hHg, hcov⟩, hinj, hunif⟩ := (hev.and (e2.and e3)).exists
  obtain ⟨hpkc, hpkmap⟩ := hk k hinj
  have hpb' : ∀ u, 0 ≤ p u ∧ p u ≤ Real.exp (2 * |β| * (plaqAround (Y₀ ∪ shiftLinks v Y₀)).card) :=
    fun u => ⟨(Real.exp_pos _).le.trans (hpb u).1, (hpb u).2⟩
  have hA := coreA (restr_iota₁ Y₀ v) (restr_iota₂ Y₀ v) ha hpc.measurable hpkc.measurable hpb'
    hpmap hpkmap hunif hHm hHb hcov
  exact coreB hLinv hRinv (iota₁_injective Y₀ v) (iota₂_injective Y₀ v) (restr_iota₁ Y₀ v)
    (restr_iota₂ Y₀ v) ha (Real.exp_pos _) hpc.measurable hpb' hpmap hHm hHb hHg hA

end YMFlow.M1.Witness
