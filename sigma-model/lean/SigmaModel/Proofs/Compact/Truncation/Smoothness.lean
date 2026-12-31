module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import SigmaModel.Proofs.Compact.Truncation.SmoothNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# CompactTestSmoothness (P2:L901–905, L1101)
Flat cores remove the norm singularity; the wall uses the flat exponential.
-/

public section

open SigmaModel.Compact Set Filter
open scoped Topology

namespace SigmaModel
namespace CompactTruncation

private theorem smooth_wall (d : Tests) (hd : d.Valid) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun u : ℝ =>
      if u < 2 * d.σ ^ 2 then Real.exp (-d.wall u) else 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, _, _, a, ha, c₁, c₂, hwall⟩ :=
    hd
  let cap := 2 * d.σ ^ 2
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u < cap
  · have h : ContDiffAt ℝ (↑(⊤ : ENat)) d.wall u := hw.contDiffAt (gt_mem_nhds hu)
    apply h.neg.exp.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hu] with v hv
    exact ite_eq_left hv
  · have hu' : a < u := ha.trans_le (le_of_not_gt hu)
    have h : ContDiff ℝ (↑(⊤ : ENat)) (fun v : ℝ =>
        expNegInvGlue (cap - v) * Real.exp (-(c₁ * v + c₂))) := by
      exact (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).mul (by fun_prop)
    apply h.contDiffAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hu'] with v hv
    by_cases hv' : v < cap
    · rw [ite_eq_left hv', hwall v ⟨hv, hv'⟩, expNegInvGlue,
        ite_eq_right (not_le.mpr (sub_pos.mpr hv')), ← Real.exp_add]
      congr 1
      ring
    · rw [ite_eq_right hv', expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hv')),
        zero_mul]

private theorem cutoff_power_smooth (d : Tests) (hε : 0 < d.ε) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun t : ℝ => t ^ p * (1 - d.chordCut.f t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hε] with v hv
    rw [d.chordCut.one _ hv.le, sub_self, mul_zero]
  · exact (Real.contDiffAt_rpow_const_of_ne ht).mul
      (contDiffAt_const.sub d.chordCut.smooth.contDiffAt)

private theorem hat_at {n : ℕ} {z : Amb n} (hz : z ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat)) hat z := by
  unfold hat
  exact ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

private theorem normalized_bond_at {R n : ℕ} [NeZero R] (e : Bond R) {v : Site R R → Amb n}
    (hv : ∀ x, v x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat))
      (fun u : Site R R → Amb n => hat (u e.1) - hat (u e.tip)) v := by
  exact ((hat_at (hv e.1)).comp v (contDiff_apply ℝ (Amb n) e.1).contDiffAt).sub
    ((hat_at (hv e.tip)).comp v (contDiff_apply ℝ (Amb n) e.tip).contDiffAt)

private theorem normalized_agree {R n : ℕ} [NeZero R] {v : Site R R → Amb n}
    (hv : ∀ x, v x ≠ 0) :
    ∀ᶠ u : Site R R → Amb n in 𝓝 v, ∀ x, u x ≠ 0 := by
  rw [Filter.eventually_all]
  intro x
  exact (continuous_apply x).continuousAt.eventually_ne (hv x)

private theorem smooth_V {R n : ℕ} [NeZero R] (d : Tests) (hδ : 0 < d.δ) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension (d.V : Config (Site R R) n → ℝ))
      (ambientChart Set.univ) := by
  have hpen := smooth_norm_comp (E := Amb n) (penalty_smooth d d.δ)
    (r := Real.sqrt d.δ) (Real.sqrt_pos.2 hδ) (fun t ht ht' => by
      apply penalty_zero d hδ
      nlinarith [Real.sq_sqrt hδ.le])
  intro v hv
  obtain ⟨hv, _⟩ := hv
  have hsum : ContDiffAt ℝ (↑(⊤ : ENat))
      (fun u : Site R R → Amb n => d.ζ * ∑ e : Bond R,
        d.B d.δ ‖hat (u e.1) - hat (u e.tip)‖) v := by
    apply contDiffAt_const.mul
    exact ContDiffAt.sum fun e _ => hpen.contDiffAt.comp v (normalized_bond_at e hv)
  apply ContDiffAt.contDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [normalized_agree hv] with u hu
  simp [normalizedExtension, hu, Tests.V, chord, unitSpin]

private theorem smooth_χ {R n : ℕ} [NeZero R] (d : Tests) (hε : 0 < d.ε)
    (x : Site R R) :
    ContDiffOn ℝ (↑(⊤ : ENat))
      (normalizedExtension (fun q : Config (Site R R) n => d.χ q x))
      (ambientChart Set.univ) := by
  have hp := smooth_norm_comp (E := Amb n) (cutoff_power_smooth d hε) hε (fun t _ ht => by
    rw [d.chordCut.one _ ht.le, sub_self, mul_zero])
  intro v hv
  obtain ⟨hv, _⟩ := hv
  have hsum : ContDiffAt ℝ (↑(⊤ : ENat)) (fun u : Site R R → Amb n =>
      ∑ e : Bond R, if bondDistance x e ≤ d.rcut then
        Real.exp (-d.rate * bondDistance x e) *
          (‖hat (u e.1) - hat (u e.tip)‖ ^ p *
            (1 - d.chordCut.f ‖hat (u e.1) - hat (u e.tip)‖)) else 0) v := by
    apply ContDiffAt.sum
    intro e _
    split_ifs
    · exact contDiffAt_const.mul (hp.contDiffAt.comp v (normalized_bond_at e hv))
    · exact contDiffAt_const
  have h := d.cut.smooth.contDiffAt.comp v (hsum.div_const d.T)
  apply ContDiffAt.contDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [normalized_agree hv] with u hu
  simp [normalizedExtension, hu, Tests.χ, Tests.Ezero, chord, unitSpin, mul_assoc]

end CompactTruncation

theorem CompactTestSmoothness.proof : CompactTestSmoothness.Stmt := by
  intro d hd
  have h := CompactTruncation.smooth_wall d hd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hε, _, hδ, _⟩ := hd
  refine ⟨h.comp (by fun_prop), ?_⟩
  intro R n _ _ _
  exact ⟨CompactTruncation.smooth_V d hδ, CompactTruncation.smooth_χ d hε⟩

end SigmaModel


