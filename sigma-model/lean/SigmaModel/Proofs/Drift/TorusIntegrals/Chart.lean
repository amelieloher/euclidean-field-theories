module

public import SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure
public import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Ring

/-!
# Local graph chart for `DriftTorusIntegrals`

Distance to the pinned configuration and the chart density in L2188–L2199
and L2458–L2463.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace SigmaModel.DriftTorus

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

@[expose] def extendTangent (o : X) (e : Sph n) (z : PinnedField o e) : X → Bg.SpinTangent e :=
  fun x => if h : x ≠ o then z ⟨x,h⟩ else 0

omit [Fintype X] in
@[simp] theorem extendTangent_pin (o : X) (e : Sph n) (z : PinnedField o e) :
    extendTangent o e z o = 0 := by simp [extendTangent]

theorem extendTangent_norm (o : X) (e : Sph n) (z : PinnedField o e) (x : X) :
    ‖extendTangent o e z x‖ ≤ ‖z‖ := by
  by_cases h : x ≠ o
  · simpa only [extendTangent, dite_eq_left h] using norm_le_pi_norm z ⟨x,h⟩
  · simp [extendTangent, h]

omit [Fintype X] in
theorem extendTangent_smul (o : X) (e : Sph n) (r : ℝ) (z : PinnedField o e) (x : X) :
    extendTangent o e (r • z) x = r • extendTangent o e z x := by
  by_cases h : x ≠ o <;> simp [extendTangent, h]

theorem extendTangent_smooth (o : X) (e : Sph n) (x : X) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : PinnedField o e => extendTangent o e z x) := by
  by_cases h : x ≠ o
  · simpa only [extendTangent, dite_eq_left h] using
      (contDiff_apply ℝ (Bg.SpinTangent e) (⟨x,h⟩ : FreeSites o) (n := k))
  · simpa only [extendTangent, dite_eq_right h] using contDiff_const

/-- The ambient graph chart, with the pinned spin included. -/
@[expose] def pinnedGraph (o : X) (e : Sph n) (z : PinnedField o e) (x : X) : Amb n :=
  Bg.spinGraphChart e (extendTangent o e z x)

omit [Fintype X] in
@[simp] theorem pinnedGraph_pin (o : X) (e : Sph n) (z : PinnedField o e) :
    pinnedGraph o e z o = (e : Amb n) := by
  simp [pinnedGraph, Bg.spinGraphChart]

theorem continuous_pinnedGraph (o : X) (e : Sph n) : Continuous (pinnedGraph o e) :=
  continuous_pi fun x =>
    (Bg.SphereGraphArea.continuous_spinGraphChart e).comp
      (extendTangent_smooth o e x (k := 0)).continuous

theorem tangent_inner_zero (e : Sph n) (v : Bg.SpinTangent e) :
    inner ℝ (e : Amb n) (v : Amb n) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

theorem graph_inner (e : Sph n) (u v : Bg.SpinTangent e) :
    inner ℝ (Bg.spinGraphChart e u) (Bg.spinGraphChart e v) =
      √(1 - ‖u‖ ^ 2) * √(1 - ‖v‖ ^ 2) + inner ℝ (u : Amb n) (v : Amb n) := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hu : inner ℝ (u : Amb n) (e : Amb n) = 0 :=
    (real_inner_comm (e : Amb n) (u : Amb n)).trans (tangent_inner_zero e u)
  simp only [Bg.spinGraphChart, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, tangent_inner_zero, hu, real_inner_self_eq_norm_sq, he, one_pow,
    mul_one, mul_zero, add_zero, zero_add]
  ring

private theorem graph_chord_sq (e : Sph n) (v : Bg.SpinTangent e) :
    ‖Bg.spinGraphChart e v - (e : Amb n)‖ ^ 2 =
      (√(1 - ‖v‖ ^ 2) - 1) ^ 2 + ‖v‖ ^ 2 := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  rw [show Bg.spinGraphChart e v - (e : Amb n) =
      (√(1 - ‖v‖^2) - 1) • (e : Amb n) + (v : Amb n) by
    simp only [Bg.spinGraphChart, sub_smul, one_smul]; abel]
  simp only [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, tangent_inner_zero, mul_zero, add_zero]
  rfl

theorem graph_norm_one (e : Sph n) {v : Bg.SpinTangent e} (hv : ‖v‖ ≤ 1) :
    ‖Bg.spinGraphChart e v‖ = 1 := by
  have h : 0 ≤ 1 - ‖v‖^2 := by
    nlinarith only [pow_le_one₀ (norm_nonneg v) hv (n := 2)]
  have hs := graph_inner e v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq,
    Real.sq_sqrt h] at hs
  change ‖Bg.spinGraphChart e v‖ ^ 2 = 1 - ‖v‖ ^ 2 + ‖v‖ ^ 2 at hs
  nlinarith only [hs, norm_nonneg (Bg.spinGraphChart e v)]

theorem graph_pinnedSq_lower (o : X) (e : Sph n) (z : PinnedField o e) :
    ‖z‖ ^ 2 ≤ pinnedSq o (pinnedGraph o e z) := by
  have hd := pinnedSq_nonneg o (pinnedGraph o e z)
  have hz : ‖z‖ ≤ √(pinnedSq o (pinnedGraph o e z)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => ?_
    have h := chord_sq_le_pinned o (pinnedGraph o e z) x.val
    rw [pinnedGraph_pin, pinnedGraph, graph_chord_sq] at h
    simp only [extendTangent, dite_eq_left x.property] at h
    have hx := (le_add_of_nonneg_left (sq_nonneg (√(1 - ‖z x‖ ^ 2) - 1))).trans h
    exact (Real.le_sqrt (norm_nonneg _) hd).2 hx
  exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (Real.sq_sqrt hd)

theorem graph_pinnedSq_upper (o : X) (e : Sph n) (z : PinnedField o e) (hz : ‖z‖ ≤ 1) :
    pinnedSq o (pinnedGraph o e z) ≤ 2 * (Fintype.card X : ℝ) * ‖z‖ ^ 2 := by
  unfold pinnedSq
  simp only [pinnedGraph_pin]
  calc
    _ ≤ ∑ _ : X, 2 * ‖z‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      let v := extendTangent o e z x
      rw [pinnedGraph, graph_chord_sq]
      change (√(1 - ‖v‖^2) - 1)^2 + ‖v‖^2 ≤ 2 * ‖z‖^2
      have hn := extendTangent_norm o e z x
      have hq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hv := pow_le_one₀ (norm_nonneg _) (hn.trans hz) (n := 2)
      have hs := Real.sq_sqrt (show 0 ≤ 1 - ‖v‖^2 by linarith)
      have hl : 1 - ‖v‖^2 ≤ √(1 - ‖v‖^2) := by
        have hrad : √(1 - ‖v‖^2) ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
        calc
          _ = √(1 - ‖v‖^2) ^ 2 := hs.symm
          _ ≤ _ := by rw [pow_two]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hrad
      nlinarith only [hs,hl,hq]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ac_rfl

/-- Spin-valued chart on the unit ball of the pinned tangent field. -/
@[expose] def pinnedGraphSpin (o : X) (e : Sph n) (z : PinnedField o e)
    (hz : ‖z‖ ≤ 1) : Config X n :=
  fun x => ⟨pinnedGraph o e z x, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact graph_norm_one e ((extendTangent_norm o e z x).trans hz)⟩

theorem graph_hemisphere_of_close {q e : Sph n} (h : ‖(q : Amb n) - e‖ ^ 2 < 2) :
    0 < inner ℝ (e : Amb n) (q : Amb n) := by
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  have he : ‖(e : Amb n)‖ = 1 := by simp
  rw [norm_sub_sq_real, hq, he, real_inner_comm] at h
  linarith

theorem pinned_field_dim (o : X) (e : Sph n) :
    Module.finrank ℝ (PinnedField o e) = (Fintype.card X - 1) * (n - 1) := by
  have he : (e : Amb n) ≠ 0 := by
    intro h
    have : ‖(e : Amb n)‖ = 1 := by simp
    simp [h] at this
  have ht := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e : Amb n))
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at ht
  have hdim : Module.finrank ℝ (Bg.SpinTangent e) = n - 1 := by
    change 1 + Module.finrank ℝ (Bg.SpinTangent e) = n at ht
    omega
  unfold PinnedField
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdim]
  rw [Fintype.card_subtype_compl (fun x : X => x = o), Fintype.card_subtype_eq o, Nat.cast_id]

end

end SigmaModel.DriftTorus
