module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Observation vertices for `DriftMapRegularity`

The observation Taylor term of L2252–2256 is a sum of multilinear
coefficients on individual blocks, as used at L2343.
-/

public section

open scoped Topology

namespace SigmaModel.DriftMapRegularity

noncomputable section

private theorem chart_smooth {d m : ℕ} :
    ContDiffAt ℝ m (driftChart (d := d)) 0 := by
  refine contDiffAt_piLp' 2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · change ContDiffAt ℝ m (fun u : Amb d => Real.sqrt (1 - ‖u‖ ^ 2)) 0
    have h : ContDiffAt ℝ m (fun u : Amb d => 1 - ‖u‖ ^ 2) 0 :=
      contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
    exact h.sqrt (by simp)
  · exact (EuclideanSpace.proj j : Amb d →L[ℝ] ℝ).contDiff.contDiffAt

private theorem chart_zero {d : ℕ} : driftChart (0 : Amb d) = EuclideanSpace.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [driftChart]
  · simp [driftChart]

private def blockDiscrepancy {d : ℕ} {J : Type} [Fintype J] (weight : J → ℝ)
    (v : (J ⊕ Unit) → Amb d) : ℝ :=
  let a := ∑ k, weight k • driftChart (v (.inl k))
  ‖driftChart (v (.inr ())) - ‖a‖⁻¹ • a‖ ^ 2 / 2

private theorem block_smooth {d m : ℕ} {J : Type} [Fintype J]
    {weight : J → ℝ} (hw : ∑ k, weight k = 1) :
    ContDiffAt ℝ m (blockDiscrepancy (d := d) weight) 0 := by
  let a := fun v : (J ⊕ Unit) → Amb d => ∑ k, weight k • driftChart (v (.inl k))
  have ha : ContDiffAt ℝ m a 0 := by
    apply ContDiffAt.sum
    intro k _
    let e : ((J ⊕ Unit) → Amb d) →L[ℝ] Amb d := ContinuousLinearMap.proj (.inl k)
    have he : ContDiffAt ℝ m (driftChart ∘ e) 0 :=
      ContDiffAt.comp (f := (e : ((J ⊕ Unit) → Amb d) → Amb d)) 0
        (by simpa only [map_zero] using (chart_smooth (d := d) (m := m)))
        e.contDiff.contDiffAt
    exact (contDiffAt_const (c := weight k)).smul he
  have h0 : a 0 ≠ 0 := by
    change (∑ k, weight k • driftChart (0 : Amb d)) ≠ 0
    rw [← Finset.sum_smul, hw, one_smul, chart_zero]
    simp
  have hnormalize := ((ha.norm ℝ h0).inv (norm_ne_zero_iff.mpr h0)).smul ha
  let e : ((J ⊕ Unit) → Amb d) →L[ℝ] Amb d := ContinuousLinearMap.proj (.inr ())
  have hv : ContDiffAt ℝ m (driftChart ∘ e) 0 :=
    ContDiffAt.comp (f := (e : ((J ⊕ Unit) → Amb d) → Amb d)) 0
        (by simpa only [map_zero] using (chart_smooth (d := d) (m := m)))
        e.contDiff.contDiffAt
  exact ((hv.sub hnormalize).norm_sq ℝ).div_const 2

private theorem iterated_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {m : ℕ} (hf : ContDiffAt ℝ m f 0) (v : E) :
    iteratedFDeriv ℝ m (fun t : ℝ => f (t • v)) 0 (fun _ => 1) =
      iteratedFDeriv ℝ m f 0 (fun _ => v) := by
  obtain ⟨V, hV, hsV⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUV, hU, h0⟩ := mem_nhds_iff.mp hV
  have hs := hsV.mono hUV
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hpre : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  have hmem : (0 : ℝ) ∈ g ⁻¹' U := by simpa [Set.mem_preimage] using h0
  have he := g.iteratedFDerivWithin_comp_right hs hU.uniqueDiffOn hpre.uniqueDiffOn hmem le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hpre hmem, iteratedFDerivWithin_of_isOpen _ hU hmem] at he
  simpa [g, Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ => A (fun _ => 1)) he

/-- The observation jet on a single block is independent of the quotient and of its lift. -/
def blockChartJet {d : ℕ} {J : Type} [Fintype J] (weight : J → ℝ) (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => (J ⊕ Unit) → Amb d) ℝ :=
  (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m (blockDiscrepancy weight) 0

theorem chart_term_eq_block_jets {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq X] (weight : J → ℝ) (hw : ∑ k, weight k = 1) (site : Y → J → X) (m : ℕ)
    (u : X → Amb d) (v : Y → Amb d) :
    driftChartTerm m (fun y x => ∑ k, if site y k = x then weight k else 0) u v =
      ∑ y, blockChartJet weight m (fun _ => Sum.elim (fun k => u (site y k)) (fun _ => v y)) := by
  classical
  let w (y : Y) : (J ⊕ Unit) → Amb d := Sum.elim (fun k => u (site y k)) (fun _ => v y)
  have havg (y : Y) (t : ℝ) :
      (∑ x : X, (∑ k, if site y k = x then weight k else 0) • driftChart ((t • u) x)) =
        ∑ k, weight k • driftChart ((t • w y) (.inl k)) := by
    simp only [Finset.sum_smul, w, Pi.smul_apply, Sum.elim_inl]
    rw [Finset.sum_comm]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hchart (t : ℝ) :
      driftChartDiscrepancy (fun y x => ∑ k, if site y k = x then weight k else 0)
        (t • u) (t • v) = ∑ y, blockDiscrepancy weight (t • w y) := by
    simp only [driftChartDiscrepancy, blockDiscrepancy, havg, Finset.sum_div]
    rfl
  have hsmooth (y : Y) : ContDiffAt ℝ m (fun t : ℝ => blockDiscrepancy weight (t • w y)) 0 := by
    have h : ContDiffAt ℝ m (fun t : ℝ => t • w y) 0 :=
      contDiffAt_id.smul contDiffAt_const
    have ha : ContDiffAt ℝ m (blockDiscrepancy weight) ((0 : ℝ) • w y) := by
      rw [zero_smul]
      exact block_smooth hw
    exact ha.comp 0 h
  unfold driftChartTerm
  rw [funext hchart, iteratedFDeriv_fun_sum_apply (fun y _ => hsmooth y)]
  simp only [blockChartJet, smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_apply]
  rw [div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl (fun y _ => iterated_line (block_smooth hw) (w y))

/-- The chart coefficient uses only the fine arguments of its block and its coarse argument. -/
theorem chart_term_by_block {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq X] (weight : J → ℝ) (hw : ∑ k, weight k = 1) (site : Y → J → X) (m : ℕ) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => (J ⊕ Unit) → Amb d) ℝ,
      ∀ (u : X → Amb d) (v : Y → Amb d),
        driftChartTerm m (fun y x => ∑ k, if site y k = x then weight k else 0) u v =
          ∑ y, A (fun _ => Sum.elim (fun k => u (site y k)) (fun _ => v y)) :=
  ⟨blockChartJet weight m, chart_term_eq_block_jets weight hw site m⟩

end

end SigmaModel.DriftMapRegularity



