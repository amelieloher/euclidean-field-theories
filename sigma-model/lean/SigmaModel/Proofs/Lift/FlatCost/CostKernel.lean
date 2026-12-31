module

public import SigmaModel.Proofs.Lift.FlatCost.LocalSlice
public import SigmaModel.Proofs.Lift.FlatCost.CostGraph
public import SigmaModel.Proofs.Lift.FlatCost.MeanBranch
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Smooth normalized one-block remainder for LiftFlatCost (L3892–L3896). -/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlat

open LocDerivative (weight_nonneg)
open Bg.ZonalWeighted

noncomputable section

variable {n : ℕ}

def blockData (g : StepGrid) (p : Slice (Option g.block) n) : CostGraphData n where
  t := p.1
  u := sliceOutput p none
  m := ∑ k : g.block, g.weight k • sliceInput p (some k)
  f := ∑ k : g.block, g.weight k * heightDefect p.1 (sliceInput p (some k))
  f₂ := ∑ k : g.block, g.weight k * (heightDefect p.1 (sliceInput p (some k)) ^ 2 / 2)
  A₂ := ∑ k : g.block, g.weight k * ‖sliceInput p (some k)‖ ^ 2

theorem blockData_height_eq (g : StepGrid) {A : ℕ → ℝ} (hg : g.IsRegular A)
    {p : Slice (Option g.block) n} (hp : p ∈ sliceBox (Option g.block) n) :
    (blockData g p).height =
      ∑ k : g.block, g.weight k * graphHeight p.1 (sliceInput p (some k)) := by
  have ht : |p.1| ≤ 1 / 4096 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp.1
  simp_rw [height_eq (radicand_pos ht (sliceInput_norm hp _)).le, mul_add, mul_one,
    mul_left_comm _ p.1, Finset.sum_add_distrib, ← Finset.mul_sum,
    ObsEnergy.grid_weight_sum hg]
  rfl

theorem blockData_bounds (g : StepGrid) {A : ℕ → ℝ} (hg : g.IsRegular A)
    {p : Slice (Option g.block) n} (hp : p ∈ sliceBox (Option g.block) n) :
    3 / 4 ≤ (blockData g p).height ∧
      0 < (blockData g p).height ^ 2 + p.1 * ‖(blockData g p).m‖ ^ 2 := by
  have ht : |p.1| ≤ 1 / 4096 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp.1
  have hm : ‖(blockData g p).m‖ ≤ 3 := by
    change ‖∑ k : g.block, g.weight k • sliceInput p (some k)‖ ≤ 3
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k : g.block =>
      g.weight k * 3) fun k _ => ?_).trans_eq ?_)
    · rw [norm_smul, Real.norm_of_nonneg (weight_nonneg hg _)]
      exact mul_le_mul_of_nonneg_left (sliceInput_norm hp _) (weight_nonneg hg _)
    · rw [← Finset.sum_mul, ObsEnergy.grid_weight_sum hg, one_mul]
  have hh : 3 / 4 ≤ (blockData g p).height := by
    rw [blockData_height_eq g hg hp]
    calc
      _ = ∑ k : g.block, g.weight k * (3 / 4) := by
        rw [← Finset.sum_mul, ObsEnergy.grid_weight_sum hg, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg _)
        apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (radicand_pos ht (sliceInput_norm hp _)).le]
        have h := mul_le_mul ((le_abs_self _).trans ht)
          (show ‖sliceInput p (some k)‖ ^ 2 ≤ 9 by
            nlinarith [sliceInput_norm hp (some k), norm_nonneg (sliceInput p (some k))])
          (sq_nonneg _) (by norm_num : 0 ≤ (1 / 4096 : ℝ))
        linarith
  refine ⟨hh, ?_⟩
  have hb : -(1 / 4096 : ℝ) ≤ p.1 := le_trans (neg_le_neg ht) (neg_abs_le _)
  have hmul := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖(blockData g p).m‖)
  nlinarith [sq_nonneg ((blockData g p).height - 3 / 4), norm_nonneg (blockData g p).m]

theorem blockData_f (g : StepGrid) {p : Slice (Option g.block) n}
    (hp : p ∈ sliceBox (Option g.block) n) :
    (blockData g p).f = -(blockData g p).A₂ / 2 - p.1 * (blockData g p).f₂ := by
  have ht : |p.1| ≤ 1 / 4096 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp.1
  simp only [blockData, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    nth_rw 1 [heightDefect_eq (radicand_pos ht (sliceInput_norm hp _)).le]
    ring

theorem blockData_jet {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) {p : Slice (Option g.block) n}
    (hp : p ∈ sliceBox (Option g.block) n) :
    ContDiffAt ℝ 5 (fun p => (blockData g p).remainder) p := by
  have ht : |p.1| ≤ 1 / 4096 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp.1
  have hi (k : g.block) := contDiffAt_sliceInput hp (some k) 5
  have hu := contDiffAt_sliceOutput p none 5
  have hd (k : g.block) := contDiffAt_heightDefect contDiffAt_fst (hi k)
    (radicand_pos ht (sliceInput_norm hp _))
  have hdu := contDiffAt_heightDefect contDiffAt_fst hu
    (radicand_pos ht ((sliceOutput_norm hp none).trans (by norm_num)))
  have hm : ContDiffAt ℝ 5 (fun p => (blockData g p).m) p :=
    ContDiffAt.sum fun k _ => (hi k).const_smul _
  have hf : ContDiffAt ℝ 5 (fun p => (blockData g p).f) p :=
    ContDiffAt.sum fun k _ => contDiffAt_const.mul (hd k)
  have hf₂ : ContDiffAt ℝ 5 (fun p => (blockData g p).f₂) p :=
    ContDiffAt.sum fun k _ => contDiffAt_const.mul ((hd k).pow 2 |>.div_const 2)
  have hA₂ : ContDiffAt ℝ 5 (fun p => (blockData g p).A₂) p :=
    ContDiffAt.sum fun k _ => contDiffAt_const.mul (by
      simpa only [real_inner_self_eq_norm_sq] using (hi k).inner ℝ (hi k))
  let F := blockData (n := n) g
  have hT : ContDiffAt ℝ 5 (fun p => (F p).t) p := contDiffAt_fst
  have hH : ContDiffAt ℝ 5 (fun p => (F p).height) p := contDiffAt_const.add (hT.mul hf)
  have hM : ContDiffAt ℝ 5 (fun p => ‖(F p).m‖ ^ 2) p := by
    simpa only [real_inner_self_eq_norm_sq] using hm.inner ℝ hm
  have hU : ContDiffAt ℝ 5 (fun p => ‖(F p).u‖ ^ 2) p := by
    change ContDiffAt ℝ 5 (fun p => ‖sliceOutput p none‖ ^ 2) p
    simpa only [real_inner_self_eq_norm_sq] using hu.inner ℝ hu
  obtain ⟨hh, hrad⟩ := blockData_bounds g hg hp
  have hl : 0 < (F p).length := Real.sqrt_pos.2 hrad
  have hlh : 0 < (F p).length + (F p).height := by change 3 / 4 ≤ (F p).height at hh; linarith
  have hL : ContDiffAt ℝ 5 (fun p => (F p).length) p :=
    ((hH.pow 2).add (hT.mul hM)).sqrt hrad.ne'
  have hD : ContDiffAt ℝ 5 (fun p => (F p).delta) p := hM.div (hL.add hH) hlh.ne'
  have hD₀ : ContDiffAt ℝ 5 (fun p => (F p).delta₀) p := hM.div_const 2
  have hD₁ : ContDiffAt ℝ 5 (fun p => (F p).delta₁) p :=
    (hD₀.neg.mul ((contDiffAt_const.mul hf).add hD)).div (hL.add hH) hlh.ne'
  have hC : ContDiffAt ℝ 5 (fun p => (F p).invCorrection) p :=
    (hf.add hD).neg.div hL hl.ne'
  have hC₀ : ContDiffAt ℝ 5 (fun p => (F p).invCorrection₀) p := (hA₂.div_const 2).sub hD₀
  have hC₁ : ContDiffAt ℝ 5 (fun p => (F p).invCorrection₁) p :=
    ((hf₂.sub hD₁).div hL hl.ne').add (hC₀.mul hC)
  have hN₀ : ContDiffAt ℝ 5 (fun p => (F p).normal₀) p := (hU.neg.div_const 2).add hD₀
  have hN₁ : ContDiffAt ℝ 5 (fun p => (F p).normal₁) p :=
    (((hdu.pow 2).neg.div_const 2).add (hD₁.div hL hl.ne')).add (hD₀.mul hC)
  exact (((hC₁.neg.mul ((hu.sub hm).inner ℝ hm)).add
    (((hC.pow 2).mul hM).div_const 2)).add (hN₀.mul hN₁)).add
      ((hT.mul (hN₁.pow 2)).div_const 2)

end

end SigmaModel.LiftFlat
