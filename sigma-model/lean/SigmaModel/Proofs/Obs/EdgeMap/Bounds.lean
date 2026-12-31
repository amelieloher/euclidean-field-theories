module

public import SigmaModel.Proofs.Obs.EdgeMap.Preliminary
public import SigmaModel.Proofs.Obs.EdgeMap.Pointwise
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import SigmaModel.Statements.Count.Families

/-! Absolute kernel bounds used for the residual in L960–L973. -/

public section

namespace SigmaModel.ObsEdgeMap

open scoped Matrix
open ObsFold

/-- A weighted row estimate controls each entry. -/
theorem pointwise_of_kernelLe {X Y : Type} {K : X → Y → ℝ} {d : X → Y → ℝ}
    {a r c : ℝ} (h : KernelLe d a K r c) (x : X) (y : Y) :
    |K x y| ≤ r * Real.exp (-a * d x y) := by
  have he := ((h.1 x).1.le_tsum y (fun _ _ => by positivity)).trans (h.1 x).2
  rw [Real.norm_eq_abs] at he
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa only [mul_comm] using he

/-- The coefficient norm bounds the actual edge kernel. -/
theorem lift_kernel_bound {β : EdgeCoef} {a B : ℝ} (h : β.DistLe 0 a B) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) a (edgeKer β) B B := by
  have hh := edgeKer_kernelLe h
  simp only [edgeKer, Pi.zero_apply, sub_zero] at hh ⊢
  exact hh

/-- The preliminary map has absolutely summable rows and columns. -/
theorem preMap_abs {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    AbsBound (preMap g) := by
  let b := Real.exp 26 * max 1 (A 2) / (g.side : ℝ)
  have h (e f : EdgeOf Lattice) : |preMap g e f| ≤
      b * Real.exp (-(2*(1:ℝ)) * (g.centreDist e.1 f.1 / g.side)) := by
    rcases e with ⟨x,i⟩
    dsimp only [b]
    simpa only [latticeDiff, List.length_nil, zero_add, pow_one, Prod.fst,
      mul_one, show 13 * (2:ℝ) = 26 by norm_num] using
        preMap_exp_bound hg (a := 2) (by norm_num) [] (by simp) x i f
  have hk := coarse_kernel_of_pointwise hg.lawful (a := 1) (by norm_num)
    (show 0 ≤ b by dsimp [b]; positivity) (preMap g) h (preMap_translate g)
  exact AbsBound.of_weighted (by norm_num)
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hk

end SigmaModel.ObsEdgeMap
