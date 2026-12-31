module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
import SigmaModel.Proofs.Obs.Loads.Distance

/-! Absolute row products and exponentially bounded kernels, P2:L2433. -/

public section

namespace SigmaModel.Pred.Prediction

open ObsFold

/-- Summing a row product with a uniformly absolutely summable family of rows. -/
theorem row_product_sum {X Y : Type} {f : X → ℝ} {J : X → Y → ℝ}
    (hf : Summable (fun x => |f x|)) {N : ℝ}
    (hJ : ∀ x, Summable (fun y => |J x y|) ∧ (∑' y, |J x y|) ≤ N) :
    Summable (fun p : X × Y => f p.1 * J p.1 p.2) ∧
      (∑' y, ∑' x, f x * J x y) = ∑' x, f x * ∑' y, J x y := by
  have hp : Summable (fun p : X × Y => |f p.1 * J p.1 p.2|) := by
    apply (summable_prod_of_nonneg (fun p => abs_nonneg (f p.1 * J p.1 p.2))).mpr
    constructor
    · intro x
      simpa only [abs_mul] using (hJ x).1.mul_left |f x|
    · simp only [abs_mul, tsum_mul_left]
      exact (hf.mul_right N).of_nonneg_of_le
        (fun x => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
        (fun x => mul_le_mul_of_nonneg_left (hJ x).2 (abs_nonneg _))
  have hs : Summable (fun p : X × Y => f p.1 * J p.1 p.2) :=
    (by simpa only [Real.norm_eq_abs] using hp : Summable
      (fun p : X × Y => ‖f p.1 * J p.1 p.2‖)).of_norm
  refine ⟨hs, ?_⟩
  rw [hs.tsum_comm]
  simp only [tsum_mul_left]

/-- Exponential decay in the lattice step distance gives absolute summability. -/
theorem step_exp_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun x : Lattice => Real.exp (-a * stepNorm x)) := by
  apply (DriftMapFold.summable_lattice_exp ha).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _)
  intro x
  exact Real.exp_le_exp.mpr (by
    nlinarith only [ObsLoads.euclNorm_le_stepNorm x, ha])

/-- Uniform absolute row and column masses for a lattice kernel with entry decay. -/
theorem abs_bound_exp {K : Lattice → Lattice → ℝ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (h : ∀ x y, |K x y| ≤ B * Real.exp (-a * stepNorm (x-y))) : AbsBound K := by
  let m (z : Lattice) := B * Real.exp (-a * stepNorm z)
  have hm : Summable m := (step_exp_summable ha).mul_left B
  have hn (z : Lattice) : 0 ≤ m z := by dsimp [m]; positivity
  have H (e : Lattice ≃ Lattice) (f : Lattice → ℝ)
      (hf : ∀ z, |f z| ≤ m (e z)) :
      Summable (fun z => ‖f z‖) ∧ (∑' z, ‖f z‖) ≤ ∑' z, m z := by
    have hs := e.summable_iff.mpr hm
    have hs' : Summable (fun z => ‖f z‖) := hs.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hf z)
    refine ⟨hs', (hs'.tsum_le_tsum (fun z => by
      simpa only [Real.norm_eq_abs,Function.comp_apply] using hf z)
      hs).trans_eq (e.tsum_eq m)⟩
  refine ⟨∑' z, m z, ∑' z, m z, tsum_nonneg hn, tsum_nonneg hn, ?_⟩
  simp only [KernelLe, Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
  constructor
  · intro x
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft x)
    exact H e (K x) (fun y => by simpa [m,e,sub_eq_add_neg] using h x y)
  · intro y
    exact H (Equiv.subRight y) (fun x => K x y) (fun x => h x y)

end SigmaModel.Pred.Prediction

