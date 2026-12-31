module

public import SigmaModel.Proofs.Obs.Trace.Tower
import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra

/-! Decay and absolute row sums of propagated covariances (L908-L918). -/

public section

namespace SigmaModel.ObsTrace
open ObsTorus ObsFold

/-- Pointwise estimate for a product, using a row bound of the first factor and a column bound
of the second. -/
theorem product_entry {X Y Z : Type} {K : X → Y → ℝ} {J : Y → Z → ℝ}
    {d₁ : X → Y → ℝ} {d₂ : Y → Z → ℝ} {d₃ : X → Z → ℝ} {a r s u v : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hK : KernelLe d₁ a K r u) (hJ : KernelLe d₂ a J v s)
    (hd : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) (x : X) (z : Z) :
    |kerMul K J x z| ≤ r * s * Real.exp (-a * d₃ x z) := by
  let f (y : Y) := Real.exp (a * d₁ x y) * ‖K x y‖
  let g (y : Y) := Real.exp (a * d₂ y z) * ‖J y z‖
  let D := Real.exp (-a * d₃ x z)
  have hf : Summable f := (hK.1 x).1
  have hgle (y : Y) : g y ≤ s :=
    ((hJ.2 z).1.le_tsum y (fun _ _ => by positivity)).trans (hJ.2 z).2
  have hle (y : Y) : ‖K x y * J y z‖ ≤ (D * s) * f y := by
    have hE : Real.exp (-a * (d₁ x y + d₂ y z)) ≤ D := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (hd x y z) (neg_nonpos.mpr ha)
    have hF : 0 ≤ f y := by dsimp [f]; positivity
    have hG : 0 ≤ g y := by dsimp [g]; positivity
    calc
      _ = Real.exp (-a * (d₁ x y + d₂ y z)) * (f y * g y) := by
        dsimp [f,g]
        rw [abs_mul]
        have he : Real.exp (-a * (d₁ x y + d₂ y z)) *
            (Real.exp (a * d₁ x y) * Real.exp (a * d₂ y z)) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          rw [show -a * (d₁ x y + d₂ y z) + (a * d₁ x y + a * d₂ y z) = 0 by ring,
            Real.exp_zero]
        calc
          _ = 1 * (|K x y| * |J y z|) := (one_mul _).symm
          _ = _ := by rw [← he]; ring
      _ ≤ D * (f y * s) := by
        exact mul_le_mul hE (mul_le_mul_of_nonneg_left (hgle y) hF)
          (mul_nonneg hF hG) (Real.exp_nonneg _)
      _ = _ := by ring
  have hp := (hf.mul_left (D * s)).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  change |∑' y, K x y * J y z| ≤ _
  calc
    _ ≤ ∑' y, ‖K x y * J y z‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hp
    _ ≤ ∑' y, (D * s) * f y := hp.tsum_le_tsum hle (hf.mul_left _)
    _ = (D * s) * (∑' y, f y) := tsum_mul_left
    _ ≤ (D * s) * r := mul_le_mul_of_nonneg_left (hK.1 x).2 (by dsimp [D]; positivity)
    _ = _ := by dsimp [D]; ring

private theorem sub_triangle (x y z : Lattice) :
    euclNorm (z - x) ≤ euclNorm (y - x) + euclNorm (z - y) := by
  convert euclNorm_add_le (y - x) (z - y) using 2
  abel

namespace TraceTower

variable (D : TraceTower)

/-- The covariance of the propagated error at depth `h`. -/
@[expose] noncomputable def varianceKernel (k h : ℕ) : Lattice → Lattice → ℝ :=
  kerMul (kerMul (D.row k h) (D.C (k + h))) (kerT (D.row k h))

theorem left_weighted (k h : ℕ) :
    KernelLe (fun x u => euclNorm (u - D.anc k h x)) D.a
      (kerMul (D.row k h) (D.C (k + h))) (D.B * D.M)
      ((D.L : ℝ) ^ (2 * h) * D.B * D.M) := by
  have h := Bg.KernelProduct.proof Lattice Lattice Lattice ℝ
    (fun x u => euclNorm (u - D.anc k h x)) (fun x y => euclNorm (x - y))
    (fun x u => euclNorm (u - D.anc k h x)) D.a (D.row k h) (D.C (k + h))
    D.B ((D.L : ℝ) ^ (2 * h) * D.B) D.M D.M
    D.rate_pos.le D.row_pos.le (by have := D.row_pos; positivity) D.cov_pos.le D.cov_pos.le
    (fun _ _ => euclNorm_nonneg _) (fun _ _ => euclNorm_nonneg _)
    (fun x y z => by
      rw [← neg_sub z y, euclNorm_neg]
      exact sub_triangle (D.anc k h x) y z)
    (D.chain_weighted k h) (D.cov (k + h))
  exact h.2

theorem variance_weighted (k h : ℕ) :
    KernelLe (fun x y => euclNorm (D.anc k h y - D.anc k h x)) D.a
      (D.varianceKernel k h)
      ((D.B * D.M) * ((D.L : ℝ) ^ (2 * h) * D.B))
      (((D.L : ℝ) ^ (2 * h) * D.B * D.M) * D.B) := by
  have hb := D.row_pos
  have hm := D.cov_pos
  exact (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ
    (fun x u => euclNorm (u - D.anc k h x))
    (fun u y => euclNorm (u - D.anc k h y))
    (fun x y => euclNorm (D.anc k h y - D.anc k h x)) D.a
    (kerMul (D.row k h) (D.C (k + h))) (kerT (D.row k h))
    (D.B * D.M) ((D.L : ℝ) ^ (2 * h) * D.B * D.M)
    ((D.L : ℝ) ^ (2 * h) * D.B) D.B D.rate_pos.le
    (by positivity) (by positivity) (by positivity) hb.le
    (fun _ _ => euclNorm_nonneg _) (fun _ _ => euclNorm_nonneg _)
    (fun x u y => by
      rw [← neg_sub (D.anc k h y) u, euclNorm_neg]
      exact sub_triangle (D.anc k h x) u (D.anc k h y))
    (D.left_weighted k h) ⟨(D.chain_weighted k h).2, (D.chain_weighted k h).1⟩).2

theorem variance_entry (k h : ℕ) (x y : Lattice) :
    |D.varianceKernel k h x y| ≤ D.B * D.M * D.B *
      Real.exp (-D.a * euclNorm (D.anc k h y - D.anc k h x)) :=
  product_entry (d₃ := fun x y => euclNorm (D.anc k h y - D.anc k h x))
    D.rate_pos.le D.row_pos.le (D.left_weighted k h)
    (show KernelLe (fun u y => euclNorm (u - D.anc k h y)) D.a (kerT (D.row k h))
      ((D.L : ℝ) ^ (2 * h) * D.B) D.B from
        ⟨(D.chain_weighted k h).2, (D.chain_weighted k h).1⟩)
    (fun x u y => by
      rw [← neg_sub (D.anc k h y) u, euclNorm_neg]
      exact sub_triangle (D.anc k h x) u (D.anc k h y)) x y

end TraceTower
end SigmaModel.ObsTrace
