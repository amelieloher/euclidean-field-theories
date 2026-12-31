module

public import SigmaModel.Proofs.Pin.LocalResidual.Coefficient
public import SigmaModel.Proofs.Pin.LocalResidual.Score
public import SigmaModel.Proofs.Pin.LocalResidual.Support
public import SigmaModel.Proofs.Pin.LocalResidual.Estimate

/-! The weighted local score contribution on the good event, L4555–L4561. -/

public section

open MeasureTheory
open scoped Matrix ENNReal
namespace SigmaModel.PinLocalResidual

open Bg Tools

private theorem block_norm_swap {G : Type} {n : ℕ}
    (C : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (h : PinAlternating C)
    (x y : G) : ‖pinBlock C x y‖ = ‖pinBlock C y x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change C (x,b) (y,a)^2 = C (y,a) (x,b)^2
  rw [h (x,b) (y,a), neg_sq]

theorem point_block_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hmajor : PinLocalMajorized D order X i B) (hpatch : PinPatchCoefficients D order X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (S : PinSource (X.Grp (i+1)) n) (x y : X.Grp i) :
    ‖pinBlock (D.pinLocalTensor order X i q V S) y x‖ ≤
      spinNoise D.strength^2 * (B*(1+Fintype.card (RotPlane n) +
        8*(Fintype.card (RotPlane n):ℝ)^2)) := by
  rw [block_norm_swap _ ((hpatch S).1 q V).1 y x]
  exact (Finset.single_le_sum (fun z _ => norm_nonneg
    (pinBlock (D.pinLocalTensor order X i q V S) x z)) (Finset.mem_univ y)).trans
      (coefficient_bound D order X i B hB hmajor q V S x)

open Classical in
theorem score_contraction_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (order : ℕ) (X : TorusChain) (i : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hmajor : PinLocalMajorized D order X i B) (hpatch : PinPatchCoefficients D order X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (S : PinSource (X.Grp (i+1)) n) (x : X.Grp i) (score : LiftLabel (X.Grp i) n → ℝ) :
    (∑ y, ‖pinBlock (D.pinLocalTensor order X i q V S) y x‖ * ‖liftAtSite score y‖) ≤
      spinNoise D.strength^2 * (B*(1+Fintype.card (RotPlane n) +
        8*(Fintype.card (RotPlane n):ℝ)^2)) *
        ∑ y ∈ inputSupport X i (Real.log D.strength) x, ‖liftAtSite score y‖ := by
  let T := inputSupport X i (Real.log D.strength) x
  let C := D.pinLocalTensor order X i q V S
  have hz (y : X.Grp i) (hy : y ∉ T) : pinBlock C y x = 0 := by
    ext τ
    change C (y,τ.1) (x,τ.2) = 0
    apply ((hpatch S).2 (y,τ.1) (x,τ.2)).2.1 q V
    rw [Tools.dist_symm]
    exact lt_of_not_ge (fun hd => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩))
  have he : (∑ y, ‖pinBlock C y x‖ * ‖liftAtSite score y‖) =
      ∑ y ∈ T, ‖pinBlock C y x‖ * ‖liftAtSite score y‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro y _ hy
    rw [hz y hy, norm_zero, zero_mul]
  change (∑ y, ‖pinBlock C y x‖ * ‖liftAtSite score y‖) ≤ _
  rw [he, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (point_block_bound D order X i B hB hmajor hpatch q V S x y)
      (norm_nonneg _)

/-- The sum of finitely many sitewise score norms with a constant prefactor. -/
theorem score_sum_norm {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p A Q : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (T : Finset G)
    (f : G → Ω → ℝ) (hf : ∀ y ∈ T, eLpNorm (f y) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal Q) :
    eLpNorm (fun q => A * ∑ y ∈ T, f y q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (A * (T.card:ℝ) * Q) := by
  let u : Ω → ℝ := ∑ y ∈ T, f y
  have he : (fun q => A * ∑ y ∈ T, f y q) = A • u := by
    funext q
    simp [u, Finset.sum_apply, smul_eq_mul]
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal hA,
    mul_assoc, ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply mul_le_mul_right
  calc
    eLpNorm u (ENNReal.ofReal p) μ ≤ ∑ y ∈ T, eLpNorm (f y) (ENNReal.ofReal p) μ :=
      eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ ∑ _y ∈ T, ENNReal.ofReal Q := Finset.sum_le_sum hf
    _ = _ := by simp [nsmul_eq_mul]

end SigmaModel.PinLocalResidual
