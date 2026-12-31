module

public import SigmaModel.Proofs.Obs.Trace.Folding
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Periodic image error for the propagated covariance (L915-L918). -/

public section

namespace SigmaModel.ObsTrace
open ObsTorus ObsFold

namespace TraceTower
variable (D : TraceTower) (X : TorusChain)

theorem image_error {j k h : ℕ} (hX : X.IsCompatible D.grid j) (hh : k + h < j)
    {n : ℝ} (hLong : (X.per (k + h)).Long n) (x : Lattice) :
    |D.foldedVariance X k h ((X.per k).proj x) ((X.per k).proj x) -
      D.varianceKernel k h x x| ≤
        D.B * D.M * D.B * Real.exp (-(D.a / 2) * n) *
          DriftHighPrediction.latticeExpSum (D.a / 2) := by
  classical
  let T := X.per k
  let U := X.per (k + h)
  let I := {y : Lattice // T.proj y = T.proj x}
  let x₀ : I := ⟨x, rfl⟩
  let e (y : I) := D.anc k h y.val - D.anc k h x
  have hcoarse := LiftBandFine.coarse_pow D.φ D.L X hX k h hh.le
  have he (y : I) : U.proj (e y) = 0 ∧ y.val = x + D.L ^ h • e y := by
    have hz : T.proj (y.val - x) = 0 := by rw [map_sub, y.property, sub_self]
    obtain ⟨Z,hZ,hz'⟩ := (hcoarse _).mp hz
    rw [LiftBandFine.ordinary_mat] at hz'
    have hv : y.val = x + D.L ^ h • Z := by rw [← hz']; abel
    have heq : e y = Z := by
      change D.anc k h y.val - D.anc k h x = Z
      rw [hv, D.anc_shift, add_sub_cancel_left]
    rw [heq]
    exact ⟨hZ,hv⟩
  have hinj : Function.Injective e := by
    intro y z hyz
    apply Subtype.ext
    rw [(he y).2, hyz, ← (he z).2]
  have hn (y : I) (hy : y ≠ x₀) : n ≤ euclNorm (e y) := by
    apply hLong (e y) _ (he y).1
    intro hzero
    apply hy
    apply Subtype.ext
    simpa only [hzero, smul_zero, add_zero] using (he y).2
  have hA : AbsBound (D.varianceKernel k h) :=
    AbsBound.of_weighted D.rate_pos.le (fun _ _ => euclNorm_nonneg _)
      (D.variance_weighted k h)
  have hs : Summable (fun y : I => ‖D.varianceKernel k h x y.val‖) := (hA.row x).subtype _
  rw [D.foldedVariance_at_lift X hX hh]
  change |(∑' y : I, D.varianceKernel k h x y.val) - D.varianceKernel k h x x| ≤ _
  rw [hs.of_norm.tsum_eq_add_tsum_ite x₀, add_sub_cancel_left]
  let f (y : I) := if y = x₀ then (0 : ℝ) else D.varianceKernel k h x y.val
  change |∑' y : I, f y| ≤ _
  have hf : Summable (fun y : I => |f y|) := hs.of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun y => by dsimp [f]; split_ifs <;> simp)
  let b := D.B * D.M * D.B * Real.exp (-(D.a / 2) * n)
  have hb : 0 ≤ b := by have := D.row_pos; have := D.cov_pos; dsimp [b]; positivity
  let w (z : Lattice) := b * Real.exp (-(D.a / 2) * euclNorm z)
  have hw : Summable w := (DriftHighPrediction.lattice_exp_summable
    (half_pos D.rate_pos)).mul_left b
  have hle (y : I) : |f y| ≤ w (e y) := by
    by_cases hy : y = x₀
    · simp only [f, hy, ite_true, abs_zero]
      exact mul_nonneg hb (Real.exp_nonneg _)
    · simp only [f, hy, ite_false]
      refine (D.variance_entry k h x y.val).trans ?_
      change D.B * D.M * D.B * Real.exp (-D.a * euclNorm (e y)) ≤ _
      dsimp [w, b]
      rw [mul_assoc (D.B * D.M * D.B), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by
        have := D.row_pos
        have := D.cov_pos
        positivity)
      have hh' := mul_le_mul_of_nonneg_left (hn y hy) D.rate_pos.le
      linarith only [hh']
  calc
    _ ≤ ∑' y, |f y| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := f) (by simpa only [Real.norm_eq_abs] using hf)
    _ ≤ ∑' z, w z := Summable.tsum_le_tsum_of_inj e hinj
      (fun z _ => mul_nonneg hb (Real.exp_nonneg _)) hle hf hw
    _ = _ := by rw [show (∑' z, w z) = b * DriftHighPrediction.latticeExpSum (D.a / 2) from
        tsum_mul_left]

end TraceTower
end SigmaModel.ObsTrace
