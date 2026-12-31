module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Proofs.Obs.Trace.Star
public import SigmaModel.Proofs.Tools.Kernels.Folding
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Weighted folding for LiftPredMatrices, L4184 and L4194. -/

public section

namespace SigmaModel.LiftPredMatricesAux

/-- A nonnegative weight on a quotient can be pulled back before folding an
absolutely summable signed row. -/
theorem fold_moment_le {Y Q : Type*} [Fintype Q] (p : Y → Q) (f : Y → ℝ)
    (w : Q → ℝ) (hw : ∀ q, 0 ≤ w q) (hf : Summable fun y => |f y|)
    (hs : Summable fun y => w (p y) * |f y|) :
    (∑ q, w q * |∑' y : {y // p y = q}, f y.val|) ≤
      ∑' y, w (p y) * |f y| := by
  let e := Equiv.sigmaFiberEquiv p
  have he : Summable (fun a : (q : Q) × {y // p y = q} =>
      w (p a.2.val) * |f a.2.val|) := e.summable_iff.mpr hs
  calc
    _ ≤ (∑ q, ∑' y : {y // p y = q}, w (p y.val) * |f y.val|) := by
      refine Finset.sum_le_sum fun q _ => ?_
      have hh : Summable (fun y : {y // p y = q} => ‖f y.val‖) := by
        simpa only [Real.norm_eq_abs, Function.comp_def] using hf.subtype (fun y => p y = q)
      have hb := norm_tsum_le_tsum_norm hh
      have heq : (∑' y : {y // p y = q}, w (p y.val) * |f y.val|) =
          w q * ∑' y : {y // p y = q}, |f y.val| := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro y
        rw [y.property]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hb) (hw q)
    _ = (∑' q : Q, ∑' y : {y // p y = q}, w (p y.val) * |f y.val|) :=
      (tsum_fintype _).symm
    _ = (∑' a : (q : Q) × {y // p y = q}, w (p a.2.val) * |f a.2.val|) :=
      he.tsum_sigma.symm
    _ = _ := e.tsum_eq (fun y => w (p y) * |f y|)

/-- The cubic bulk row budget bounds its unweighted absolute mass. -/
theorem star_abs_bound {c B : ℝ} (hc : 0 ≤ c) {z : Lattice} {f : Lattice → ℝ}
    (hf : StarLe c z f B) :
    Summable (fun y => |f y|) ∧ (∑' y, |f y|) ≤ B := by
  refine ⟨ObsTrace.star_summable hc hf, Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) ?_⟩
  intro S
  refine (Finset.sum_le_sum fun y _ => ?_).trans (hf S)
  exact le_mul_of_one_le_left (abs_nonneg _)
    (ObsTrace.one_le_weight hc (Real.sqrt_nonneg _))

/-- The first graph-distance moment of a folded row is controlled by its cubic bulk budget. -/
theorem fold_star_moment {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    {c B : ℝ} (hc : 0 ≤ c) {z : Lattice} {f : Lattice → ℝ} (hf : StarLe c z f B) :
    (∑ q : G, (T.graphDist (T.proj z) q : ℝ) *
      |∑' y : {y // T.proj y = q}, f y.val|) ≤ 2 * B := by
  let w (q : G) := (T.graphDist (T.proj z) q : ℝ)
  let F (y : Lattice) := 2 * (ObsTrace.weight c (euclNorm (y-z)) * |f y|)
  have hF (y : Lattice) : 0 ≤ F y := by
    exact mul_nonneg (by norm_num) (mul_nonneg
      (ObsTrace.weight_nonneg _ (Real.sqrt_nonneg _)) (abs_nonneg _))
  have hsum : ∀ S : Finset Lattice, ∑ y ∈ S, F y ≤ 2 * B := by
    intro S
    simp only [F, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf S) (by norm_num)
  have hle (y : Lattice) : w (T.proj y) * |f y| ≤ F y := by
    have hd : w (T.proj y) ≤ 2 * euclNorm (y-z) := by
      exact (Nat.cast_le.mpr (ObsLoads.graphDist_le T (z := y-z) (map_sub _ _ _))).trans
        (DriftHighPrediction.stepNorm_le_two_eucl _)
    have hr : 0 ≤ euclNorm (y-z) := Real.sqrt_nonneg _
    have he : euclNorm (y-z) ≤ ObsTrace.weight c (euclNorm (y-z)) := by
      unfold ObsTrace.weight
      have hp : euclNorm (y-z) ≤ (1 + euclNorm (y-z)) ^ 3 := by
        calc
          _ ≤ 1 + euclNorm (y-z) := by linarith
          _ ≤ _ := by simpa using
            (pow_le_pow_right₀ (show 1 ≤ 1 + euclNorm (y-z) by linarith)
              (show 1 ≤ (3 : ℕ) by decide))
      exact hp.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg hc hr)))
    dsimp only [F]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
      (abs_nonneg _)
  have hs := summable_of_sum_le hF hsum
  have hs' := hs.of_nonneg_of_le (fun y => show 0 ≤ w (T.proj y) * |f y| by positivity) hle
  exact (fold_moment_le T.proj f w (fun _ => Nat.cast_nonneg _)
    (star_abs_bound hc hf).1 hs').trans
    ((hs'.tsum_le_tsum hle hs).trans (Real.tsum_le_of_sum_le hF hsum))

end SigmaModel.LiftPredMatricesAux
