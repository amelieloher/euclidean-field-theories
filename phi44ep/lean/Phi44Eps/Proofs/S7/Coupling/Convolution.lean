module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Lattice convolution in the beta coefficient

The three independent sites in (e.flow.beta), paper line 2022.
-/

public noncomputable section

open scoped ENNReal

namespace Phi44Eps.Proofs.Coupling

/-- The probability weight of three independent sites. -/
@[expose] def tripleWeight (q : Site → ℝ) (p : Site × Site × Site) : ℝ :=
  q p.1 * (q p.2.1 * q p.2.2)

/-- The three sites with their sum in the first coordinate in place of the third site. -/
@[expose] def sumTriple : (Site × Site × Site) ≃ (Site × Site × Site) where
  toFun p := (p.1 + p.2.1 + p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1 - p.2.1 - p.2.2)
  left_inv p := by
    apply Prod.ext
    · change p.1 = p.1
      rfl
    · apply Prod.ext
      · rfl
      · change p.1 + p.2.1 + p.2.2 - p.1 - p.2.1 = p.2.2
        abel
  right_inv p := by simp

theorem hasSum_mul_pair {X Y : Type*} {f : X → ℝ} {g : Y → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : X × Y => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem tripleWeight_hasSum {q : Site → ℝ} (hq : HasSum q 1) :
    HasSum (tripleWeight q) 1 := by
  change HasSum (fun p : Site × Site × Site => q p.1 * (q p.2.1 * q p.2.2)) 1
  simpa only [one_mul] using hasSum_mul_pair hq (hasSum_mul_pair hq hq)

theorem summable_triple_test {q k : Site → ℝ} (hq : HasSum q 1) (hq0 : ∀ x, 0 ≤ q x)
    {A : ℝ} (hk : ∀ x, |k x| ≤ A) :
    Summable fun p : Site × Site × Site => k (p.1 + p.2.1 + p.2.2) * tripleWeight q p := by
  apply Summable.of_norm_bounded ((tripleWeight_hasSum hq).summable.mul_left A)
  intro p
  have hp : 0 ≤ tripleWeight q p := mul_nonneg (hq0 _) (mul_nonneg (hq0 _) (hq0 _))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (hk _) hp

private def sumPair : (Site × Site) ≃ (Site × Site) where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem summable_pair_test {q : Site → ℝ} (hq : HasSum q 1) (hq0 : ∀ x, 0 ≤ q x)
    (x : Site) : Summable fun p : Site × Site => q p.1 * q p.2 * q (x - p.1 - p.2) := by
  have hle (y : Site) : q y ≤ 1 := hq.tsum_eq ▸ hq.summable.le_tsum y (fun z _ => hq0 z)
  refine (hasSum_mul_pair hq hq).summable.of_nonneg_of_le
    (fun p => mul_nonneg (mul_nonneg (hq0 _) (hq0 _)) (hq0 _)) ?_
  intro p
  exact mul_le_of_le_one_right (mul_nonneg (hq0 _) (hq0 _)) (hle _)

theorem siteConv_three_eq {q : Site → ℝ} (hq : HasSum q 1) (hq0 : ∀ x, 0 ≤ q x)
    (x : Site) : siteConv (siteConv q q) q x = ∑' p : Site × Site, q p.1 * q p.2 * q (x - p.1 - p.2) := by
  let f (p : Site × Site) := q p.1 * q p.2 * q (x - p.1 - p.2)
  have hf : Summable f := summable_pair_test hq hq0 x
  have hs : Summable (fun p => f ((sumPair).symm p)) :=
    (sumPair).symm.summable_iff.mpr hf
  rw [← (sumPair).symm.tsum_eq f, hs.tsum_prod]
  refine tsum_congr fun y => ?_
  rw [siteConv, ← tsum_mul_right]
  refine tsum_congr fun a => ?_
  change q a * q (y - a) * q (x - y) = q a * q (y - a) * q (x - a - (y - a))
  congr 2
  abel

theorem tsum_triple_test {q k : Site → ℝ} (hq : HasSum q 1) (hq0 : ∀ x, 0 ≤ q x)
    {A : ℝ} (hk : ∀ x, |k x| ≤ A) :
    (∑' x : Site, k x * siteConv (siteConv q q) q x) =
      ∑' p : Site × Site × Site, k (p.1 + p.2.1 + p.2.2) * tripleWeight q p := by
  let f (p : Site × Site × Site) := k (p.1 + p.2.1 + p.2.2) * tripleWeight q p
  have hf : Summable f := summable_triple_test hq hq0 hk
  have hs : Summable (fun p => f (sumTriple.symm p)) := sumTriple.symm.summable_iff.mpr hf
  rw [← sumTriple.symm.tsum_eq f, hs.tsum_prod]
  refine tsum_congr fun x => ?_
  rw [siteConv_three_eq hq hq0, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  change k x * (q p.1 * q p.2 * q (x - p.1 - p.2)) =
    k (p.1 + p.2 + (x - p.1 - p.2)) * (q p.1 * (q p.2 * q (x - p.1 - p.2)))
  rw [show p.1 + p.2 + (x - p.1 - p.2) = x by abel, mul_assoc (q p.1)]

/-- A bound at any positive length, used for absolute convergence. -/
theorem smoothingKernel_abs_le_one (R : ℝ) (x : Site) : |smoothingKernel R x| ≤ 1 := by
  rw [smoothingKernel, abs_of_nonneg (Kernels.heatKernel_nonneg (sq_nonneg R) x)]
  exact Kernels.heatKernel_le_one (sq_nonneg R) x

theorem profileWeight_neg {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}
    (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) :
    profileWeight ε g lam R (-x) = profileWeight ε g lam R x := by
  have a := FlowRunning.pairMoment_cut hp hR x 0
  have b := FlowRunning.pairMoment_cut hp hR 0 x
  unfold profileWeight
  congr 1
  calc
    twoPoint (cutLaw ε g lam R 0) (-x) = pairMoment (cutLaw ε g lam R 0) x 0 := by
      simpa only [zero_sub] using a.symm
    _ = pairMoment (cutLaw ε g lam R 0) 0 x := by simp only [pairMoment, mul_comm]
    _ = twoPoint (cutLaw ε g lam R 0) x := by simpa only [sub_zero] using b

end Phi44Eps.Proofs.Coupling
