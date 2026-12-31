module

public import SigmaModel.Proofs.Drift.OneStep.StripAlgebra
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.Schur.Input
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Strip estimates under entrywise limits

L2410–L2412. A bound for scalar difference quotients passes to
the derivative on a narrower strip with its original constant.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

private theorem cosine_decay_term {p : Fin 2 → ℂ} {h : ℝ} (hp : ∀ i, |(p i).im| < h)
    (x : Lattice) :
    ‖Complex.cos (∑ i, p i * (x i : ℂ))‖ ≤ Real.exp (h * latticeSize x) := by
  let z := ∑ i, p i * (x i : ℂ)
  have hz : |z.im| ≤ h * latticeSize x := by
    simp only [z, Complex.im_sum, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      mul_zero, zero_add, latticeSize, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp i).le (abs_nonneg _)
  have hn := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [← Complex.two_cos, norm_mul] at hn
  norm_num [Complex.norm_ofNat, Complex.norm_exp, Complex.mul_re, Complex.I_re,
    Complex.I_im] at hn
  exact (show ‖Complex.cos z‖ ≤ Real.exp |z.im| by
    linarith [Real.exp_le_exp.mpr (le_abs_self z.im),
      Real.exp_le_exp.mpr (neg_le.mp (neg_abs_le z.im))]).trans (Real.exp_le_exp.mpr hz)

/-- Entrywise convergence under a stronger strip bound preserves the same
constant in the weaker strip. The filter can be a punctured neighborhood. -/
theorem stripNorm_le_of_entrywise_limit {J : Type} {l : Filter J} [l.NeBot]
    {c h B : ℝ} (hh : 0 < h) (hc : 4 * h < c) (hB : 0 ≤ B)
    {f : J → Lattice → ℝ} {g : Lattice → ℝ}
    (hlim : ∀ x, Tendsto (fun j => f j x) l (𝓝 (g x)))
    (hbound : ∀ᶠ j in l,
      (Summable (fun x => |f j x| * Real.exp (c * latticeSize x))) ∧
      (∀ x, f j (-x) = f j x) ∧ driftStripNorm (f j) c ≤ ENNReal.ofReal B) :
    driftStripNorm g h ≤ ENNReal.ofReal B := by
  have hcpos : 0 < c := by linarith
  have hb : ∀ᶠ j in l, ∀ x, |f j x| ≤ B * Real.exp (-(c / 2) * latticeSize x) :=
    hbound.mono fun _ ⟨hS, hE, hN⟩ => DriftSchur.stripKernelDecay hcpos hB hS hE hN
  refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
  have hlim' (x : Lattice) :
      Tendsto (fun j => (f j x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ))) l
        (𝓝 ((g x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ)))) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim x))).mul_const _
  let M (x : Lattice) := B * Real.exp (-(c / 2 - h) * euclNorm x)
  have hM := (DriftHighPrediction.lattice_exp_summable (show 0 < c / 2 - h by linarith)).mul_left B
  have hmaj : ∀ᶠ j in l, ∀ x, ‖(f j x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ))‖ ≤ M x := by
    filter_upwards [hb] with j hj x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hj x) (cosine_decay_term hp x) (norm_nonneg _) (by positivity)).trans ?_
    dsimp only [M]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    linarith [mul_le_mul_of_nonneg_left (euclNorm_le_latticeSize x)
      (show 0 ≤ c / 2 - h by linarith)]
  have hsym : Tendsto (fun j => driftStripSymbol (f j) p) l (𝓝 (driftStripSymbol g p)) :=
    tendsto_tsum_of_dominated_convergence hM hlim' hmaj
  refine le_of_tendsto hsym.norm (hbound.mono fun j hj => ?_)
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((le_iSup₂_of_le p (fun i => (hp i).trans (show h < c by linarith)) le_rfl).trans hj.2.2)

/-- Exponentially decaying scalar entries bound the whole strip with a
period-independent sum. -/
theorem stripNorm_of_decay {c h B : ℝ} (hh : 0 < h) (hc : 2 * h < c) (hB : 0 ≤ B)
    {k : Lattice → ℝ} (hk : ∀ x, |k x| ≤ B * Real.exp (-c * euclNorm x)) :
    driftStripNorm k h ≤ ENNReal.ofReal (B * DriftHighPrediction.latticeExpSum (c - 2 * h)) := by
  refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
  let M (x : Lattice) := B * Real.exp (-(c - 2 * h) * euclNorm x)
  have hs : Summable M := (DriftHighPrediction.lattice_exp_summable (sub_pos.mpr hc)).mul_left B
  have hmaj (x : Lattice) :
      ‖(k x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ))‖ ≤ M x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hk x) (cosine_decay_term hp x) (norm_nonneg _) (by positivity)).trans ?_
    dsimp only [M]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    linarith [mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm x) hh.le]
  have ht := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj
  exact (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hmaj hs).trans_eq
    (tsum_mul_left : (∑' x, M x) = _))

end SigmaModel.DriftMapOneStepBounds
