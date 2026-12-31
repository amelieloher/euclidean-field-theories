module

public import SigmaModel.Statements.Cal.Auxiliary
import SigmaModel.Proofs.Cal.WeightedAverage.Interpolation
import SigmaModel.Proofs.Stiff.GridStrip.Schur
import Mathlib.MeasureTheory.Function.L2Space

/-!
# `CalWeightedAverage`: weighted covariance summation and interpolation

Target `CalWeightedAverage.proof`, P2:L5048–5058 and L5120–5124. The covariances give
`‖f‖_2² ≤ C B ∑ π²` by the Schur test and the summability of the exponential on the torus, the
triangle inequality gives `‖f‖_{2p} ≤ M`, and `p` is interpolated between `2` and `2p`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

namespace CalWeightedAverage

/-- Schur test for a symmetric nonnegative kernel with bounded rows. -/
private theorem schur_le {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (w : ι → ι → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hsymm : ∀ x y, w x y = w y x)
    (K : ℝ) (hrow : ∀ x, ∑ y, w x y ≤ K) :
    ∑ x, ∑ y, π x * π y * w x y ≤ K * ∑ x, π x ^ 2 := by
  have h1 : ∑ x, ∑ y, π x ^ 2 * w x y ≤ K * ∑ x, π x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have h2 : ∑ x, ∑ y, π y ^ 2 * w x y = ∑ x, ∑ y, π x ^ 2 * w x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsymm]
  have h3 : ∑ x, ∑ y, π x * π y * w x y ≤
      ∑ x, ∑ y, (π x ^ 2 * w x y + π y ^ 2 * w x y) / 2 := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_right (two_mul_le_add_sq (π x) (π y)) (hw x y)
    linarith
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at h3
  rw [h2] at h3
  linarith

/-- The second moment of a weighted sum with exponentially decaying covariances. -/
private theorem integral_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R n : ℕ} [NeZero R] {c : ℝ} (hc : 0 < c) {B : ℝ} (hB : 0 ≤ B)
    (Z : Ω → Site R R → Amb n) (hZ : ∀ x, MemLp (fun ω => Z ω x) 2 μ)
    (hcov : ∀ x y, |∫ ω, inner ℝ (Z ω x) (Z ω y) ∂μ| ≤ B * Real.exp (-c * siteDist x y))
    (π : Site R R → ℝ) (hπ : ∀ x, 0 ≤ π x) :
    ∫ ω, ‖∑ x, π x • Z ω x‖ ^ 2 ∂μ ≤
      (2 * (1 + 1 / c)) ^ 2 * B * ∑ x, π x ^ 2 := by
  have hint (x y : Site R R) : Integrable (fun ω => inner ℝ (Z ω x) (Z ω y)) μ := by
    refine Integrable.mono' ((hZ x).norm.integrable_mul (hZ y).norm)
      ((hZ x).aestronglyMeasurable.inner (hZ y).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    exact norm_inner_le_norm _ _
  have hexpand : (fun ω => ‖∑ x, π x • Z ω x‖ ^ 2) =
      fun ω => ∑ x, ∑ y, π x * π y * inner ℝ (Z ω x) (Z ω y) := by
    funext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hsum : ∫ ω, ‖∑ x, π x • Z ω x‖ ^ 2 ∂μ =
      ∑ x, ∑ y, π x * π y * ∫ ω, inner ℝ (Z ω x) (Z ω y) ∂μ := by
    rw [hexpand, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (hint x y).const_mul _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => (hint x y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  have hsymm (x y : Site R R) : siteDist x y = siteDist y x := by
    unfold siteDist
    rw [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, ZMod.natAbs_valMinAbs_neg,
      ZMod.natAbs_valMinAbs_neg]
  have hschur := schur_le π (fun x y => Real.exp (-c * siteDist x y))
    (fun _ _ => Real.exp_nonneg _) (fun x y => by rw [hsymm]) _
    (fun x => GridStrip.sum_exp_dist hc x)
  calc ∫ ω, ‖∑ x, π x • Z ω x‖ ^ 2 ∂μ
      = ∑ x, ∑ y, π x * π y * ∫ ω, inner ℝ (Z ω x) (Z ω y) ∂μ := hsum
    _ ≤ ∑ x, ∑ y, B * (π x * π y * Real.exp (-c * siteDist x y)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [mul_left_comm B]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcov x y))
          (mul_nonneg (hπ x) (hπ y))
    _ = B * ∑ x, ∑ y, π x * π y * Real.exp (-c * siteDist x y) := by
        simp only [Finset.mul_sum]
    _ ≤ B * ((2 * (1 + 1 / c)) ^ 2 * ∑ x, π x ^ 2) := mul_le_mul_of_nonneg_left hschur hB
    _ = _ := by ring

/-- The `L²` norm is the root of the second moment. -/
private theorem toReal_eLpNorm_two {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  simp

/-- A convex combination of functions bounded in `Lq` obeys the same bound. -/
private theorem toReal_eLpNorm_sum_le {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {q : ℝ≥0∞} (hq : 1 ≤ q) {M : ℝ}
    (hM : 0 ≤ M) (Z : ι → Ω → E) (hZ : ∀ x, MemLp (Z x) q μ)
    (hZM : ∀ x, (eLpNorm (Z x) q μ).toReal ≤ M)
    (π : ι → ℝ) (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) :
    (eLpNorm (fun ω => ∑ x, π x • Z x ω) q μ).toReal ≤ M := by
  have h : eLpNorm (fun ω => ∑ x, π x • Z x ω) q μ ≤ ENNReal.ofReal M := by
    have heq : (fun ω => ∑ x, π x • Z x ω) = ∑ x, π x • Z x := by
      funext ω
      simp
    calc eLpNorm (fun ω => ∑ x, π x • Z x ω) q μ
        ≤ ∑ x, eLpNorm (π x • Z x) q μ := by
          rw [heq]
          exact eLpNorm_sum_le hq
      _ ≤ ∑ x, ENNReal.ofReal (π x * M) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hπ x), ENNReal.ofReal_mul (hπ x)]
          gcongr
          exact (ENNReal.le_ofReal_iff_toReal_le (hZ x).eLpNorm_ne_top hM).2 (hZM x)
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hπ x) hM,
            ← Finset.sum_mul, hπ1, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal hM h

/-- The statement, in named universes. -/
private theorem main.{u} : CalWeightedAverage.Stmt.{u} := by
  intro c hc
  refine ⟨(2 * (1 + 1 / c)) ^ 2, by positivity, ?_⟩
  intro R _ _ n Ω _ μ _ p hp B M hB hM Z hZ hcov π hπ hπ1 f a
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpE : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have h1p : (1 : ℝ≥0∞) ≤ 2 * p := le_trans one_le_two
    (le_mul_of_one_le_right' (one_le_two.trans hpE))
  have hp2p : (p : ℝ≥0∞) ≤ 2 * p := le_mul_of_one_le_left' one_le_two
  have h22p : (2 : ℝ≥0∞) ≤ 2 * p := le_mul_of_one_le_right' (one_le_two.trans hpE)
  have hZ2 (x : Site R R) : MemLp (fun ω => Z ω x) 2 μ := (hZ x).1.mono_exponent h22p
  have hf2p : MemLp f (2 * p : ℝ≥0∞) μ :=
    memLp_finsetSum _ fun x _ => (hZ x).1.const_smul (π x)
  have hfp : MemLp f (p : ℝ≥0∞) μ := hf2p.mono_exponent hp2p
  refine ⟨hfp, ?_⟩
  have hf2 : MemLp f 2 μ := hf2p.mono_exponent h22p
  have ha0 : 0 ≤ a := div_nonneg zero_le_one (by linarith)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := by
      change 1 / ((p : ℝ) - 1) ≤ 1
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hL2 : (eLpNorm f 2 μ).toReal ≤
      Real.sqrt ((2 * (1 + 1 / c)) ^ 2 * B * ∑ x, π x ^ 2) := by
    rw [toReal_eLpNorm_two hf2]
    exact Real.sqrt_le_sqrt (integral_norm_sq_le hc hB Z hZ2 hcov π hπ)
  have hL2p : (eLpNorm f (2 * p : ℝ≥0∞) μ).toReal ≤ M :=
    toReal_eLpNorm_sum_le h1p hM (fun x ω => Z ω x) (fun x => (hZ x).1)
      (fun x => by
        have := (hZ x).2
        rwa [euclidLp, ENNReal.coe_mul, ENNReal.coe_ofNat] at this) π hπ hπ1
  have hinterp := eLpNorm_le_two_rpow_mul_two_mul_rpow hfp.aestronglyMeasurable hp
  have hreal : euclidLp μ p f ≤
      (eLpNorm f 2 μ).toReal ^ a * (eLpNorm f (2 * p : ℝ≥0∞) μ).toReal ^ (1 - a) := by
    rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ha0 hf2.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg ha1 hf2p.eLpNorm_ne_top)) hinterp
  exact hreal.trans (mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg hL2 ha0)
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hL2p ha1)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

end CalWeightedAverage

/-- Weighted covariance summation and interpolation, P2:L5048–5058, L5120–5124. -/
theorem CalWeightedAverage.proof : CalWeightedAverage.Stmt := CalWeightedAverage.main

end SigmaModel
