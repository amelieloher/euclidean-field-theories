module

public import SigmaModel.Proofs.Exp.WeightFactor.PowerDifference
public import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Perturbation of the scalar window defect series (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

open MeasureTheory Bg.ChartEstimates
open scoped Matrix Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pointwise difference of the integrable resolvent insertions. -/
theorem resolvent_insertion_difference (C D U V : Matrix ι ι ℝ)
    {B e v : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (hv : 0 ≤ v)
    (hD : ‖D‖ ≤ B/(1+v)) (hU : ‖U‖ ≤ 1/4/(1+v))
    (hV : ‖V‖ ≤ 1/4/(1+v))
    (hCD : ‖C-D‖ ≤ e/(1+v)) (hUV : ‖U-V‖ ≤ e/(1+v)) (k : ℕ) :
    ‖C*(-U)^(k+1)-D*(-V)^(k+1)‖ ≤ (B+1)*e*(1/2 : ℝ)^k*(1+v^2)⁻¹ := by
  have hv' : 0 < 1+v := by linarith
  have hq : (1/4 : ℝ)/(1+v) ≤ 1/4 := div_le_self (by norm_num) (by linarith)
  have hU' : ‖-U‖ ≤ 1/4 := by simpa only [norm_neg] using hU.trans hq
  have hV' : ‖-V‖ ≤ 1/4 := by simpa only [norm_neg] using hV.trans hq
  have hp : ‖(-U)^(k+1)‖ ≤ (1/2 : ℝ)^k / (1+v) := by
    refine (norm_pow_le' _ (by omega)).trans ?_
    rw [pow_succ,norm_neg]
    calc
      _ ≤ (1/4 : ℝ)^k*(1/4/(1+v)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hU.trans hq) _) hU
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/4 : ℝ))
          (by norm_num : (1/4 : ℝ) ≤ 1/2) k
        apply (le_div_iff₀ hv').2
        rw [mul_assoc,div_mul_cancel₀ _ hv'.ne']
        exact (mul_le_of_le_one_right (by positivity) (by norm_num : (1/4:ℝ) ≤ 1)).trans hh
  have hd : ‖(-U)^(k+1)-(-V)^(k+1)‖ ≤ (1/2 : ℝ)^k*(e/(1+v)) := by
    have h := contraction_power_difference (-U) (-V) hU' hV' k
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [neg_sub_neg, norm_sub_rev]
  calc
    _ ≤ ‖C-D‖*‖(-U)^(k+1)‖ + ‖D‖*‖(-U)^(k+1)-(-V)^(k+1)‖ :=
      norm_mul_difference _ _ _ _
    _ ≤ (e/(1+v))*((1/2 : ℝ)^k/(1+v)) + (B/(1+v))*((1/2 : ℝ)^k*(e/(1+v))) :=
      add_le_add (mul_le_mul hCD hp (norm_nonneg _) (by positivity))
        (mul_le_mul hD hd (norm_nonneg _) (by positivity))
    _ = (B+1)*e*(1/2 : ℝ)^k*((1+v)^2)⁻¹ := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith)

/-- The normalized trace of the defect is Lipschitz on the common contraction ball. -/
theorem scalar_log_difference (U V : Matrix ι ι ℝ) (hU : ‖U‖ ≤ 1/4) (hV : ‖V‖ ≤ 1/4)
    (x : ι) :
    |(∑' k : ℕ, (-1 : ℝ)^k / (k+1) * (U^(k+1)) x x) -
      (∑' k : ℕ, (-1 : ℝ)^k / (k+1) * (V^(k+1)) x x)| ≤ 2*‖U-V‖ := by
  let f (A : Matrix ι ι ℝ) (k : ℕ) := (-1 : ℝ)^k / (k+1) * (A^(k+1)) x x
  have hc (k : ℕ) : |(-1 : ℝ)^k / (k+1)| ≤ 1 := by
    simp only [abs_div,abs_pow,abs_neg,abs_one,one_pow]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hs (A : Matrix ι ι ℝ) (hA : ‖A‖ ≤ 1/4) : Summable (f A) := by
    refine ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
      (by norm_num)).mul_left (1/4)).of_norm_bounded ?_
    intro k
    dsimp [f]
    rw [abs_mul]
    have hb := (normEntryLeMatrix (A^(k+1)) x x).trans
      ((norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _))
    rw [Real.norm_eq_abs] at hb
    exact (mul_le_mul (hc k) hb (abs_nonneg _) zero_le_one).trans_eq (by
      rw [one_mul,pow_succ,mul_comm])
  have hd (k : ℕ) : ‖f U k-f V k‖ ≤ (1/2 : ℝ)^k * ‖U-V‖ := by
    dsimp [f]
    rw [← mul_sub,abs_mul]
    have hb := (normEntryLeMatrix (U^(k+1)-V^(k+1)) x x).trans
      (contraction_power_difference U V hU hV k)
    rw [Real.norm_eq_abs,Matrix.sub_apply] at hb
    exact (mul_le_mul (hc k) hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_right ‖U-V‖
  have hN := hg.of_nonneg_of_le (fun k => norm_nonneg (f U k-f V k)) hd
  change |(∑' k, f U k) - (∑' k, f V k)| ≤ _
  rw [← (hs U hU).tsum_sub (hs V hV),← Real.norm_eq_abs]
  calc
    _ ≤ ∑' k, ‖f U k-f V k‖ := norm_tsum_le_tsum_norm hN
    _ ≤ _ := (hN.tsum_le_tsum hd hg).trans_eq (by
      rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num)

/-- The scalar resolvent series inherits the common integrable difference majorant. -/
theorem scalar_integral_difference (C D U V : ℝ → Matrix ι ι ℝ)
    {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hD : ∀ v ≥ 0, ‖D v‖ ≤ B/(1+v))
    (hU : ∀ v ≥ 0, ‖U v‖ ≤ 1/4/(1+v))
    (hV : ∀ v ≥ 0, ‖V v‖ ≤ 1/4/(1+v))
    (hCD : ∀ v ≥ 0, ‖C v-D v‖ ≤ e/(1+v))
    (hUV : ∀ v ≥ 0, ‖U v-V v‖ ≤ e/(1+v)) (x : ι)
    (hf : ∀ k : ℕ, IntegrableOn (fun v => (C v*(-U v)^(k+1)) x x) (Set.Ioi 0))
    (hg : ∀ k : ℕ, IntegrableOn (fun v => (D v*(-V v)^(k+1)) x x) (Set.Ioi 0))
    (hsf : Summable fun k : ℕ => ∫ v in Set.Ioi (0:ℝ), (C v*(-U v)^(k+1)) x x)
    (hsg : Summable fun k : ℕ => ∫ v in Set.Ioi (0:ℝ), (D v*(-V v)^(k+1)) x x) :
    |(∑' k : ℕ, ∫ v in Set.Ioi (0:ℝ), (C v*(-U v)^(k+1)) x x) -
      (∑' k : ℕ, ∫ v in Set.Ioi (0:ℝ), (D v*(-V v)^(k+1)) x x)| ≤
      (B+1)*e*Real.pi := by
  let f (k : ℕ) := ∫ v in Set.Ioi (0:ℝ), (C v*(-U v)^(k+1)) x x
  let g (k : ℕ) := ∫ v in Set.Ioi (0:ℝ), (D v*(-V v)^(k+1)) x x
  let a (k : ℕ) := (B+1)*e*(1/2 : ℝ)^k
  have hd (k : ℕ) : ‖f k-g k‖ ≤ a k*(Real.pi/2) := by
    have hI : IntegrableOn (fun v : ℝ => a k*(1+v^2)⁻¹) (Set.Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn.const_mul _
    have hAE : ∀ᵐ v ∂volume.restrict (Set.Ioi (0:ℝ)),
        ‖(C v*(-U v)^(k+1)) x x - (D v*(-V v)^(k+1)) x x‖ ≤ a k*(1+v^2)⁻¹ := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with v hv
      exact (normEntryLeMatrix _ x x).trans (resolvent_insertion_difference _ _ _ _
        hB he hv.le (hD v hv.le) (hU v hv.le) (hV v hv.le) (hCD v hv.le) (hUV v hv.le) k)
    dsimp [f,g]
    rw [← integral_sub (hf k) (hg k)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      ((hf k).sub (hg k)).norm hI hAE).trans_eq ?_)
    simp only [integral_const_mul,integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero]
  have ha : Summable fun k : ℕ => a k*(Real.pi/2) :=
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
      ((B+1)*e)).mul_right _
  have hN := ha.of_nonneg_of_le (fun k => norm_nonneg (f k-g k)) hd
  change |(∑' k, f k)-(∑' k, g k)| ≤ _
  rw [← hsf.tsum_sub hsg,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hN).trans ((hN.tsum_le_tsum hd ha).trans_eq ?_)
  simp only [a,tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)]
  ring

end SigmaModel.WeightFactor

