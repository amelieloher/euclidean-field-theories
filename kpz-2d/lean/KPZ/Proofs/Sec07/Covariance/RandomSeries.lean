module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder

/-! Interchanging absolutely (L²)-summable Fourier series and expectations. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace KPZ.Covariance

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem memLp_of_hasSum_two [Countable ι] {X : ι → Ω → ℂ} {Y : Ω → ℂ}
    (hX : ∀ i, MemLp (X i) 2 P) (hSum : ∑' i, eLpNorm (X i) 2 P < ⊤)
    (hY : ∀ᵐ ω ∂P, HasSum (fun i => X i ω) (Y ω)) :
    MemLp Y 2 P := by
  let f (i : ι) := (hX i).toLp (X i)
  have he (i : ι) : ‖f i‖ₑ = eLpNorm (X i) 2 P := Lp.enorm_toLp _
  have hn : ∑' i, ‖f i‖ₑ ≠ ⊤ := by simpa only [he] using hSum.ne
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hc : ∀ᵐ ω ∂P, ∀ i, f i ω = X i ω :=
    ae_all_iff.2 (fun i => (hX i).coeFn_toLp)
  refine (Lp.memLp (∑' i, f i)).ae_eq ?_
  filter_upwards [Lp.hasSum_coeFn_tsum hn, hc, hY] with ω hs hcω hy
  exact hs.unique (hy.congr_fun fun i => hcω i)

public theorem integral_mul_hasSum_two [Countable ι] {X : ι → Ω → ℂ} {Y Z : Ω → ℂ}
    (hX : ∀ i, MemLp (X i) 2 P) (hSum : ∑' i, eLpNorm (X i) 2 P < ⊤)
    (hY : ∀ᵐ ω ∂P, HasSum (fun i => X i ω) (Y ω)) (hZ : MemLp Z 2 P) :
    (∫ ω, Y ω * Z ω ∂P) = ∑' i, ∫ ω, X i ω * Z ω ∂P := by
  have hm (i : ι) : AEStronglyMeasurable (fun ω => X i ω * Z ω) P :=
    (hX i).aestronglyMeasurable.mul hZ.aestronglyMeasurable
  have hs (i : ι) : (∫⁻ ω, ‖X i ω * Z ω‖ₑ ∂P) ≤ eLpNorm (X i) 2 P * eLpNorm Z 2 P := by
    rw [← eLpNorm_one_eq_lintegral_enorm (hm i)]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (hX i).aestronglyMeasurable hZ.aestronglyMeasurable
  have hf : (∑' i, ∫⁻ ω, ‖X i ω * Z ω‖ₑ ∂P) < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hs) ?_
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hSum hZ.eLpNorm_lt_top
  rw [← integral_tsum hm hf.ne]
  apply integral_congr_ae
  filter_upwards [hY] with ω hy
  exact (hy.mul_right (Z ω)).tsum_eq.symm

public theorem weighted_sum_eLpNorm_lt_top {X : ι → Ω → ℂ}
    {a : ι → ℂ} {B : ℝ} (hB : ∀ i, ‖a i‖ ≤ B)
    (hSum : ∑' i, eLpNorm (X i) 2 P < ⊤) :
    (∑' i, eLpNorm (fun ω => a i * X i ω) 2 P) < ⊤ := by
  have he (i : ι) : eLpNorm (fun ω => a i * X i ω) 2 P ≤
      ENNReal.ofReal B * eLpNorm (X i) 2 P := by
    have hi : ‖a i‖ₑ ≤ ENNReal.ofReal B := by
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hB i)
    calc
      _ ≤ ‖a i‖ₑ * eLpNorm (X i) 2 P := eLpNorm_const_smul_le
      _ ≤ _ := by gcongr
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum he) ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSum

end KPZ.Covariance
