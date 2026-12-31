module

public import YMFlow.M1.Proofs.Covariance.Lin
public import YMFlow.M1.Proofs.Covariance.Decay
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: almost sure absolute convergence of `Σ_f |J e f| ‖Z f‖`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The `L¹` norm of an `L²` function on a probability space is at most its `L²` norm. -/
theorem eLpNorm_one_le_sqrt [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    eLpNorm X 1 P ≤ ENNReal.ofReal (Real.sqrt (∫ ω, X ω ^ 2 ∂P)) := by
  have hint : Integrable X P := hX.integrable (by norm_num)
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hint]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  have h2 : MemLp (fun ω => ‖X ω‖) 2 P := hX.norm
  have := variance_nonneg (fun ω => ‖X ω‖) P
  rw [variance_eq_sub h2] at this
  simp only [Real.norm_eq_abs, sq_abs, Pi.pow_apply] at this ⊢
  simpa using this

variable {j : ℕ}

theorem coord_eLpNorm_le [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {D : ℝ} (hD : ∀ e a, Γ (e, a) (e, a) ≤ D) (e : Link ℤ)
    (a : LieIdx N) : eLpNorm (Lib.Misc.yc Y e a) 1 P ≤ ENNReal.ofReal (Real.sqrt D) := by
  refine (eLpNorm_one_le_sqrt (Lib.Misc.yc_memLp hY e a)).trans
    (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  have := Lib.Misc.yc_second hY e e a a
  simp only [← sq] at this
  rw [this]
  exact hD e a

theorem norm_eLpNorm_le [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {D : ℝ} (hD : ∀ e a, Γ (e, a) (e, a) ≤ D) (e : Link ℤ) :
    eLpNorm (fun ω => ‖Y ω e‖) 1 P ≤
      ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) * Real.sqrt D) := by
  have hmeas : ∀ a : LieIdx N, AEStronglyMeasurable (fun ω => |Lib.Misc.yc Y e a ω|) P := fun a =>
    ((Lib.Misc.measurable_yc hY.1 e a).abs).aestronglyMeasurable
  calc eLpNorm (fun ω => ‖Y ω e‖) 1 P
      ≤ eLpNorm (fun ω => ∑ a : LieIdx N, |Lib.Misc.yc Y e a ω|) 1 P := by
        refine eLpNorm_mono fun ω => ?_
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
          (Finset.sum_nonneg fun a _ => abs_nonneg _)]
        exact Lib.SUChart.norm_le_sum_inner _
    _ ≤ ∑ a : LieIdx N, eLpNorm (fun ω => |Lib.Misc.yc Y e a ω|) 1 P := by
        have := eLpNorm_sum_le (μ := P) (s := Finset.univ) (p := 1)
          (f := fun (a : LieIdx N) ω => |Lib.Misc.yc Y e a ω|) (fun a _ => hmeas a) le_rfl
        have hfun : (∑ a ∈ Finset.univ, fun ω => |Lib.Misc.yc Y e a ω|) = fun ω => ∑ a : LieIdx N, |Lib.Misc.yc Y e a ω| := by
          funext ω
          simp [Finset.sum_apply]
        rw [hfun] at this
        exact this
    _ ≤ ∑ a : LieIdx N, ENNReal.ofReal (Real.sqrt D) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have : eLpNorm (fun ω => |Lib.Misc.yc Y e a ω|) 1 P = eLpNorm (Lib.Misc.yc Y e a) 1 P := by
          simp only [← Real.norm_eq_abs]
          exact eLpNorm_norm _
        rw [this]
        exact coord_eLpNorm_le hY hD e a
    _ = ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) * Real.sqrt D) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp

variable {j : ℕ}

/-- Almost sure absolute convergence of the series `Σ_f |A e f| ‖Z f‖`. -/
theorem clause_one [IsProbabilityMeasure P] {A Γ : Fin j → Kern} {Z : Fin j → Ω → Field ℤ (Lie N)}
    (hZ : IsIndepGaussianFamily P Z Γ) {RA D : ℝ} (hA : ∀ i, Lib.Torus.RowB (A i) RA)
    (hD : ∀ i e, Γ i e e ≤ D) :
    ∀ᵐ ω ∂P, ∀ (i : Fin j) (e : Link ℤ), Summable fun f => |A i e f| * ‖Z i ω f‖ := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro e
  have hD' : ∀ (f : Link ℤ) (a : LieIdx N), scalarCov (N := N) (Γ i) (f, a) (f, a) ≤ D := fun f a => by
    simpa [scalarCov] using hD i f
  have hmeas : ∀ f, AEStronglyMeasurable (fun ω => |A i e f| * ‖Z i ω f‖) P := fun f =>
    (((measurable_pi_apply f).comp (hZ.2 i).1).norm.const_mul _).aestronglyMeasurable
  have hnorm : ∀ f, eLpNorm (fun ω => |A i e f| * ‖Z i ω f‖) 1 P ≤
      ENNReal.ofReal |A i e f| *
        ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) * Real.sqrt D) := by
    intro f
    have h1 : (fun ω => |A i e f| * ‖Z i ω f‖) = |A i e f| • fun ω => ‖Z i ω f‖ := rfl
    rw [h1, eLpNorm_const_smul]
    refine mul_le_mul' ((Real.enorm_eq_ofReal_abs _).trans (by rw [abs_abs])).le ?_
    exact norm_eLpNorm_le (hZ.2 i) hD' f
  have hsum : ∑' f, eLpNorm (fun ω => |A i e f| * ‖Z i ω f‖) 1 P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hnorm)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun f => abs_nonneg _) (hA i e).1]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl hmeas hsum] with ω hω
  simpa [abs_mul, abs_abs] using hω

end YMFlow.M1.Covariance
