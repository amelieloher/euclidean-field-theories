module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Coordinate estimates and convergence for the pointwise Euclidean norm. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

/-- The pointwise Euclidean norm on a finite real tensor. -/
@[expose] public noncomputable def hsWb_size (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

public theorem hsWb_size_nonneg (v : ι → ℝ) : 0 ≤ hsWb_size v := Real.sqrt_nonneg _

public theorem hsWb_size_sq (v : ι → ℝ) : hsWb_size v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem hsWb_size_eq_norm (v : ι → ℝ) :
    hsWb_size v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [hsWb_size, Real.norm_eq_abs]

public theorem hsWb_abs_le_size (v : ι → ℝ) (i : ι) : |v i| ≤ hsWb_size v := by
  rw [hsWb_size_eq_norm]
  exact PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 v) i

private theorem hsWb_size_le_sum (v : ι → ℝ) : hsWb_size v ≤ ∑ i, |v i| := by
  rw [hsWb_size, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs (v i), pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    (abs_nonneg _)

private theorem hsWb_size_dist (v z : ι → ℝ) :
    |hsWb_size v - hsWb_size z| ≤ ∑ i, |v i - z i| := by
  refine le_trans ?_ (hsWb_size_le_sum (v - z))
  simp only [hsWb_size_eq_norm]
  exact abs_norm_sub_norm_le _ _

public theorem hsWb_meas_size {f : Ω → ι → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (fun y => f y i) μ) :
    AEStronglyMeasurable (fun y => hsWb_size (f y)) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hf i).pow 2)

public theorem hsWb_eLpNorm_size_le {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : ∀ i, AEStronglyMeasurable (fun y => f y i) μ) :
    eLpNorm (fun y => hsWb_size (f y)) p μ ≤ ∑ i, eLpNorm (fun y => f y i) p μ := by
  have h := eLpNorm_mono_real (p := p) (g := fun y => ∑ i, |f y i|) (hsWb_meas_size hf) fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hsWb_size_nonneg _)]
    exact hsWb_size_le_sum (f y)
  have he : (fun y => ∑ i, |f y i|) = ∑ i, fun y => ‖f y i‖ := by
    funext y
    simp only [Finset.sum_apply, Real.norm_eq_abs]
  rw [he] at h
  exact h.trans ((eLpNorm_sum_le hp).trans_eq
    (Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hf i)))

public theorem hsWb_memLp_size {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : ∀ i, MemLp (fun y => f y i) p μ) : MemLp (fun y => hsWb_size (f y)) p μ :=
  (hsWb_eLpNorm_size_le hp (fun i => (hf i).aestronglyMeasurable)).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ => hf i)

public theorem hsWb_eLpNorm_mul {f : Ω → ℝ} (a : ℝ) (ha : 0 ≤ a) (p : ℝ≥0∞) :
    eLpNorm (fun y => a * f y) p μ = ENNReal.ofReal a * eLpNorm f p μ := by
  change eLpNorm (a • f) p μ = _
  simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ha]
    using eLpNorm_const_smul a f p μ

/-- Coordinatewise convergence of finitely many entries in L² implies
convergence in L² of the pointwise size of the weighted tensor. -/
public theorem hsWb_tendsto_size {f : ℕ → Ω → ι → ℝ} {g : Ω → ι → ℝ}
    (hf : ∀ n i, MemLp (fun y => f n y i) 2 μ) (hg : ∀ i, MemLp (fun y => g y i) 2 μ)
    (h : ∀ i, Tendsto (fun n => eLpNorm (fun y => f n y i - g y i) 2 μ) atTop (𝓝 0))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (fun n => eLpNorm (fun y => hsWb_size (fun i => w i * f n y i) -
      hsWb_size (fun i => w i * g y i)) 2 μ) atTop (𝓝 0) := by
  have ht (i : ι) : Tendsto (fun n => ENNReal.ofReal (w i) *
      eLpNorm (fun y => f n y i - g y i) 2 μ) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (h i) (a := ENNReal.ofReal (w i)) (by simp)
    simpa only [mul_zero] using hh
  have hs : Tendsto (fun n => ∑ i, ENNReal.ofReal (w i) *
      eLpNorm (fun y => f n y i - g y i) 2 μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  have h₁ := hsWb_meas_size (fun i => ((hf n i).const_mul' (w i)).aestronglyMeasurable)
  have h₂ := hsWb_meas_size (fun i => ((hg i).const_mul' (w i)).aestronglyMeasurable)
  have hb (i : ι) : AEStronglyMeasurable (fun y => w i * (f n y i - g y i)) μ :=
    (((hf n i).sub (hg i)).const_mul' (w i)).aestronglyMeasurable
  have hm := eLpNorm_mono_real (p := 2) (g := fun y => ∑ i, |w i * (f n y i - g y i)|) (h₁.sub h₂) fun y => by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, mul_sub] using
      hsWb_size_dist (fun i => w i * f n y i) (fun i => w i * g y i)
  have he : (fun y => ∑ i, |w i * (f n y i - g y i)|) =
      ∑ i, fun y => ‖w i * (f n y i - g y i)‖ := by
    funext y
    simp only [Real.norm_eq_abs, Finset.sum_apply]
  rw [he] at hm
  refine hm.trans ((eLpNorm_sum_le (by norm_num)).trans_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [eLpNorm_norm _ (hb i), hsWb_eLpNorm_mul _ (hw i)]

end Phi44.Proofs
