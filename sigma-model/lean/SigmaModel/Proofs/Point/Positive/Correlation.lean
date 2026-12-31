module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Proofs.Point.Positive.Harmonic

/-! # PointPositive, time-zero correlation (L458–L463, L7811, L7848) -/

public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace SigmaModel.PointPositive

noncomputable section

/-- The time-zero tensor correlation is the integral of the pointwise inner product. -/
theorem corrHarmonic_zero_eq_integral {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x y : ι) :
    corrHarmonic μ l 0 x y =
      ∫ q, inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n)) ∂μ := by
  have h0 : heat μ 0 = 1 := by simp [heat, graphHeat]
  rw [corrHarmonic, h0]
  simp only [one_apply_eq_self]
  have hcomp (i : Fin l → Fin n) : Integrable (fun q : Config ι n =>
      harmonic l (q x : Amb n) i * harmonic l (q y : Amb n) i) μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · have hm (z : ι) : Measurable (fun q : Config ι n => harmonic l (q z : Amb n) i) :=
        (by fun_prop : Measurable (fun v : Tensor n l => v i)).comp
          ((measurable_harmonic l).comp (by fun_prop))
      exact ((hm x).mul (hm y)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun q => ?_
      rw [norm_mul]
      have hb (z : ι) : ‖harmonic l (q z : Amb n) i‖ ≤ 1 :=
        (PiLp.norm_apply_le _ _).trans (norm_harmonic_le _ _)
      exact (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)).trans
        (by simpa using hb x)
  simp only [PiLp.inner_apply, Real.inner_apply]
  rw [integral_finsetSum _ fun i _ => hcomp i]
  refine sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  have he : (∫ q, inner ℂ (harmonicL2 μ l x i q) (harmonicL2 μ l y i q) ∂μ) =
      ∫ q : Config ι n, ((harmonic l (q x : Amb n) i *
        harmonic l (q y : Amb n) i : ℝ) : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_harmonic μ l x i),
      MemLp.coeFn_toLp (memLp_harmonic μ l y i)] with q hx hy
    change harmonicL2 μ l x i q = _ at hx
    change harmonicL2 μ l y i q = _ at hy
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  rw [he]
  have hcast : (∫ q : Config ι n, ((harmonic l (q x : Amb n) i *
      harmonic l (q y : Amb n) i : ℝ) : ℂ) ∂μ) =
        ((∫ q : Config ι n, harmonic l (q x : Amb n) i *
          harmonic l (q y : Amb n) i ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [hcast, Complex.ofReal_re]

/-- On the sphere the normalized harmonic is a continuous function, including degree zero. -/
theorem continuous_harmonic_sphere {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    Continuous (fun q : Sph n => harmonic l (q : Amb n)) := by
  obtain ⟨P, c, h⟩ := Bg.Harmonics.proof n l hn
  simp_rw [← (Bg.HarmonicDefs.proof n l P c h).2]
  exact (continuous_spinHarmonic P c).comp continuous_subtype_val

end

end SigmaModel.PointPositive
