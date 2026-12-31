module

public import Phi44.Proofs.S12.Metric.MeanExpansion
public import Phi44.Proofs.S12.Metric.MeanError
public import Phi44.Proofs.S12.Metric.MeanLinearStep
public import Phi44.Proofs.S12.Metric.KernelMass

/-!
# The one-step mean error estimate

The joint second moments give summable majorants for the products of
two small factors. The mean Hessian estimate is used in the mean-link
equation before the resulting linear terms are added to the remainder.
This gives the form version of (e.meanstep), paper lines 3970–3990.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {X Y Z : Type} [Fintype X] [Fintype Y]

/-- A nonnegative majorant with a common bound for its rows and columns. -/
public structure MetricSchurBound (P : Matrix X Y ℝ) (C : ℝ) : Prop where
  bound_nonneg : 0 ≤ C
  entry_nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y ≤ C
  col : ∀ y, ∑ x, P x y ≤ C

/-- Schur's test applied to a nonnegative majorant of the entries. -/
public theorem metric_bilinear_of_majorant (hSchur : SchurTest.Stmt)
    {A P : Matrix X Y ℝ} {a : ℝ} (hP : MetricSchurBound P a) (hA : ∀ x y, |A x y| ≤ P x y) :
    MetricBilinearBound A a := by
  intro u v
  have h := hSchur X Y A 1 1 a a (fun _ => by simp) (fun _ => by simp)
    (fun x => by simpa only [Pi.one_apply, mul_one] using
      (sum_le_sum fun y _ => hA x y).trans (hP.row x))
    (fun y => by simpa only [Pi.one_apply, mul_one] using
      (sum_le_sum fun x _ => hA x y).trans (hP.col y)) u v
  simpa only [sqrt_mul_self hP.bound_nonneg] using h

/-- The nonnegative majorants for the mean products compose by summing
the intermediate row and column. -/
public theorem metric_schur_mul [Fintype Z] {P : Matrix X Y ℝ} {T : Matrix Y Z ℝ}
    {p t : ℝ} (hP : MetricSchurBound P p) (hT : MetricSchurBound T t) :
    MetricSchurBound (P * T) (p * t) := by
  refine ⟨mul_nonneg hP.bound_nonneg hT.bound_nonneg, fun x z => ?_, fun x => ?_, fun z => ?_⟩
  · exact sum_nonneg fun y _ => mul_nonneg (hP.entry_nonneg x y) (hT.entry_nonneg y z)
  · simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hT.row y) (hP.entry_nonneg x y)).trans
      (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hP.row x) hT.bound_nonneg)
  · simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← sum_mul]
    exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hP.col y) (hT.entry_nonneg y z)).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hT.col z) hP.bound_nonneg)

omit [Fintype Y] in
private theorem metric_mean_double_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (H : Ω → Matrix X X ℝ) (E : Ω → Matrix X Y ℝ)
    (S : Matrix X X ℝ) (T : Matrix X Y ℝ)
    (hS : ∀ x u, 0 ≤ S x u)
    (hH : ∀ x u, MemLp (fun ω => H ω x u) 2 μ ∧ lpNorm (fun ω => H ω x u) 2 μ ≤ S x u)
    (hE : ∀ x y, MemLp (fun ω => E ω x y) 2 μ ∧ lpNorm (fun ω => E ω x y) 2 μ ≤ T x y)
    (x : X) (y : Y) :
    Integrable (fun ω => (H ω * E ω) x y) μ ∧
      |∫ ω, (H ω * E ω) x y ∂μ| ≤ (S * T) x y := by
  refine metric_mean_matrix_product H E S T (fun x u y => ?_) x y
  have hh := metric_mean_product (μ := μ) zero_le_one (hH x u).1 (hE u y).1
    (B := fun _ => 1) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  simp only [one_mul] at hh
  exact ⟨hh.1, hh.2.trans (mul_le_mul (hH x u).2 (hE u y).2 lpNorm_nonneg (hS x u))⟩

/-- The complete mean error estimate from the joint-law bounds.
The coefficients `e`, `v`, `s` are the Schur masses of the
link error, fine form fluctuation, and fine Hessian error. -/
public theorem metric_mean_step_of_moments (hSchur : SchurTest.Stmt)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq X]
    [DecidableEq Y] (H : Ω → Matrix X X ℝ) (E : Ω → Matrix X Y ℝ)
    (Q₀ : Ω → Matrix X X ℝ) (C D Qbar : Matrix X X ℝ) (J : Matrix X Y ℝ)
    (Qnext : Matrix Y Y ℝ)
    (P T : Matrix X Y ℝ) (U V S : Matrix X X ℝ)
    {p e u v s kΓ kH kJ kQ d : ℝ} (hP : MetricSchurBound P p) (hT : MetricSchurBound T e)
    (hU : MetricSchurBound U u) (hV : MetricSchurBound V v) (hS : MetricSchurBound S s)
    (hΓ₀ : 0 ≤ kΓ) (hH₀ : 0 ≤ kH) (hJ₀ : 0 ≤ kJ) (hQ₀ : 0 ≤ kQ) (hd : 0 ≤ d)
    (hCD : IsUnit (C + D).det)
    (hΓ : MetricBilinearBound (C + D)⁻¹ kΓ)
    (hHmean : MetricBilinearBound (Matrix.of (fun x u => ∫ ω, H ω x u ∂μ) - C) kH)
    (hJmean : MetricBilinearBound J kJ) (hQmean : MetricBilinearBound Qbar kQ)
    (hJ : ∀ x y, |J x y| ≤ P x y)
    (hL : ∀ x y, ∀ᵐ ω ∂μ, |J x y + E ω x y| ≤ P x y)
    (hQbar : ∀ x z, |Qbar x z| ≤ U x z)
    (hE : ∀ x y, MemLp (fun ω => E ω x y) 2 μ ∧ lpNorm (fun ω => E ω x y) 2 μ ≤ T x y)
    (hQ : ∀ x z, MemLp (fun ω => Q₀ ω x z) 2 μ ∧ lpNorm (fun ω => Q₀ ω x z) 2 μ ≤ V x z)
    (hQcenter : ∀ x z, ∫ ω, Q₀ ω x z ∂μ = 0)
    (hH : ∀ x z, MemLp (fun ω => H ω x z - C x z) 2 μ ∧
      lpNorm (fun ω => H ω x z - C x z) 2 μ ≤ S x z)
    (heq : ∀ x y, ∫ ω, ((H ω + D) * (J + E ω)) x y ∂μ = ((C + D) * J) x y)
    (hnext : ∀ y z, Qnext y z = d * ∫ ω, ((J + E ω)ᵀ * (Qbar + Q₀ ω) * (J + E ω)) y z ∂μ) :
    FormLE (Qnext - d • (Jᵀ * Qbar * J))
      ((d * (2 * kJ * kQ * (kΓ * (kH * kJ + s * e)) + (e ^ 2 * u + 2 * p * v * e))) • 1) := by
  let Ebar := Matrix.of fun x y => ∫ ω, E ω x y ∂μ
  let RH := Matrix.of fun x y => ∫ ω, ((H ω - C) * E ω) x y ∂μ
  let R := Matrix.of fun y z => ∫ ω, ((E ω)ᵀ * Qbar * E ω + Jᵀ * Q₀ ω * E ω +
    (E ω)ᵀ * Q₀ ω * (J + E ω)) y z ∂μ
  have hRH : MetricBilinearBound RH (s * e) := by
    refine metric_bilinear_of_majorant hSchur (metric_schur_mul hS hT) (fun x y => ?_)
    exact (metric_mean_double_product (fun ω => H ω - C) E S T hS.entry_nonneg hH hE x y).2
  have hEi (x y) : Integrable (fun ω => E ω x y) μ :=
    memLp_one_iff_integrable.mp ((hE x y).1.mono_exponent (by norm_num))
  have hHi (x z) : Integrable (fun ω => H ω x z) μ := by
    have hh := (memLp_one_iff_integrable.mp ((hH x z).1.mono_exponent (by norm_num))).add
      (integrable_const (C x z))
    change Integrable (fun ω => (H ω x z - C x z) + C x z) μ at hh
    simpa only [sub_add_cancel] using hh
  have hHE (x z y) : Integrable (fun ω => (H ω x z - C x z) * E ω z y) μ := by
    have hh := metric_mean_product (μ := μ) zero_le_one (hH x z).1 (hE z y).1
      (B := fun _ => 1) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
    simpa only [one_mul] using hh.1
  have hEeq := metric_mean_link_error H E C D J hCD hHi hEi hHE heq
  have hEns : MetricBilinearBound Ebar (kΓ * (kH * kJ + s * e)) :=
    metric_mean_link_bound hΓ₀ hH₀ hJ₀ (mul_nonneg hS.bound_nonneg hT.bound_nonneg)
      hΓ hHmean hJmean hRH hEeq
  have hrem := metric_mean_remainder J Qbar E Q₀ P T U V hP.entry_nonneg hT.entry_nonneg
    hU.entry_nonneg hV.entry_nonneg hJ hL hQbar hE hQ
  have hR : MetricBilinearBound R (e ^ 2 * u + 2 * p * v * e) :=
    metric_mean_remainder_form hSchur R P T U V hP.bound_nonneg hT.bound_nonneg
      hU.bound_nonneg hV.bound_nonneg hP.entry_nonneg hT.entry_nonneg hU.entry_nonneg hV.entry_nonneg
      hP.row hP.col hT.row hT.col hU.row hU.col hV.row hV.col (fun y z => (hrem y z).2)
  have he' : Qnext - d • (Jᵀ * Qbar * J) = d • (Jᵀ * Qbar * Ebar + Ebarᵀ * Qbar * J + R) := by
    ext y z
    have hh := (metric_mean_expansion J Qbar E Q₀ (fun x y => (hE x y).1)
      (fun x z => ⟨(hQ x z).1, hQcenter x z⟩) y z (hrem y z).1).2
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, hnext]
    change _ = d * ((Jᵀ * Qbar * Ebar + Ebarᵀ * Qbar * J) y z + ∫ ω, _ ∂μ)
    rw [← hh]
    ring
  exact metric_mean_recursion_bound J Ebar Qbar R Qnext hJ₀
    (by have := hS.bound_nonneg; have := hT.bound_nonneg; positivity)
    hQ₀ hd hJmean hEns hQmean hR he'

end Phi44.Proofs
