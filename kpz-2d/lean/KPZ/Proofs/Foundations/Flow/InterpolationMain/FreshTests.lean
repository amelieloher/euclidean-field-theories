module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Covariances
import KPZ.Proofs.Foundations.Flow.Interpolation.Weighted
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeIntegral

/-!
# The fresh covariance of a path tuple

A step under a past-measurable multiplier inserts the exponential of the
integrated pair interaction. Appending a path adds its interactions with
the old tuple to the exponent.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

@[expose] public noncomputable def slabCovariance (c : Plane → ℝ) (s t : ℝ)
    (X : Fin n → Path) : ℝ := ∫ r in s..t, tupleCovariance c r X

@[expose] public noncomputable def slabAppendCovariance (c : Plane → ℝ) (s t : ℝ)
    (X : Fin n → Path) (Y : Path) : ℝ := ∫ r in s..t, appendCovariance c r X Y

public theorem measurable_slabCovariance {c : Plane → ℝ} (hc : Measurable c) (s t : ℝ) :
    Measurable (slabCovariance (n := n) c s t) := by
  let f (p : (Fin n → Path) × ℝ) := tupleCovariance c p.2 p.1
  have hf : Measurable f := measurable_tupleCovariance hc measurable_snd measurable_fst
  unfold slabCovariance intervalIntegral
  exact (hf.stronglyMeasurable.integral_prod_right').measurable.sub
    (hf.stronglyMeasurable.integral_prod_right').measurable

public theorem slabCovariance_bounds {c : Plane → ℝ} {K s t : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x, 0 ≤ c x ∧ c x ≤ K) (hst : s ≤ t) (X : Fin n → Path) :
    0 ≤ slabCovariance c s t X ∧ slabCovariance c s t X ≤ (n : ℝ) ^ 2 * K * (t - s) := by
  have h (r : ℝ) := tupleCovariance_bounds hK hb r X
  have hnonneg : 0 ≤ slabCovariance c s t X := by
    rw [slabCovariance, intervalIntegral.integral_of_le hst]
    exact integral_nonneg fun r => (h r).1
  refine ⟨hnonneg, ?_⟩
  have hN (r : ℝ) : ‖tupleCovariance c r X‖ ≤ (n : ℝ) ^ 2 * K := by
    rw [Real.norm_of_nonneg (h r).1]
    exact (h r).2
  exact (Real.norm_of_nonneg hnonneg) ▸ norm_step_integral hst (fun r _ => hN r)

public theorem slabCovariance_snoc {c : Plane → ℝ} (hc : Measurable c) {K s t : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x, 0 ≤ c x ∧ c x ≤ K) (X : Fin n → Path) (Y : Path) :
    slabCovariance c s t (Fin.snoc X Y) =
      slabCovariance c s t X + slabAppendCovariance c s t X Y := by
  have hT : IntervalIntegrable (fun r => tupleCovariance c r X) volume s t :=
    intervalIntegrable_bounded
      (measurable_tupleCovariance hc measurable_id measurable_const) (fun r _ => by
        obtain ⟨h₁, h₂⟩ := tupleCovariance_bounds hK hb r X
        simpa only [id_eq, Real.norm_of_nonneg h₁] using h₂)
  have hA : IntervalIntegrable (fun r => appendCovariance c r X Y) volume s t :=
    intervalIntegrable_bounded
      (measurable_appendCovariance hc measurable_id measurable_const measurable_const)
      (fun r _ => by
        obtain ⟨h₁, h₂⟩ := appendCovariance_bounds hb r X Y
        simpa only [id_eq, Real.norm_of_nonneg h₁] using h₂)
  simp only [slabCovariance, slabAppendCovariance, tupleCovariance_snoc,
    intervalIntegral.integral_add hT hA]

public theorem weighted_slab_test (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l)) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {G : (Fin n → Path) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ X, ‖G X‖ ≤ B)
    {Z : Ω → ℝ} (hZ : Measurable[noiseSigma ξ (Icc 0 s ×ˢ univ)] Z)
    {D : ℝ} (hD : 0 ≤ D) (hZn : eLpNorm Z 2 P ≤ ENNReal.ofReal D) :
    ∫ ω, Z ω * testAt η d v ξ t Λ G ω ∂P =
      ∫ ω, Z ω * testAt η d v ξ s Λ
        (fun X => G X * Real.exp (slabCovariance (torusPotential η d v l) s t X)) ω ∂P := by
  let c := torusPotential η d v l
  let L : ℝ := n ^ 2 * K * (t - s)
  let H (X : Fin n → Path) := G X * Real.exp (slabCovariance c s t X)
  have hH : Measurable H := hG.mul (measurable_slabCovariance hc.measurable s t).exp
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (sq_nonneg _) hK) (sub_nonneg.mpr hst)
  have hB' : B ≤ B * Real.exp L := by
    exact le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr hL)
  have hHb (X : Fin n → Path) : ‖H X‖ ≤ B * Real.exp L := by
    rw [show H X = _ from rfl, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (hGb X) (Real.exp_le_exp.mpr
      (slabCovariance_bounds hK hb hst X).2) (Real.exp_nonneg _) hB
  refine InterpolationProof.weighted_test_step hξ hd hv hdl hc hK (fun x => (hb x).2)
    hs hst Λ hG hH (hB.trans hB') (fun X => (hGb X).trans hB') hHb ?_ hZ hD hZn
  intro X
  change G X * Real.exp (slabCovariance c s t X) = _
  apply congrArg (fun q => G X * Real.exp q)
  unfold slabCovariance
  rw [intervalIntegral.integral_of_le hst]
  unfold tupleCovariance
  rw [integral_finsetSum Finset.univ fun i _ => ?_]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum (Finset.Ioi i) fun j _ =>
      ((hc.comp ((X i).continuous.sub (X j).continuous)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact integrable_finsetSum _ fun j _ =>
      ((hc.comp ((X i).continuous.sub (X j).continuous)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

end KPZ.Foundations.InterpolationMain
