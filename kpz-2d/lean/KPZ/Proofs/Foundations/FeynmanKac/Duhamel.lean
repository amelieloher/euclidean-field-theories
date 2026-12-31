module

public import KPZ.Statements.Foundations.Analysis
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.FeynmanKac.Drift
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.FeynmanKac.Pathwise
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The Duhamel equation of the Feynman–Kac kernels

See the proof of Lemma 8.4 ("The same logarithm occurs in the integral
equation for the kernel from one point").

Along each path `e^{∫_0^t V} = 1 + ∫_0^t V(X_s) e^{∫_s^t V} ds` (`ofReal_exp_integral_eq`).
Integrating over the product of bridges and exchanging the integrals (Tonelli), the term at time
`s` is split by `piSplit` at `s`: the first half contributes `1`, the second has the mean
`V(z) E[e^{∫_0^{t-s} V}]` after the time shift, and the drift cancels from the joining density
(`drift_joinDensity`).
-/

open MeasureTheory KPZ KPZ.Foundations.FeynmanKac
open scoped ENNReal

namespace KPZ.Foundations

/-- **Feynman–Kac kernels: Duhamel.** -/
public theorem feynmanKacDuhamel : FeynmanKacDuhamel.Stmt := by
  intro n V hV h0 hbd α t ht x y
  obtain ⟨K, hK⟩ := hbd
  let μ : Measure (Fin n → Path) := Measure.pi fun i => bridge 0 t (x i) (y i)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hpot := measurable_potential_path hV
  have hpath : ∀ X : Fin n → Path, Measurable fun r : ℝ => V fun i => X i r := fun X =>
    hpot.comp (measurable_const.prodMk measurable_id)
  -- the integrand of the Duhamel identity, jointly measurable in the paths and in `s`
  have hh : Measurable (Function.uncurry fun (X : Fin n → Path) (s : ℝ) =>
      ENNReal.ofReal (V fun i => X i s) *
        ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => X i r))) := by
    refine (ENNReal.measurable_ofReal.comp hpot).mul ?_
    exact (measurable_intervalIntegral (f := fun u : ((Fin n → Path) × ℝ) × ℝ =>
      V fun i => u.1.1 i u.2) (hpot.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)) measurable_snd measurable_const).exp.ennreal_ofReal
  -- Step 1: the mean of the functional is `1 + ∫_0^t ...`
  have step1 : ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, V fun i => X i r)) ∂μ =
      1 + ∫⁻ s in Set.Ioo 0 t, ∫⁻ X, ENNReal.ofReal (V fun i => X i s) *
        ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => X i r)) ∂μ := by
    have hpw : ∀ X : Fin n → Path,
        ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, V fun i => X i r)) =
          1 + ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (V fun i => X i s) *
            ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => X i r)) := fun X =>
      ofReal_exp_integral_eq (hpath X) (fun r => h0 _) (fun r => hK _) ht
    simp_rw [hpw]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    congr 1
    exact lintegral_lintegral_swap hh.aemeasurable
  -- Step 2: the term at time `s`, by the `n`-fold splitting of the bridges
  have step2 : ∀ s ∈ Set.Ioo (0 : ℝ) t, ∫⁻ X, ENNReal.ofReal (V fun i => X i s) *
        ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => X i r)) ∂μ =
      ∫⁻ z, joinDensityPi 0 s t x y z * (ENNReal.ofReal (V z) *
        ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..(t - s), V fun i => X i r))
          ∂Measure.pi (fun i => bridge 0 (t - s) (z i) (y i))) := by
    intro s hs
    have hF₂ : Measurable fun Y : Fin n → Path => ENNReal.ofReal (V fun i => Y i s) *
        ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => Y i r)) :=
      (ENNReal.measurable_ofReal.comp
        (hpot.comp (measurable_id.prodMk measurable_const))).mul (measurable_expIntegral hV s t)
    have h := piSplit hs.1 hs.2 x y (F₁ := fun _ => 1) (measurable_const) hF₂
    have hcl : ∀ X : Fin n → Path,
        (ENNReal.ofReal (V fun i => Path.clamp s t (X i) s) *
          ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => Path.clamp s t (X i) r))) =
        ENNReal.ofReal (V fun i => X i s) *
          ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => X i r)) := fun X => by
      have h1 : ∀ r ∈ Set.uIcc s t, (V fun i => Path.clamp s t (X i) r) = V fun i => X i r :=
        fun r hr => by
          rw [Set.uIcc_of_le hs.2.le] at hr
          simp only [clamp_apply_of_mem _ hr.1 hr.2]
      rw [intervalIntegral.integral_congr h1]
      simp only [clamp_apply_of_mem _ le_rfl hs.2.le]
    simp only [hcl, one_mul] at h
    rw [h]
    refine lintegral_congr fun z => ?_
    rw [lintegral_const, measure_univ, mul_one, one_mul, lintegral_potential_exp_shift hV s t z y]
  have hQ : (∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) ≠ ⊤ :=
    ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hk : feynmanKacKernel V α t x y = (∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) *
      ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, V fun i => X i r)) ∂μ := rfl
  rw [hk, step1, mul_add, mul_one]
  congr 1
  rw [← lintegral_const_mul' _ _ hQ]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [step2 s hs, ← lintegral_const_mul' _ _ hQ]
  refine lintegral_congr fun z => ?_
  have hd := drift_joinDensity hs.1 hs.2 α x y z
  unfold feynmanKacKernel
  calc _ = ((∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) *
        joinDensityPi 0 s t x y z) * (ENNReal.ofReal (V z) * ∫⁻ X, ENNReal.ofReal
          (Real.exp (∫ r in (0 : ℝ)..(t - s), V fun i => X i r))
            ∂Measure.pi (fun i => bridge 0 (t - s) (z i) (y i))) := by ring
    _ = _ := by rw [hd]; ring

end KPZ.Foundations
