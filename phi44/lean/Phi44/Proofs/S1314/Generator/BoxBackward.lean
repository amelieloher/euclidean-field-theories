module

public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.CompactEvolution
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.GeneratorForm
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.Cutoff
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.BoundedEvolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-! The backward-generator equation for the discounted finite-volume average. -/

noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Gradient Laplacian NNReal Topology

namespace Phi44.Proofs.Generator

open TorusRev.Infra TorusRev.Infra.HelfferSjostrand

variable {ι : Type*} [Fintype ι]

private theorem tested_generator_symmetry {V : EuclideanSpace ℝ ι → ℝ} (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (fun x => Real.exp (-V x))) {u a : EuclideanSpace ℝ ι → ℝ}
    (hu : ContDiff ℝ 2 u) (ha : ContDiff ℝ 2 a) (hac : HasCompactSupport a) :
    (∫ x, generator V a x * u x ∂gibbs V) =
      ∫ x, a x * generator V u x ∂gibbs V := by
  obtain ⟨χ, hχc, _, _, hχ⟩ := semigroupCompactCutoffs (E := EuclideanSpace ℝ ι)
  obtain ⟨R, hR⟩ := hac.isBounded.subset_ball (0 : EuclideanSpace ℝ ι)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let v (x : EuclideanSpace ℝ ι) := χ n x * u x
  have hv : ContDiff ℝ 2 v := ((hχc n).1.of_le (by simp)).mul hu
  have hvc : HasCompactSupport v := (hχc n).2.mul_right
  have he (x : EuclideanSpace ℝ ι) (hx : x ∈ tsupport a) : v =ᶠ[𝓝 x] u := by
    have hball := hR hx
    rw [Metric.mem_ball, dist_zero_right] at hball
    filter_upwards [hχ n x (hball.trans (by linarith))] with z hz
    simp only [v, hz, one_mul]
  have hgen : tsupport (generator V a) ⊆ tsupport a := by
    intro x h
    contrapose! h
    have hz : a =ᶠ[𝓝 x] (fun _ => 0) := (notMem_tsupport_iff_eventuallyEq.mp h)
    have hz₀ : generator V a =ᶠ[𝓝 x] (fun _ => 0) := by
      rw [funext (generator_eq_sum (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)) V ha)]
      have hdd (z : EuclideanSpace ℝ ι) : dd z a =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hz.fderiv (𝕜 := ℝ)] with y hy
        rw [dd, hy]
        change (fderiv ℝ (Function.const _ (0 : ℝ)) y) z = 0
        rw [fderiv_const]
        rfl
      have hd₂ (z : EuclideanSpace ℝ ι) : dd z (dd z a) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(hdd z).fderiv (𝕜 := ℝ)] with y hy
        rw [dd, hy]
        change (fderiv ℝ (Function.const _ (0 : ℝ)) y) z = 0
        rw [fderiv_const]
        rfl
      have hh := Filter.eventually_all.2 (fun i :
          Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) =>
        (hdd (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) i)).and (hd₂ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) i)))
      filter_upwards [hh] with y hy
      simp only [hy _, smul_zero, sub_zero, Finset.sum_const_zero]
    exact notMem_tsupport_iff_eventuallyEq.mpr hz₀
  have hleft (x : EuclideanSpace ℝ ι) : generator V a x * u x = v x * generator V a x := by
    by_cases h : generator V a x = 0
    · simp [h]
    · rw [(he x (hgen (subset_tsupport _ h))).eq_of_nhds, mul_comm]
  have hright (x : EuclideanSpace ℝ ι) : a x * generator V v x = a x * generator V u x := by
    by_cases h : a x = 0
    · simp [h]
    · have h' := he x (subset_tsupport _ h)
      rw [generator_eq_sum (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)) V hv,
        generator_eq_sum (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)) V hu]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      let z := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) i
      have hd : dd z v =ᶠ[𝓝 x] dd z u := h'.fderiv.fun_comp (fun l : EuclideanSpace ℝ ι →L[ℝ] ℝ => l z)
      have hd₂ : dd z (dd z v) x = dd z (dd z u) x :=
        congrArg (fun l : EuclideanSpace ℝ ι →L[ℝ] ℝ => l z) hd.fderiv_eq
      change dd z (dd z v) x - dd z V x • dd z v x =
        dd z (dd z u) x - dd z V x • dd z u x
      rw [hd₂, hd.eq_of_nhds]
  calc
    _ = ∫ x, v x * generator V a x ∂gibbs V := integral_congr_ae (ae_of_all _ hleft)
    _ = -(∫ x, ⟪∇ v x, ∇ a x⟫_ℝ ∂gibbs V) :=
      (conditionalDerivativeFlow_generatorForm hV hZ ha (hv.of_le (by norm_num)) hac).2.2
    _ = -(∫ x, ⟪∇ a x, ∇ v x⟫_ℝ ∂gibbs V) := by simp_rw [real_inner_comm (∇ v _) (∇ a _)]
    _ = ∫ x, a x * generator V v x ∂gibbs V :=
      (conditionalDerivativeFlow_generatorForm hV hZ hv (ha.of_le (by norm_num)) hvc).2.2.symm
    _ = _ := integral_congr_ae (ae_of_all _ hright)

/-- For a semiconvex potential, the integrated backward equation follows from
compact testing as soon as the averaged function has two spatial derivatives. -/
public theorem discounted_brownian_backward (V : EuclideanSpace ℝ ι → ℝ) (hV : ContDiff ℝ 2 V) (K : ℝ)
    (hess : ∀ x u, -K * ‖u‖ ^ 2 ≤ ⟪u, TorusRev.Infra.HelfferSjostrand.hess V x u⟫_ℝ)
    (hZ : Integrable (fun x => Real.exp (-V x))) {f : EuclideanSpace ℝ ι → ℝ} (hf : SemigroupC1b f)
    {T : ℝ} (hT : 0 ≤ T)
    (P : ℝ → EuclideanSpace ℝ ι → ℝ)
    (hP : ∀ t, P t = gradientBrownianAverage V hV K hess t.toNNReal f hf.gradientBrownian_integrable)
    (U : EuclideanSpace ℝ ι → ℝ) (hU : ContDiff ℝ 2 U)
    (hU' : ∀ x, U x = ∫ s in (0 : ℝ)..T, Real.exp (-s) * P s x) :
    ∀ x, U x - generator V U x = f x - Real.exp (-T) * P T x := by
  let μ := gibbs V
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  obtain ⟨B, hB⟩ := hf.bounded
  have hP₀ : P 0 = f := by
    rw [hP, Real.toNNReal_zero]
    exact gradientBrownianAverage_zero V hV K hess hf.contDiff.continuous.measurable _
  have hPb (t : ℝ) (x : EuclideanSpace ℝ ι) : ‖P t x‖ ≤ B := by
    rw [hP]
    exact gradientBrownianAverage_norm_le V hV K hess hf.contDiff.continuous.measurable hB _ _
  have hPt (x : EuclideanSpace ℝ ι) : Continuous (fun t => P t x) :=
    ((gradientBrownianAverage_continuous_time V hV K hess hf.contDiff.continuous hB x).comp
      continuous_real_toNNReal).congr fun t => (congrFun (hP t) x).symm
  have hPx (t : ℝ) : Continuous (P t) := by
    rw [hP]
    exact (gradientBrownianAverage_c1b V hV K hess hf t.toNNReal).contDiff.continuous
  let F (x : EuclideanSpace ℝ ι) := U x - generator V U x - (f x - Real.exp (-T) * P T x)
  have hFc : Continuous F :=
    (hU.continuous.sub (continuous_generator (hV.of_le (by norm_num)) hU)).sub
      (hf.contDiff.continuous.sub ((hPx T).const_mul _))
  have hMeas : Measurable (Function.uncurry P) :=
    measurable_uncurry_of_continuous_of_measurable hPt fun t => (hPx t).measurable
  have hpair (a : EuclideanSpace ℝ ι → ℝ) (hai : Integrable a μ) :
      (∫ x, a x * U x ∂μ) =
        ∫ s in (0 : ℝ)..T, Real.exp (-s) * (∫ x, a x * P s x ∂μ) := by
    let τ : Measure ℝ := volume.restrict (Icc 0 T)
    let k (p : ℝ × EuclideanSpace ℝ ι) := Real.exp (-p.1) * (a p.2 * P p.1 p.2)
    have hk : AEStronglyMeasurable k (τ.prod μ) :=
      ((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst).aestronglyMeasurable.mul
        ((hai.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          hMeas.aestronglyMeasurable)
    have hki : Integrable k (τ.prod μ) := by
      refine ((hai.norm.mul_const B).comp_snd τ).mono' hk ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)))] with p hp
      change p.1 ∈ Icc 0 T at hp
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_of_le_one_left (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.1))).trans
        (mul_le_mul_of_nonneg_left (hPb p.1 p.2) (norm_nonneg _))
    simp_rw [hU', intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    have hswap := integral_prod_symm k hki
    rw [integral_prod k hki] at hswap
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
      (hswap.symm.trans (integral_congr_ae (ae_of_all _ fun s => ?_)))
    · rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by dsimp only [k]; ring
    · change (∫ x, Real.exp (-s) * (a x * P s x) ∂μ) = _
      exact integral_const_mul _ _
  have hz : F =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hFc.locallyIntegrable
    intro a ha hac
    let c (x : EuclideanSpace ℝ ι) := generator V a x
    have ha₂ : ContDiff ℝ 2 a := ha.of_le (by simp)
    have hci : Integrable c μ :=
      (continuous_generator (hV.of_le (by norm_num)) ha₂).integrable_of_hasCompactSupport
        (compact_generator V hac)
    have hai : Integrable a μ := ha.continuous.integrable_of_hasCompactSupport hac
    let D (t : ℝ) := ∫ x, a x * P t x ∂μ
    let J (t : ℝ) := ∫ x, c x * P t x ∂μ
    have hcont (b : EuclideanSpace ℝ ι → ℝ) (hb : Integrable b μ) :
        Continuous (fun t => ∫ x, b x * P t x ∂μ) := by
      exact (semigroupBrownian_paired_continuous V hV K hess hf.contDiff.continuous hB hb).congr
        (fun t => integral_congr_ae (ae_of_all _ fun x => congrArg (b x * ·) (congrFun (hP t) x).symm))
    have hD := hcont a hai
    have hJ := hcont c hci
    have hdiff (t : ℝ) (ht : 0 < t) : HasDerivAt D (J t) t := by
      have hh := (intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable (μ := volume) 0 t)
        hJ.stronglyMeasurable.stronglyMeasurableAtFilter hJ.continuousAt).add_const (∫ x, a x * f x ∂μ)
      apply hh.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with r hr
      have hh' := semigroupBrownian_compact_evolution V hV K hess hf ha₂ hac r.toNNReal
      simp_rw [← hP, Real.coe_toNNReal _ hr.le] at hh'
      exact eq_add_of_sub_eq hh'
    have hftc : (∫ s in (0 : ℝ)..T, Real.exp (-s) * (J s - D s)) =
        Real.exp (-T) * D T - D 0 := by
      have hc := (Real.continuous_exp.comp continuous_neg).mul hD
      have h' (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
          HasDerivAt (fun t => Real.exp (-t) * D t) (Real.exp (-s) * (J s - D s)) s := by
        have h := ((hasDerivAt_id s).neg.exp).mul (hdiff s hs.1)
        change HasDerivAt (fun t => Real.exp (-t) * D t)
          (Real.exp (-s) * (-1) * D s + Real.exp (-s) * J s) s at h
        exact h.congr_deriv (by ring)
      have hi := ((Real.continuous_exp.comp continuous_neg).mul (hJ.sub hD)).intervalIntegrable
        (μ := volume) 0 T
      have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc.continuousOn h' hi
      change _ = Real.exp (-T) * D T - Real.exp (-0) * D 0 at H
      simpa only [neg_zero, Real.exp_zero, one_mul] using H
    have hh := hftc
    simp_rw [mul_sub] at hh
    have hji : IntervalIntegrable (fun s => Real.exp (-s) * J s) volume 0 T :=
      ((Real.continuous_exp.comp continuous_neg).mul hJ).intervalIntegrable _ _
    have hdi : IntervalIntegrable (fun s => Real.exp (-s) * D s) volume 0 T :=
      ((Real.continuous_exp.comp continuous_neg).mul hD).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hji hdi,
      ← hpair c hci, ← hpair a hai, tested_generator_symmetry (hV.of_le (by norm_num)) hZ hU ha₂ hac] at hh
    have hD₀ : D 0 = ∫ x, a x * f x ∂μ := by simp only [D, hP₀]
    rw [hD₀] at hh
    let z (x : EuclideanSpace ℝ ι) := a x * U x
    let y (x : EuclideanSpace ℝ ι) := a x * generator V U x
    let a₀ (x : EuclideanSpace ℝ ι) := a x * f x
    let a₁ (x : EuclideanSpace ℝ ι) := a x * P T x
    have hiZ : Integrable z μ := (ha.continuous.mul hU.continuous).integrable_of_hasCompactSupport hac.mul_right
    have hiY : Integrable y μ :=
      (ha.continuous.mul (continuous_generator (hV.of_le (by norm_num)) hU)).integrable_of_hasCompactSupport hac.mul_right
    have hi₀ : Integrable a₀ μ := (ha.continuous.mul hf.contDiff.continuous).integrable_of_hasCompactSupport hac.mul_right
    have hi₁ : Integrable a₁ μ := (ha.continuous.mul (hPx T)).integrable_of_hasCompactSupport hac.mul_right
    have he : (fun x => a x • F x) = fun x => (z x - y x) - (a₀ x - Real.exp (-T) * a₁ x) := by
      funext x
      simp only [F, z, y, a₀, a₁, smul_eq_mul]
      ring
    rw [he, integral_sub (f := fun x => z x - y x)
      (g := fun x => a₀ x - Real.exp (-T) * a₁ x) (hiZ.sub hiY) (hi₀.sub (hi₁.const_mul _)),
      integral_sub hiZ hiY, integral_sub hi₀ (hi₁.const_mul _), integral_const_mul]
    change (∫ x, z x ∂μ) - (∫ x, y x ∂μ) -
      ((∫ x, a₀ x ∂μ) - Real.exp (-T) * D T) = 0
    linarith only [hh]
  have hz' : F =ᵐ[volume] 0 := (absolutelyContinuous_tilted hZ).ae_le hz
  have hzero := Measure.eq_of_ae_eq hz' hFc continuous_const
  intro x
  exact sub_eq_zero.mp (congrFun hzero x)

end Phi44.Proofs.Generator
