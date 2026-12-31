module

public import Phi44.Proofs.P1.OU.ItoWiener
import Phi44.Proofs.P1.OU.GaussianCompensation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wiener sums on arbitrary increasing grids

The bracket argument in line 5001 applies to deterministic grids formed
by joining the dyadic subdivisions of the intervals between observation
times. Neither the step lengths nor the number of grid points needs to
be fixed across subdivisions.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Phi44.Proofs

open TorusRev.Wiener

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

private theorem ou_partition_increment_char (μ : Measure E) [IsProbabilityMeasure μ]
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ ι) :
    (∫ y, Complex.exp ((⟪x, y⟫_ℝ : ℂ) * Complex.I)
      ∂(μ.prod (wienerMeasure ι)).map (fun ω : E × WienerPath ι => ω.2 t - ω.2 s)) =
      (Real.exp (-(((t : ℝ) - s) * ‖x‖ ^ 2) / 2) : ℂ) := by
  let D := fun γ : WienerPath ι => γ t - γ s
  have hD : Measurable D := (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  have he : (μ.prod (wienerMeasure ι)).map (D ∘ Prod.snd) =
      gaussianVec ι (Real.toNNReal ((t : ℝ) - s)) := by
    rw [← Measure.map_map hD measurable_snd, Measure.map_snd_prod]
    simpa only [measure_univ, one_smul] using (map_increment_wienerMeasure (ι := ι) hst)
  let d := Real.toNNReal ((t : ℝ) - s)
  have hd : (d : ℝ) = (t : ℝ) - s := Real.coe_toNNReal _ (sub_nonneg.mpr hst)
  change (∫ y, _ ∂(μ.prod (wienerMeasure ι)).map (D ∘ Prod.snd)) = _
  rw [he, gaussianVec_eq_multivariateGaussian]
  have hχ : (∫ y : EuclideanSpace ℝ ι, Complex.exp ((⟪x, y⟫_ℝ : ℂ) * Complex.I)
      ∂multivariateGaussian 0 ((d : ℝ) • (1 : Matrix ι ι ℝ))) =
      charFun (multivariateGaussian 0 ((d : ℝ) • (1 : Matrix ι ι ℝ))) x := by
    rw [charFun_apply]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => congrArg (fun z : ℝ => Complex.exp ((z : ℂ) * Complex.I))
      (real_inner_comm y x)
  change (∫ y : EuclideanSpace ℝ ι, _ ∂multivariateGaussian 0 ((d : ℝ) • (1 : Matrix ι ι ℝ))) = _
  have hS : ((d : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul d.2
  rw [hχ, charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS x]
  have heq : dotProduct x.ofLp (((d : ℝ) • (1 : Matrix ι ι ℝ)).mulVec x.ofLp) =
      (d : ℝ) * ‖x‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [← hd, heq, Complex.ofReal_exp]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  push_cast
  ring_nf

/-- The Gaussian characteristic-function estimate on one increasing
deterministic Wiener partition. -/
public theorem ou_wiener_partition_characteristic (μ : Measure E) [IsProbabilityMeasure μ]
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (N : ℕ)
    (a : ℕ → E × WienerPath ι → EuclideanSpace ℝ ι)
    (ha : ∀ j, Measurable[ouWienerFiltration (E := E) (ι := ι) (τ j)] (a j))
    {v : ℝ} (hv : 0 ≤ v) :
    let S := fun ω : E × WienerPath ι => ∑ j ∈ range N,
      ⟪a j ω, ω.2 (τ (j + 1)) - ω.2 (τ j)⟫_ℝ
    let V := fun ω => ∑ j ∈ range N, ((τ (j + 1) : ℝ) - τ j) * ‖a j ω‖ ^ 2
    Integrable (fun ω => |V ω - v|) (μ.prod (wienerMeasure ι)) →
    ‖(∫ ω, Complex.exp ((S ω : ℂ) * Complex.I) ∂(μ.prod (wienerMeasure ι))) -
        (Real.exp (-v / 2) : ℂ)‖ ≤ (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) *
        ∫ ω, |V ω - v| ∂(μ.prod (wienerMeasure ι)) := by
  intro S V hV
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (E × WienerPath ι)) :=
    ⟨fun k => ouWienerFiltration (τ k), (ouWienerFiltration (E := E) (ι := ι)).mono'.comp hτ,
      fun k => (ouWienerFiltration (E := E) (ι := ι)).le (τ k)⟩
  have hcoord {u v : ℝ≥0} (huv : u ≤ v) :
      Measurable[ouWienerFiltration (E := E) (ι := ι) v] (fun ω : E × WienerPath ι => ω.2 u) := by
    have h := ou_wiener_measurable_past_comp (E := E) (ι := ι) v
      ((ContinuousMap.measurable_eval u).comp measurable_snd)
    simpa only [Function.comp_def, ouWienerPast, TorusRev.W13D.pastPath,
      ContinuousMap.coe_mk, min_eq_left huv] using h
  exact ou_gaussian_sum_characteristic ℱ a
    (fun k ω => ω.2 (τ (k + 1)) - ω.2 (τ k)) (fun k => (τ (k + 1) : ℝ) - τ k)
    (fun k => sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ k))))
    ha (fun k => (hcoord le_rfl).sub (hcoord (hτ (Nat.le_succ k))))
    (fun k => ou_wiener_increment_indep μ (hτ (Nat.le_succ k)))
    (fun k x => ou_partition_increment_char μ (hτ (Nat.le_succ k)) x) N hv hV

/-- The Gaussian characteristic-function estimate passes to a limit of
stochastic sums on increasing grids, provided their brackets converge in
mean. The integrands can be chosen separately on each grid interval. -/
public theorem ou_wiener_partition_limit_characteristic (μ : Measure E) [IsProbabilityMeasure μ]
    (τ : ℕ → ℕ → ℝ≥0) (hτ : ∀ q, Monotone (τ q)) (N : ℕ → ℕ)
    (a : ℕ → ℕ → E × WienerPath ι → EuclideanSpace ℝ ι)
    (ha : ∀ q j, Measurable[ouWienerFiltration (E := E) (ι := ι) (τ q j)] (a q j))
    (X B : E × WienerPath ι → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    let S := fun q (ω : E × WienerPath ι) => ∑ j ∈ range (N q),
      ⟪a q j ω, ω.2 (τ q (j + 1)) - ω.2 (τ q j)⟫_ℝ
    let V := fun q ω => ∑ j ∈ range (N q), ((τ q (j + 1) : ℝ) - τ q j) * ‖a q j ω‖ ^ 2
    (∀ᵐ ω ∂(μ.prod (wienerMeasure ι)), Tendsto (fun q => S q ω) atTop (𝓝 (X ω))) →
    (∀ q, Integrable (fun ω => |V q ω - B ω|) (μ.prod (wienerMeasure ι))) →
    Integrable (fun ω => |B ω - v|) (μ.prod (wienerMeasure ι)) →
    Tendsto (fun q => ∫ ω, |V q ω - B ω| ∂(μ.prod (wienerMeasure ι))) atTop (𝓝 0) →
    ‖(∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂(μ.prod (wienerMeasure ι))) -
        (Real.exp (-v / 2) : ℂ)‖ ≤ (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) *
        ∫ ω, |B ω - v| ∂(μ.prod (wienerMeasure ι)) := by
  intro S V hS hVi hBi hV
  let P := μ.prod (wienerMeasure ι)
  let C := 2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let phase := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hSm (q : ℕ) : Measurable (S q) := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    have hAm := (ha q j).mono (ouWienerFiltration.le _) le_rfl
    have hBm : Measurable (fun ω : E × WienerPath ι =>
        ω.2 (τ q (j + 1)) - ω.2 (τ q j)) :=
      ((ContinuousMap.measurable_eval (τ q (j + 1))).sub
        (ContinuousMap.measurable_eval (τ q j))).comp measurable_snd
    exact continuous_inner.measurable.comp (hAm.prodMk hBm)
  have hc : Tendsto (fun q => ∫ ω, phase (S q ω) ∂P) atTop (𝓝 (∫ ω, phase (X ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun q => (hphase.measurable.comp (hSm q)).aestronglyMeasurable)
      (integrable_const _) (fun q => Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le) ?_
    filter_upwards [hS] with ω hω
    exact (hphase.continuousAt.tendsto.comp hω)
  have heq (q : ℕ) : (fun ω => V q ω - v) = (fun ω => V q ω - B ω + (B ω - v)) := by
    funext ω
    ring
  have hi (q : ℕ) : Integrable (fun ω => |V q ω - v|) P := by
    have hm : Measurable (V q) :=
      Finset.measurable_fun_sum _ fun j _ =>
        ((((ha q j).mono (ouWienerFiltration.le _) le_rfl).norm).pow_const 2).const_mul _
    apply ((hVi q).add hBi).mono' (continuous_abs.measurable.comp (hm.sub_const v)).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      change ‖|V q ω - v|‖ ≤ |V q ω - B ω| + |B ω - v|
      rw [Real.norm_eq_abs, abs_abs, congrFun (heq q) ω]
      exact abs_add_le _ _
  have hle (q : ℕ) : (∫ ω, |V q ω - v| ∂P) ≤ (∫ ω, |V q ω - B ω| ∂P) + (∫ ω, |B ω - v| ∂P) := by
    rw [← integral_add (hVi q) hBi]
    exact integral_mono (hi q) ((hVi q).add hBi) fun ω => by
      rw [congrFun (heq q) ω]
      exact abs_add_le _ _
  have hineq (q : ℕ) := ou_wiener_partition_characteristic μ (τ q) (hτ q) (N q) (a q) (ha q) hv (hi q)
  have hlim := ((hV.add_const (∫ ω, |B ω - v| ∂P)).const_mul C)
  rw [zero_add] at hlim
  exact le_of_tendsto_of_tendsto
    ((hc.sub_const (Real.exp (-v / 2) : ℂ)).norm) hlim
    (Eventually.of_forall fun q => (hineq q).trans (mul_le_mul_of_nonneg_left (hle q) hC))

end Phi44.Proofs
