module

public import Phi44.Proofs.P1.OU.ItoWienerPast
public import Phi44.Proofs.P1.OU.ItoGridDriver
import Phi44.Proofs.P1.OU.ItoGaussianProduct
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Itô expansion on a Wiener product space

Dyadic partitions have summable squared meshes. For the Wiener driver and an
independent initial state, the Gaussian innovation estimates apply on these
partitions and give the almost-sure Itô expansion used at paper line 4993.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open TorusRev.Wiener

variable {ι E G : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Index of the uniform grid with `2^q` intervals. -/
@[expose] public def ouItoDyadic (q : ℕ) : ℕ := 2 ^ q - 1

private theorem ou_dyadic_count (q : ℕ) : ouItoDyadic q + 1 = 2 ^ q :=
  Nat.sub_add_cancel (Nat.one_le_pow q 2 (by decide))

private theorem ou_dyadic_tendsto : Tendsto ouItoDyadic atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)).eventually_ge_atTop (k + 1)
  filter_upwards [h] with q hq
  have he : k + 1 ≤ ouItoDyadic q + 1 := by rwa [ou_dyadic_count]
  exact Nat.le_of_add_le_add_right he

private theorem ou_dyadic_square_sum (r t : ℝ) :
    Summable (fun q => ∑ _k ∈ range (ouItoDyadic q + 1), ouItoMesh r t (ouItoDyadic q) ^ 2) := by
  have h (q : ℕ) : (∑ _k ∈ range (ouItoDyadic q + 1), ouItoMesh r t (ouItoDyadic q) ^ 2) =
      (t - r) ^ 2 * (1 / 2 : ℝ) ^ q := by
    simp only [sum_const, card_range, nsmul_eq_mul, ouItoMesh, ← Nat.cast_add_one,
      ou_dyadic_count, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
    field_simp
  simpa only [h] using
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left ((t - r) ^ 2)

private theorem ou_wiener_product_moments (μ : Measure E) [IsProbabilityMeasure μ]
    {u v : ℝ≥0} (huv : u ≤ v) (i j : ι) :
    let Q := fun ω : E × WienerPath ι =>
      (ω.2 v i - ω.2 u i) * (ω.2 v j - ω.2 u j) -
        (if i = j then ((v : ℝ) - u) else 0)
    MemLp Q 2 (μ.prod (wienerMeasure ι)) ∧ (∫ ω, Q ω ∂(μ.prod (wienerMeasure ι))) = 0 ∧
      (∫ ω, Q ω ^ 2 ∂(μ.prod (wienerMeasure ι))) ≤
        (2 * ouGauss4.toReal + 2) * ((v : ℝ) - u) ^ 2 := by
  let D := fun i (γ : WienerPath ι) => γ v i - γ u i
  let s := Real.toNNReal ((v : ℝ) - u)
  have hs : (s : ℝ) = (v : ℝ) - u := Real.coe_toNNReal _ (sub_nonneg.mpr huv)
  have hD (k : ι) : HasLaw (D k) (gaussianReal 0 s) (wienerMeasure ι) :=
    ⟨((measurable_eval_coord v k).sub (measurable_eval_coord u k)).aemeasurable, map_increment_coord ι k huv⟩
  have hInd (i j : ι) (hij : i ≠ j) : IndepFun (D i) (D j) (wienerMeasure ι) :=
    (iIndepFun_increment_coord ι u v).indepFun hij
  obtain ⟨hm, hz, hle⟩ := ou_gaussian_centered_product D s hD hInd i j
  let Q := fun γ : WienerPath ι => D i γ * D j γ - (if i = j then (s : ℝ) else 0)
  have hQ : Measurable Q :=
    (((measurable_eval_coord v i).sub (measurable_eval_coord u i)).mul
      ((measurable_eval_coord v j).sub (measurable_eval_coord u j))).sub_const _
  have hpres : MeasurePreserving (Prod.snd : E × WienerPath ι → WienerPath ι)
      (μ.prod (wienerMeasure ι)) (wienerMeasure ι) := measurePreserving_snd
  have he (ω : E × WienerPath ι) : Q ω.2 =
      (ω.2 v i - ω.2 u i) * (ω.2 v j - ω.2 u j) - (if i = j then ((v : ℝ) - u) else 0) := by
    simp only [Q, D, hs]
  simp_rw [← he]
  refine ⟨hm.comp_measurePreserving hpres, ?_, ?_⟩
  · have hh := integral_map (μ := μ.prod (wienerMeasure ι))
      (φ := Prod.snd) measurable_snd.aemeasurable
      (f := Q) (by rw [hpres.map_eq]; exact hQ.aestronglyMeasurable)
    rw [hpres.map_eq] at hh
    exact hh.symm.trans hz
  · have hh := integral_map (μ := μ.prod (wienerMeasure ι))
      (φ := Prod.snd) measurable_snd.aemeasurable
      (f := fun w => Q w ^ 2) (by rw [hpres.map_eq]; exact (hQ.pow_const 2).aestronglyMeasurable)
    rw [hpres.map_eq] at hh
    rw [← hh, ← hs]
    exact hle

/-- Itô on a Wiener product space for adapted additive paths with continuous
drift. The formula uses the almost-sure limit of left dyadic sums. -/
public theorem ou_ito_wiener [MeasurableSpace G] [BorelSpace G] (μ : Measure E)
    [IsProbabilityMeasure μ] {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (σ : EuclideanSpace ℝ ι →L[ℝ] G) (X b : ℝ → E × WienerPath ι → G)
    (hX : ∀ᵐ ω ∂(μ.prod (wienerMeasure ι)), ContinuousOn (fun u => X u ω) (Icc r t))
    (hb : ∀ᵐ ω ∂(μ.prod (wienerMeasure ι)), ContinuousOn (fun u => b u ω) (Icc r t))
    (hXm : ∀ u, Measurable[ouWienerFiltration (E := E) (ι := ι) u.toNNReal] (X u))
    (hpath : ∀ᵐ ω ∂(μ.prod (wienerMeasure ι)), ∀ u ∈ Icc r t, ∀ v ∈ Icc r t,
      X v ω - X u ω = σ (ω.2 v.toNNReal - ω.2 u.toNNReal) + ∫ s in u..v, b s ω)
    {F : G → ℝ} (hF : ContDiff ℝ 2 F) :
    let A := fun u ω => ∑ i,
      fderiv ℝ (fderiv ℝ F) (X u ω) (σ (EuclideanSpace.basisFun ι ℝ i)) (σ (EuclideanSpace.basisFun ι ℝ i))
    ∀ᵐ ω ∂(μ.prod (wienerMeasure ι)),
      IntervalIntegrable (fun u => fderiv ℝ F (X u ω) (b u ω)) volume r t ∧
      IntervalIntegrable (fun u => A u ω) volume r t ∧
      Tendsto (fun q => ∑ k ∈ range (ouItoDyadic q + 1),
        let u := ouItoTime r t (ouItoDyadic q) k
        let v := ouItoTime r t (ouItoDyadic q) (k + 1)
        fderiv ℝ F (X u ω) (σ (ω.2 v.toNNReal - ω.2 u.toNNReal))) atTop
        (𝓝 (F (X t ω) - F (X r ω) -
          (∫ u in r..t, fderiv ℝ F (X u ω) (b u ω)) - (1 / 2) * ∫ u in r..t, A u ω)) := by
  let τ := fun q k => (ouItoTime r t (ouItoDyadic q) k).toNNReal
  let W := fun (u : ℝ) (ω : E × WienerPath ι) => ω.2 u.toNNReal
  let Q := fun i j q k => ouItoCentered W r t ouItoDyadic i j q k
  have hτ (q : ℕ) : Monotone (τ q) := by
    intro k j hkj
    exact Real.toNNReal_le_toNNReal (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj) (ou_itoMesh_nonneg hrt _)) r)
  have hstep (q k : ℕ) : (τ q (k + 1) : ℝ) - τ q k = ouItoMesh r t (ouItoDyadic q) := by
    have hc (j) : (τ q j : ℝ) = ouItoTime r t (ouItoDyadic q) j :=
      Real.coe_toNNReal _ (hr.trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (ou_itoMesh_nonneg hrt _))))
    rw [hc, hc, ou_itoTime_succ, add_sub_cancel_left]
  let ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (E × WienerPath ι)) := fun q =>
    ⟨fun k => ouWienerFiltration (τ q k),
      (ouWienerFiltration (E := E) (ι := ι)).mono'.comp (hτ q),
      fun k => (ouWienerFiltration (E := E) (ι := ι)).le (τ q k)⟩
  have hcoord {u v : ℝ≥0} (huv : u ≤ v) :
      Measurable[ouWienerFiltration (E := E) (ι := ι) v] (fun ω : E × WienerPath ι => ω.2 u) := by
    have h := ou_wiener_measurable_past_comp (E := E) (ι := ι) v
      ((ContinuousMap.measurable_eval u).comp measurable_snd)
    simpa only [Function.comp_def, ouWienerPast, TorusRev.W13D.pastPath,
      ContinuousMap.coe_mk, min_eq_left huv] using h
  let Δ := fun q k (ω : E × WienerPath ι) => ω.2 (τ q (k + 1)) - ω.2 (τ q k)
  let f := fun i j q (z : EuclideanSpace ℝ ι) =>
    z i * z j - (if i = j then 1 else 0) * ouItoMesh r t (ouItoDyadic q)
  have hf i j q : Measurable (f i j q) :=
    ((PiLp.continuous_apply 2 _ i).measurable.mul (PiLp.continuous_apply 2 _ j).measurable).sub_const _
  have hYm i j q k : Measurable[ℱ q (k + 1)] (Q i j q k) :=
    (hf i j q).comp ((hcoord le_rfl).sub (hcoord (hτ q (Nat.le_succ k))))
  have hYi i j q k : Indep (ℱ q k) ((borel ℝ).comap (Q i j q k)) (μ.prod (wienerMeasure ι)) := by
    have hl : (borel ℝ).comap (Q i j q k) ≤ MeasurableSpace.comap (Δ q k) inferInstance := by
      change (borel ℝ).comap (f i j q ∘ Δ q k) ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hf i j q).comap_le
    exact indep_of_indep_of_le_right (ou_wiener_increment_indep μ (hτ q (Nat.le_succ k))) hl
  have hM i j q k :
      MemLp (Q i j q k) 2 (μ.prod (wienerMeasure ι)) ∧
      (∫ ω, Q i j q k ω ∂(μ.prod (wienerMeasure ι))) = 0 ∧
      (∫ ω, Q i j q k ω ^ 2 ∂(μ.prod (wienerMeasure ι))) ≤
        (2 * ouGauss4.toReal + 2) * ouItoMesh r t (ouItoDyadic q) ^ 2 := by
    have hh := ou_wiener_product_moments μ (hτ q (Nat.le_succ k)) i j
    have he : Q i j q k = fun ω => Δ q k ω i * Δ q k ω j -
        (if i = j then ((τ q (k + 1) : ℝ) - τ q k) else 0) := by
      funext ω
      change Δ q k ω i * Δ q k ω j -
        (if i = j then 1 else 0) * ouItoMesh r t (ouItoDyadic q) = _
      rw [hstep]
      split_ifs <;> simp only [one_mul, zero_mul]
    rw [he, ← hstep]
    exact hh
  have hE (i j : ι) : Summable fun q => ∑ k ∈ range (ouItoDyadic q + 1),
      ∫ ω, Q i j q k ω ^ 2 ∂(μ.prod (wienerMeasure ι)) := by
    refine ((ou_dyadic_square_sum r t).mul_left (2 * ouGauss4.toReal + 2)).of_nonneg_of_le
      (fun q => sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro q
    rw [mul_sum]
    exact sum_le_sum fun k _ => (hM i j q k).2.2
  exact ou_ito_grid_driver hrt ou_dyadic_tendsto ℱ W σ X b hX
    (Eventually.of_forall fun ω => (ω.2.continuous.comp continuous_real_toNNReal).continuousOn)
    hb (fun q k => hXm _) hpath hYm hYi (fun i j q k => (hM i j q k).1)
    (fun i j q k => (hM i j q k).2.1) hE hF

end Phi44.Proofs
