module

public import Phi44.Proofs.P1.OU.ItoWiener
public import Phi44.Proofs.P1.OU.WienerPartition
import Phi44.Proofs.P1.OU.WienerPiecewiseMean
import Phi44.Proofs.P1.OU.StationaryBracket

/-!
# The characteristic function of the sum of Itô remainders

On each interval in paper lines 4993–4997 the test is smooth in time
and state. Itô identifies the limit of the left sums on that interval.
Stationarity and integrable squared-gradient envelopes then allow all
intervals to be joined for the Gaussian characteristic-function estimate.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Phi44.Proofs

open TorusRev.Wiener

variable {ι E G : Type*} [Fintype ι] [MeasurableSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The Brownian coefficient of a smooth observable in coordinates. -/
@[expose] public noncomputable def ouItoNoiseVector {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : EuclideanSpace ℝ ι →L[ℝ] H) (F : H → ℝ) (x : H) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => fderiv ℝ F x (σ (EuclideanSpace.basisFun ι ℝ i)))

/-- The endpoint increment after subtracting the finite variation
terms in the Itô expansion. -/
@[expose] public noncomputable def ouItoRemainder {H Ω : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : EuclideanSpace ℝ ι →L[ℝ] H) (X b : ℝ → Ω → H) (F : H → ℝ)
    (r t : ℝ) (ω : Ω) : ℝ :=
  F (X t ω) - F (X r ω) -
    (∫ u in r..t, fderiv ℝ F (X u ω) (b u ω)) -
    (1 / 2) * ∫ u in r..t, ∑ i, fderiv ℝ (fderiv ℝ F) (X u ω)
      (σ (EuclideanSpace.basisFun ι ℝ i)) (σ (EuclideanSpace.basisFun ι ℝ i))

private theorem ou_ito_noise_vector_inner {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : EuclideanSpace ℝ ι →L[ℝ] H) (F : H → ℝ) (x : H) (z : EuclideanSpace ℝ ι) :
    ⟪ouItoNoiseVector σ F x, z⟫_ℝ = fderiv ℝ F x (σ z) := by
  let e := EuclideanSpace.basisFun ι ℝ
  have he : σ z = ∑ i, z i • σ (e i) := by
    conv_lhs => rw [← e.sum_repr z, map_sum]
    simp only [map_smul, EuclideanSpace.basisFun_repr, e]
  rw [he, map_sum]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ouItoNoiseVector,
    map_smul, smul_eq_mul, e]

/-- For a stationary state driven by a Wiener path, smooth observables
on consecutive intervals have the joined bracket bound for the sum of
their Itô remainders. -/
public theorem ou_ito_piecewise_wiener_characteristic
    [DecidableEq ι] [MeasurableSpace G] [BorelSpace G] (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : Measure G) (t : ℕ → ℝ≥0) (ht : Monotone t) (K : ℕ)
    (σ : EuclideanSpace ℝ ι →L[ℝ] (ℝ × G))
    (Y : ℝ≥0 → E × WienerPath ι → G) (b : ℝ → E × WienerPath ι → ℝ × G)
    (hY : ∀ ω, Continuous (fun u => Y u ω))
    (hYm : ∀ u, Measurable[ouWienerFiltration (E := E) (ι := ι) u] (Y u))
    (hYjoint : Measurable (fun p : ℝ≥0 × (E × WienerPath ι) => Y p.1 p.2))
    (hLaw : ∀ u, (μ.prod (wienerMeasure ι)).map (Y u) = ν)
    (hb : ∀ ω, Continuous (fun u => b u ω))
    (hPath : ∀ ω (u v : ℝ), 0 ≤ u → 0 ≤ v →
      (v, Y v.toNNReal ω) - (u, Y u.toNNReal ω) =
        σ (ω.2 v.toNNReal - ω.2 u.toNNReal) + ∫ z in u..v, b z ω)
    (F : ℕ → ℝ × G → ℝ) (hF : ∀ k, ContDiff ℝ 2 (F k))
    (hD : ∀ k ∈ range K, ∃ D : G → ℝ, Integrable D ν ∧
      ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), ∀ᵐ x ∂ν, ‖ouItoNoiseVector σ (F k) (u, x)‖ ^ 2 ≤ D x)
    {v : ℝ} (hv : 0 ≤ v) :
    let X := fun u ω => (u, Y u.toNNReal ω)
    let M := fun k => ouItoRemainder σ X b (F k) (t k : ℝ) (t (k + 1))
    let B := fun ω => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ‖ouItoNoiseVector σ (F k) (X u ω)‖ ^ 2
    ‖(∫ ω, Complex.exp (((∑ k ∈ range K, M k ω : ℝ) : ℂ) * Complex.I)
      ∂(μ.prod (wienerMeasure ι))) - (Real.exp (-v / 2) : ℂ)‖ ≤
      (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) * ∫ ω, |B ω - v| ∂(μ.prod (wienerMeasure ι)) := by
  intro X M B
  let P := μ.prod (wienerMeasure ι)
  let a := fun k (u : ℝ≥0) ω => ouItoNoiseVector σ (F k) ((u : ℝ), Y u ω)
  have hNoise (k : ℕ) : Continuous (ouItoNoiseVector σ (F k)) := by
    unfold ouItoNoiseVector
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      ((hF k).continuous_fderiv (by decide)).clm_apply continuous_const)
  have ha (k : ℕ) (u : ℝ≥0) :
      Measurable[ouWienerFiltration (E := E) (ι := ι) u] (a k u) :=
    (hNoise k).measurable.comp (measurable_const.prodMk (hYm u))
  have hXc (ω : E × WienerPath ι) : Continuous (fun u => X u ω) :=
    continuous_id.prodMk ((hY ω).comp continuous_real_toNNReal)
  have hXjoint : Measurable (fun p : ℝ × (E × WienerPath ι) => X p.1 p.2) :=
    measurable_fst.prodMk (hYjoint.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have hXmeas (u : ℝ) :
      Measurable[ouWienerFiltration (E := E) (ι := ι) u.toNNReal] (X u) :=
    measurable_const.prodMk (hYm u.toNNReal)
  have hc' (k : ℕ) (ω : E × WienerPath ι) :
      Continuous (fun u : ℝ => a k u.toNNReal ω) :=
    (hNoise k).comp (((continuous_subtype_val.comp continuous_real_toNNReal).prodMk
      ((hY ω).comp continuous_real_toNNReal)))
  have hInt (k : ℕ) (hk : k ∈ range K) :
      let I := Icc (t k : ℝ) (t (k + 1))
      (∀ u ∈ I, Integrable (fun ω => ‖a k u.toNNReal ω‖ ^ 2) P) ∧
      Integrable (fun (p : ℝ × (E × WienerPath ι)) => ‖a k p.1.toNNReal p.2‖ ^ 2)
        ((volume.restrict (Ioc (t k : ℝ) (t (k + 1)))).prod P) ∧
      ContinuousOn (fun u : ℝ => ∫ ω, ‖a k u.toNNReal ω‖ ^ 2 ∂P) I := by
    intro I
    obtain ⟨D, hDi, hDom⟩ := hD k hk
    let f := fun (u : ℝ) x => ‖ouItoNoiseVector σ (F k) ((u.toNNReal : ℝ), x)‖ ^ 2
    have huC : Continuous (fun u : ℝ => (u.toNNReal : ℝ)) :=
      continuous_subtype_val.comp continuous_real_toNNReal
    have hf (u : ℝ) : Continuous (f u) :=
      (((hNoise k).comp (continuous_const.prodMk continuous_id)).norm.pow 2)
    have hft (x : G) : Continuous (fun u : ℝ => f u x) :=
      (((hNoise k).comp (huC.prodMk continuous_const)).norm.pow 2)
    have hJoint : Measurable (fun (p : ℝ × (E × WienerPath ι)) => f p.1 (Y p.1.toNNReal p.2)) :=
      ((hNoise k).measurable.comp ((huC.measurable.comp measurable_fst).prodMk
        (measurable_snd.comp hXjoint))).norm.pow_const 2
    exact ou_stationary_observable_integrals (P := P) (μ := ν) (D := D)
      (fun u ω => Y u.toNNReal ω) f
      (fun u _ => ((hYjoint.comp (measurable_const.prodMk measurable_id)) :
        Measurable (Y u.toNNReal)).aemeasurable)
      (fun u _ => hLaw u.toNNReal) (fun u _ => (hf u).aestronglyMeasurable)
      hJoint.aestronglyMeasurable (Eventually.of_forall fun x => (hft x).continuousOn) hDi
      (fun u hu => by
        simpa only [f, Real.coe_toNNReal _ ((NNReal.coe_nonneg _).trans hu.1),
          Real.norm_of_nonneg (sq_nonneg _)] using hDom u hu)
  have hRemainder (k : ℕ) :
      ∀ᵐ ω ∂P, Tendsto (fun q => ∑ j ∈ range (ouItoDyadic q + 1),
        ⟪a k (ouWienerPieceTime t q k j) ω,
          ω.2 (ouWienerPieceTime t q k (j + 1)) - ω.2 (ouWienerPieceTime t q k j)⟫_ℝ)
        atTop (𝓝 (M k ω)) := by
    have hrt : (t k : ℝ) ≤ t (k + 1) := NNReal.coe_le_coe.mpr (ht (Nat.le_succ k))
    have hh := ou_ito_wiener μ (NNReal.coe_nonneg (t k)) hrt σ X b
      (Eventually.of_forall fun ω => (hXc ω).continuousOn)
      (Eventually.of_forall fun ω => (hb ω).continuousOn)
      hXmeas (Eventually.of_forall fun ω u hu w hw => hPath ω u w
        ((NNReal.coe_nonneg _).trans hu.1) ((NNReal.coe_nonneg _).trans hw.1)) (hF k)
    filter_upwards [hh] with ω hω
    have hterm (q j : ℕ) :
        a k (ouWienerPieceTime t q k j) ω =
          ouItoNoiseVector σ (F k) (X (ouItoTime (t k : ℝ) (t (k + 1)) (ouItoDyadic q) j) ω) := by
      have hn : 0 ≤ ouItoTime (t k : ℝ) (t (k + 1)) (ouItoDyadic q) j :=
        add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (ou_itoMesh_nonneg hrt _))
      unfold a X ouWienerPieceTime
      rw [Real.coe_toNNReal _ hn]
    simp_rw [hterm, ou_ito_noise_vector_inner, ouWienerPieceTime]
    exact hω.2.2
  have hMain := ou_wiener_piecewise_characteristic μ t ht K a ha
    (fun k _ => Eventually.of_forall fun ω => (hc' k ω).continuousOn)
    (fun k hk => (hInt k hk).1) (fun k hk => (hInt k hk).2.1)
    (fun k hk => (hInt k hk).2.2) M hv (fun k _ => hRemainder k)
  have hB : (fun ω => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)), ‖a k u.toNNReal ω‖ ^ 2) = B := by
    funext ω
    apply Finset.sum_congr rfl
    intro k _
    apply intervalIntegral.integral_congr
    intro u hu
    have hrt : (t k : ℝ) ≤ t (k + 1) := NNReal.coe_le_coe.mpr (ht (Nat.le_succ k))
    rw [uIcc_of_le hrt] at hu
    simp only [a, X, Real.coe_toNNReal _ ((NNReal.coe_nonneg _).trans hu.1)]
  rw [hB] at hMain
  exact hMain

end Phi44.Proofs
