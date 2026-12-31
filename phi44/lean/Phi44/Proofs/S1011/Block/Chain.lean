module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Defs.S1011.Chains
public import Phi44.Proofs.S1011.Cov.ChainMoments
public import Phi44.Proofs.S1011.Cov.BlockProduct
import Phi44.Proofs.S1011.Block.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Fourth cumulants along the finite-torus observation chain

Each step of the chain preserves the cumulant of a linear observable
after pulling the observable back through the deterministic block map.
-/

noncomputable section

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped Matrix NNReal ENNReal

namespace Phi44.Proofs

private theorem cum4_map_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} {V : Y → ℝ} (hf : Measurable f) (hV : Measurable V) :
    cum4 (μ.map f) V = cum4 μ (V ∘ f) := by
  unfold cum4
  rw [integral_map hf.aemeasurable (hV.pow_const 4).aestronglyMeasurable,
    integral_map hf.aemeasurable (hV.pow_const 2).aestronglyMeasurable]
  rfl

private theorem cum4_prod_add_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {U : X → ℝ} {Z : Y → ℝ} (hU : Measurable U) (hZ : Measurable Z) (h4 : MemLp U 4 μ)
    (v : ℝ≥0) (hLaw : η.map Z = gaussianReal 0 v) :
    cum4 (μ.prod η) (fun p => U p.1 + Z p.2) = cum4 μ U := by
  have he := cum4_map_of_measurable (μ.prod η) (measurable_id.prodMap hZ)
    (V := fun p : X × ℝ => U p.1 + p.2) (by fun_prop)
  change cum4 ((μ.prod η).map (Prod.map id Z)) (fun p => U p.1 + p.2) = _ at he
  rw [← Measure.map_prod_map μ η measurable_id hZ, Measure.map_id, hLaw] at he
  exact he.symm.trans (cum4_prod_add_gaussian μ U h4 v)

private theorem centered_multivariate_projection {X : Type*} [Fintype X] [DecidableEq X]
    (S : Matrix X X ℝ) (F : (X → ℝ) →L[ℝ] ℝ) :
    ∃ v : ℝ≥0, ((multivariateGaussian 0 S).map WithLp.ofLp).map F = gaussianReal 0 v := by
  let L : EuclideanSpace ℝ X →L[ℝ] ℝ :=
    F.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ)).toContinuousLinearMap
  rw [Measure.map_map F.continuous.measurable (PiLp.continuous_ofLp 2 _).measurable]
  change ∃ v, (multivariateGaussian 0 S).map L = gaussianReal 0 v
  rw [IsGaussian.map_eq_gaussianReal]
  have h : (∫ x, L x ∂multivariateGaussian 0 S) = 0 := by
    calc
      _ = L (∫ x, x ∂multivariateGaussian 0 S) :=
        L.integral_comp_comm (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))
      _ = 0 := by rw [integral_id_multivariateGaussian, map_zero]
  rw [h]
  exact ⟨_, rfl⟩

private theorem centered_first_projection (N : ℕ) [NeZero N] (F : TorusField N →L[ℝ] ℝ) :
    ∃ v : ℝ≥0, (noiseLaw N).map F = gaussianReal 0 v :=
  centered_multivariate_projection _ F

private theorem centered_standard_projection (X : Type*) [Fintype X] [DecidableEq X]
    (F : (X → ℝ) →L[ℝ] ℝ) :
    ∃ v : ℝ≥0, (stdGaussianField X).map F = gaussianReal 0 v := by
  have he : (multivariateGaussian (0 : EuclideanSpace ℝ X) (1 : Matrix X X ℝ)).map WithLp.ofLp =
      stdGaussianField X := by
    rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map]
    · change (stdGaussianField X).map id = _
      rw [Measure.map_id]
    · exact (PiLp.continuous_ofLp 2 _).measurable
    · exact (PiLp.continuous_toLp 2 _).measurable
  rw [← he]
  exact centered_multivariate_projection 1 F

private theorem linear_memLp {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} {p : ℝ≥0∞}
    (hμ : ∀ i : X, MemLp (fun φ => φ i) p μ) (F : (X → ℝ) →L[ℝ] ℝ) :
    MemLp (fun φ => F φ) p μ := by
  classical
  have he (φ : X → ℝ) : F φ = ∑ i, F (Pi.single i 1) * φ i := by
    have hsum : (∑ i : X, Pi.single i (φ i)) = φ := by
      ext i
      rw [Finset.sum_apply, Fintype.sum_pi_single]
    calc
      F φ = F (∑ i, Pi.single i (φ i)) := congrArg F hsum.symm
      _ = ∑ i, F (Pi.single i 1) * φ i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show Pi.single i (φ i) = φ i • (Pi.single i 1 : X → ℝ) by
          rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  change MemLp (fun φ => F φ) p μ
  rw [funext he]
  exact memLp_finsetSum _ fun i _ => (hμ i).const_mul _

private def matrixMap {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix Y X ℝ) :
    (X → ℝ) →L[ℝ] (Y → ℝ) :=
  A.mulVecLin.toContinuousLinearMap

private theorem matrixMap_apply {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix Y X ℝ) (φ : X → ℝ) :
    matrixMap A φ = A *ᵥ φ := rfl

private theorem cum4_transition {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} {η : Measure (Y → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : ∀ i : X, MemLp (fun φ => φ i) 4 μ) (A : Matrix Y X ℝ) (F : (Y → ℝ) →L[ℝ] ℝ)
    (hF : ∃ v : ℝ≥0, η.map F = gaussianReal 0 v) :
    cum4 ((μ.prod η).map (fun p => A *ᵥ p.1 + p.2)) F = cum4 μ (fun φ => F (A *ᵥ φ)) := by
  obtain ⟨v, hv⟩ := hF
  have hm : Measurable (fun p : (X → ℝ) × (Y → ℝ) => A *ᵥ p.1 + p.2) := by
    simp only [← matrixMap_apply]
    fun_prop
  rw [cum4_map_of_measurable _ hm F.continuous.measurable]
  change cum4 (μ.prod η) (fun p => F (A *ᵥ p.1 + p.2)) = _
  simp only [map_add]
  let U := F.comp (matrixMap A)
  exact cum4_prod_add_map μ η U.continuous.measurable F.continuous.measurable (linear_memLp hμ U) v hv

private def reindexMap {X Y : Type*} (e : Y → X) : (X → ℝ) →L[ℝ] (Y → ℝ) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (e y)

/-- Pull a linear observable back through all the deterministic maps of the chain. -/
public theorem blockChain_cum4 (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (hI : ∀ m ≤ M, ∀ x : TorusSite (levelSide Q b M m),
      MemLp (fun φ => φ x) 4 (levelLaw b Q M mass g m))
    (hspin : ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 4 (spinLaw b Q M mass g))
    (m : ℕ) (hm : m ≤ M) (F : TorusField (levelSide Q b M m) →L[ℝ] ℝ) :
    cum4 (levelLaw b Q M mass g m) F = cum4 (spinLaw b Q M mass g)
      (fun φ => F (covariance_blockProduct b Q M m hm *ᵥ (smoothing (levelSide Q b M 0) *ᵥ φ))) := by
  have hc := h b Q M mass g hg
  induction m with
  | zero =>
    simp only [covariance_blockProduct, Matrix.one_mulVec]
    rw [hc.2.2.2.1, firstObservationLaw_levelSide b Q M mass g hc.1]
    let : IsProbabilityMeasure (spinLaw b Q M mass g) := hc.1.isProbabilityMeasure
    let : IsProbabilityMeasure (noiseLaw (levelSide Q b M 0)) := by
      unfold noiseLaw
      infer_instance
    exact cum4_transition hspin _ F (centered_first_projection _ F)
  | succ m ih =>
    let N := levelSide Q b M (m + 1)
    let e := siteCast (levelSide_succ Q b M m hm).symm
    let E := reindexMap e
    let A := blockAvg b N
    let μ := levelLaw b Q M mass g m
    let η := stdGaussianField (TorusSite N)
    have hlt : m ≤ M := by omega
    let : IsProbabilityMeasure μ := (hc.2.1.1 m hlt).isProbabilityMeasure
    let : IsProbabilityMeasure (μ.map E) :=
      inferInstance
    let : IsProbabilityMeasure η := by unfold η stdGaussianField; infer_instance
    have hi (x : TorusSite (b * N)) : MemLp (fun φ => φ x) 4 (μ.map E) :=
      (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable
        E.continuous.measurable.aemeasurable).mpr (hI m hlt (e x))
    rw [hc.2.2.2.2 m hm]
    change cum4 (((μ.map E).prod η).map (fun p => A *ᵥ p.1 + p.2)) F = _
    rw [cum4_transition hi A F (centered_standard_projection _ F)]
    let G := F.comp (matrixMap A)
    change cum4 (μ.map E) G = _
    rw [cum4_map_of_measurable _ E.continuous.measurable G.continuous.measurable]
    change cum4 μ (G.comp E) = _
    rw [ih hlt (G.comp E)]
    congr 1
    funext φ
    let P := covariance_blockProduct b Q M m hlt
    let ψ := smoothing (levelSide Q b M 0) *ᵥ φ
    change F (A *ᵥ ((P *ᵥ ψ) ∘ e)) = F ((A * P.submatrix e id) *ᵥ ψ)
    apply congrArg F
    rw [← Matrix.mulVec_mulVec]
    rfl

private theorem integrable_sixth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (h : MemLp U 6 μ) :
    Integrable (fun x => U x ^ 6) μ :=
  (integrable_norm_iff (show AEStronglyMeasurable (fun x => U x ^ 6) μ from
    h.aestronglyMeasurable.pow 6)).mp (by
      simpa only [norm_pow] using (h : MemLp U ((6 : ℕ) : ℝ≥0∞) μ).integrable_norm_pow')

private theorem integral_prod_sixth_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {η : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {U : X → ℝ} {Z : Y → ℝ} (hU : MemLp U 6 μ) (hZ : MemLp Z 6 η)
    (hmean : (∫ y, Z y ∂η) = 0) :
    (∫ x, U x ^ 6 ∂μ) ≤ ∫ p : X × Y, (U p.1 + Z p.2) ^ 6 ∂μ.prod η := by
  have hp := integrable_sixth ((hU.comp_fst η).add (hZ.comp_snd μ))
  simp only [Pi.add_apply] at hp
  rw [integral_prod _ hp]
  refine integral_mono (integrable_sixth hU) hp.integral_prod_left fun x => ?_
  have hi : MemLp (fun y => U x + Z y) 6 η := (memLp_const (U x)).add hZ
  have hmean' : (∫ y, U x + Z y ∂η) = U x := by
    rw [integral_add (integrable_const _) (hZ.integrable (by norm_num)), hmean, add_zero,
      integral_const, probReal_univ, one_smul]
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ (6 : ℕ)) :=
    Even.convexOn_pow (by decide)
  have he := hc.map_integral_le (continuous_id.pow 6).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (hi.integrable (by norm_num)) (integrable_sixth hi)
  rw [hmean'] at he
  exact he

private theorem sixth_transition {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} {η : Measure (Y → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : ∀ i : X, MemLp (fun φ => φ i) 6 μ) (A : Matrix Y X ℝ) (F : (Y → ℝ) →L[ℝ] ℝ)
    (hF : ∃ v : ℝ≥0, η.map F = gaussianReal 0 v) :
    (∫ φ, F (A *ᵥ φ) ^ 6 ∂μ) ≤
      ∫ φ, F φ ^ 6 ∂((μ.prod η).map (fun p => A *ᵥ p.1 + p.2)) := by
  obtain ⟨v, hv⟩ := hF
  have hm : Measurable (fun p : (X → ℝ) × (Y → ℝ) => A *ᵥ p.1 + p.2) := by
    simp only [← matrixMap_apply]
    fun_prop
  rw [integral_map hm.aemeasurable (F.continuous.measurable.pow_const 6).aestronglyMeasurable]
  simp only [map_add]
  let U := F.comp (matrixMap A)
  have hF6 : MemLp (fun φ => F φ) 6 η := by
    have hh := (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      F.continuous.measurable.aemeasurable).mp (by rw [hv]; exact memLp_id_gaussianReal 6)
    exact hh
  have hF0 : (∫ φ, F φ ∂η) = 0 := by
    have ht := integral_map (μ := η) F.continuous.measurable.aemeasurable
      (f := id) measurable_id.aestronglyMeasurable
    rw [hv] at ht
    simp only [id_eq, integral_id_gaussianReal] at ht
    exact ht.symm
  exact integral_prod_sixth_le (linear_memLp hμ U) hF6 hF0

/-- Adding the independent centered noises can only increase the sixth moment. -/
public theorem blockChain_sixth_le (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (hI : ∀ m ≤ M, ∀ x : TorusSite (levelSide Q b M m),
      MemLp (fun φ => φ x) 6 (levelLaw b Q M mass g m))
    (hspin : ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 6 (spinLaw b Q M mass g))
    (m : ℕ) (hm : m ≤ M) (F : TorusField (levelSide Q b M m) →L[ℝ] ℝ) :
    (∫ φ, F (covariance_blockProduct b Q M m hm *ᵥ (smoothing (levelSide Q b M 0) *ᵥ φ)) ^ 6
      ∂spinLaw b Q M mass g) ≤ ∫ φ, F φ ^ 6 ∂levelLaw b Q M mass g m := by
  have hc := h b Q M mass g hg
  induction m with
  | zero =>
    simp only [covariance_blockProduct, Matrix.one_mulVec]
    rw [hc.2.2.2.1, firstObservationLaw_levelSide b Q M mass g hc.1]
    let : IsProbabilityMeasure (spinLaw b Q M mass g) := hc.1.isProbabilityMeasure
    let : IsProbabilityMeasure (noiseLaw (levelSide Q b M 0)) := by unfold noiseLaw; infer_instance
    exact sixth_transition hspin _ F (centered_first_projection _ F)
  | succ m ih =>
    let N := levelSide Q b M (m + 1)
    let e := siteCast (levelSide_succ Q b M m hm).symm
    let E := reindexMap e
    let A := blockAvg b N
    let μ := levelLaw b Q M mass g m
    let η := stdGaussianField (TorusSite N)
    have hlt : m ≤ M := by omega
    let : IsProbabilityMeasure μ := (hc.2.1.1 m hlt).isProbabilityMeasure
    let : IsProbabilityMeasure (μ.map E) := inferInstance
    let : IsProbabilityMeasure η := by unfold η stdGaussianField; infer_instance
    have hi (x : TorusSite (b * N)) : MemLp (fun φ => φ x) 6 (μ.map E) :=
      (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable
        E.continuous.measurable.aemeasurable).mpr (hI m hlt (e x))
    rw [hc.2.2.2.2 m hm]
    change _ ≤ ∫ φ, F φ ^ 6 ∂((μ.map E).prod η).map (fun p => A *ᵥ p.1 + p.2)
    let G := F.comp (matrixMap A)
    have hstep := sixth_transition hi A F (centered_standard_projection _ F)
    change (∫ φ, G φ ^ 6 ∂μ.map E) ≤ _ at hstep
    rw [integral_map E.continuous.measurable.aemeasurable
      (G.continuous.measurable.pow_const 6).aestronglyMeasurable] at hstep
    refine le_trans ?_ hstep
    convert ih hlt (G.comp E) using 2
    funext φ
    let P := covariance_blockProduct b Q M m hlt
    let ψ := smoothing (levelSide Q b M 0) *ᵥ φ
    change F ((A * P.submatrix e id) *ᵥ ψ) ^ 6 = F (A *ᵥ ((P *ᵥ ψ) ∘ e)) ^ 6
    rw [← Matrix.mulVec_mulVec]
    rfl
    rfl

end Phi44.Proofs
