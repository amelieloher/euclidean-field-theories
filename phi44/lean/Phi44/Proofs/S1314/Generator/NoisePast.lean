module

public import Phi44.Proofs.S1314.Generator.Adapted
import Phi44.Proofs.S1314.TorusRev.NoiseGauss
import Phi44.Proofs.P1.DynExist.NoiseInc
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Independence of the future white-noise increments from the initial field and past noise. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace Phi44.Proofs.Generator

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} {ν : Measure T} {ξ : (T → ℝ) → Ω → ℝ}

private theorem noise_gaussian (hξ : IsWhiteNoise ν ξ P) {J : Type*}
    (h : J → T → ℝ) (hh : ∀ j, MemLp (h j) 2 ν) :
    IsGaussianProcess (fun j => ξ (h j)) P := by
  classical
  constructor
  intro I
  have hM : AEMeasurable (fun ω (j : I) => ξ (h j) ω) P :=
    AEMeasurable.of_eval fun j => (hξ.hasLaw _ (hh j)).aemeasurable
  refine ⟨hM, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  let c (j : I) := L (fun i => if i = j then 1 else 0)
  have he (v : I → ℝ) : L v = ∑ j, c j * v j := by
    rw [show L v = (L : (I → ℝ) →ₗ[ℝ] ℝ) v from rfl, LinearMap.pi_apply_eq_sum_univ]
    simp only [smul_eq_mul, ContinuousLinearMap.coe_coe]
    exact Finset.sum_congr rfl fun j _ => by simp only [c, eq_comm, mul_comm]
  change ∃ m v, (P.map (fun ω (j : I) => ξ (h j) ω)).map L = gaussianReal m v
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hM]
  simp_rw [Function.comp_def, he]
  exact ⟨_, _, (TorusRev.whiteNoise_hasLaw_sum hξ Finset.univ c (fun j : I => h j) (fun j => hh j)).map_eq⟩

private theorem noise_memLp (hξ : IsWhiteNoise ν ξ P) {u : T → ℝ} (hu : MemLp u 2 ν) :
    MemLp (ξ u) 2 P := (hξ.hasLaw u hu).memLp (memLp_id_gaussianReal 2)

private theorem noise_variance (hξ : IsWhiteNoise ν ξ P) {u : T → ℝ} (hu : MemLp u 2 ν) :
    Var[ξ u; P] = ∫ z, u z ^ 2 ∂ν := by
  rw [(hξ.hasLaw u hu).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _]
  exact integral_nonneg fun z => sq_nonneg _

private theorem noise_orthogonal [IsFiniteMeasure P] (hξ : IsWhiteNoise ν ξ P)
    {u v : T → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν)
    (huv : ∀ᵐ z ∂ν, u z * v z = 0) : cov[ξ u, ξ v; P] = 0 := by
  have hl := hξ.linear 1 u v hu hv
  simp only [one_smul, one_mul] at hl
  change ξ (u + v) =ᵐ[P] ξ u + ξ v at hl
  have hvar := variance_add (noise_memLp hξ hu) (noise_memLp hξ hv)
  rw [← variance_congr hl, noise_variance hξ (hu.add hv), noise_variance hξ hu,
    noise_variance hξ hv] at hvar
  have hsum : (∫ z, (u + v) z ^ 2 ∂ν) = ∫ z, u z ^ 2 + v z ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [huv] with z hz
    simp only [Pi.add_apply, add_sq, mul_assoc, hz, mul_zero, add_zero]
  rw [hsum, integral_add hu.integrable_sq hv.integrable_sq] at hvar
  linarith

private theorem noise_families_indep [IsProbabilityMeasure P] (hξ : IsWhiteNoise ν ξ P)
    {I J : Type*} (u : I → T → ℝ) (v : J → T → ℝ)
    (hu : ∀ i, MemLp (u i) 2 ν) (hv : ∀ j, MemLp (v j) 2 ν)
    (huv : ∀ i j, ∀ᵐ z ∂ν, u i z * v j z = 0) :
    IndepFun (fun ω i => ξ (u i) ω) (fun ω j => ξ (v j) ω) P := by
  have hG : IsGaussianProcess (Sum.elim (fun i => ξ (u i)) (fun j => ξ (v j))) P := by
    have H := noise_gaussian hξ (Sum.elim u v) (by intro j; cases j with | inl i => exact hu i | inr i => exact hv i)
    convert H using 1
    funext j
    cases j <;> rfl
  exact hG.indepFun_of_covariance_eq_zero
    (fun i => (hξ.hasLaw _ (hu i)).aemeasurable) (fun j => (hξ.hasLaw _ (hv j)).aemeasurable)
    (fun i j => noise_orthogonal hξ (hu i) (hv j) (huv i j))

private theorem indep_adjoin {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXYZ : IndepFun X (fun ω => (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P) :
    IndepFun (fun ω => (X ω, Y ω)) Z P := by
  have hfull := hXYZ.map_prod_eq_prod_map_map hX (hY.prodMk hZ)
  rw [hYZ.map_prod_eq_prod_map_map hY hZ] at hfull
  have hAssoc := (measurePreserving_prodAssoc (P.map X) (P.map Y) (P.map Z)).symm.map_eq
  have hfull' : P.map (fun ω => ((X ω, Y ω), Z ω)) = ((P.map X).prod (P.map Y)).prod (P.map Z) := by
    rw [show (fun ω => ((X ω, Y ω), Z ω)) =
      (MeasurableEquiv.prodAssoc.symm : A × B × C ≃ᵐ (A × B) × C) ∘
        (fun ω => (X ω, Y ω, Z ω)) from rfl]
    rw [← AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable
      (hX.prodMk (hY.prodMk hZ)), hfull]
    exact hAssoc
  have hXY := (hXYZ.comp measurable_id measurable_fst).map_prod_eq_prod_map_map
    hX (measurable_fst.comp_aemeasurable (hY.prodMk hZ))
  exact (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY) hZ).2 (hfull'.trans (by
    simp only [Function.comp_def] at hXY
    rw [hXY]))

section Lattice

variable {η : (ℝ × Site → ℝ) → Ω → ℝ}

private noncomputable def intervalTest (s t : ℝ) (x : Site) : ℝ × Site → ℝ :=
  (Ioc s t ×ˢ {x}).indicator 1

private theorem intervalTest_memLp {s t : ℝ} (hs : 0 ≤ s) (x : Site) :
    MemLp (intervalTest s t x) 2 latticeNoiseIntensity := by
  unfold intervalTest
  refine memLp_indicator_const 2 (measurableSet_Ioc.prod (measurableSet_singleton x)) 1 (Or.inr ?_)
  rw [DynExist.nu_box hs]
  exact ENNReal.ofReal_ne_top

/-- The white-noise increments on \( (s,t] \) are independent of the initial field
and any family of noise coordinates through time \(s\). -/
public theorem future_increments_indep [IsProbabilityMeasure P]
    {m g : ℝ} {μ : Measure Field} {φ : ℝ → Ω → Field}
    (hφ : IsLangevinSolution m g μ η φ P) {s t : ℝ≥0} (hst : s ≤ t)
    {I : Type*} [Countable I] (r : I → ℝ≥0) (hrs : ∀ i, r i ≤ s) (j : I → Site) :
    IndepFun (fun ω => (φ 0 ω, fun i => η (timeSiteIndicator (r i) (j i)) ω))
      (fun ω x => η (timeSiteIndicator t x) ω - η (timeSiteIndicator s x) ω) P := by
  let A (i : I) := timeSiteIndicator (r i) (j i)
  let B (x : Site) := intervalTest s t x
  have hA (i : I) : MemLp (A i) 2 latticeNoiseIntensity := DynExist.memLp_timeSiteIndicator _ _
  have hB (x : Site) : MemLp (B x) 2 latticeNoiseIntensity := intervalTest_memLp s.2 x
  have hd (i : I) (x : Site) (z : ℝ × Site) : A i z * B x z = 0 := by
    by_cases hz : z ∈ Ioc (s : ℝ) t ×ˢ {x}
    · have hnot : z ∉ Icc (0 : ℝ) (r i : ℝ) ×ˢ {j i} := by
        intro hp
        exact (not_lt_of_ge (hp.1.2.trans (NNReal.coe_le_coe.mpr (hrs i)))) hz.1.1
      simp only [A, timeSiteIndicator, indicator_of_notMem hnot, zero_mul]
    · simp only [B, intervalTest, indicator_of_notMem hz, mul_zero]
  have hi := noise_families_indep hφ.noise A B hA hB
    (fun p y => ae_of_all latticeNoiseIntensity (hd p y))
  let U (a : NoiseTest latticeNoiseIntensity → ℝ) := fun i => a ⟨A i, hA i⟩
  let V (a : NoiseTest latticeNoiseIntensity → ℝ) := fun x => a ⟨B x, hB x⟩
  have hmU : Measurable U := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmV : Measurable V := measurable_pi_iff.mpr fun x => measurable_pi_apply _
  have hi0 : IndepFun (φ 0) (fun ω => (fun i => η (A i) ω, fun x => η (B x) ω)) P :=
    hφ.indep.comp measurable_id (hmU.prodMk hmV)
  have hN : AEMeasurable (fun ω i => η (A i) ω) P :=
    AEMeasurable.of_eval fun i => (hφ.noise.hasLaw _ (hA i)).aemeasurable
  have hV : AEMeasurable (fun ω x => η (B x) ω) P :=
    AEMeasurable.of_eval fun x => (hφ.noise.hasLaw _ (hB x)).aemeasurable
  refine (indep_adjoin hφ.initial_law.aemeasurable hN hV hi0 hi).congr (by rfl) ?_
  have hlin (x : Site) := hφ.noise.linear 1 _ _ (DynExist.memLp_timeSiteIndicator s x) (hB x)
  have hl (x : Site) : ∀ᵐ ω ∂P, η (B x) ω =
      η (timeSiteIndicator t x) ω - η (timeSiteIndicator s x) ω := by
    have H := hlin x
    have he : timeSiteIndicator t x = (1 : ℝ) • timeSiteIndicator s x + B x :=
      DynExist.timeSiteIndicator_sub s.2 (NNReal.coe_le_coe.mpr hst) x
    rw [← he] at H
    filter_upwards [H] with ω hw
    linarith
  filter_upwards [ae_all_iff.2 hl] with ω hω
  exact funext hω

/-- Simultaneous noise increments at distinct sites are independent. -/
public theorem site_increments_indep [IsProbabilityMeasure P]
    (hη : IsWhiteNoise latticeNoiseIntensity η P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x y : Site} (hxy : x ≠ y) :
    IndepFun (fun ω => η (timeSiteIndicator t x) ω - η (timeSiteIndicator s x) ω)
      (fun ω => η (timeSiteIndicator t y) ω - η (timeSiteIndicator s y) ω) P := by
  have hd (z : ℝ × Site) : intervalTest s t x z * intervalTest s t y z = 0 := by
    by_cases hz : z ∈ Ioc s t ×ˢ {x}
    · have hnot : z ∉ Ioc s t ×ˢ {y} := fun ha => hxy (hz.2.symm.trans ha.2)
      simp only [intervalTest, indicator_of_notMem hnot, mul_zero]
    · simp only [intervalTest, indicator_of_notMem hz, zero_mul]
  have hi := noise_families_indep hη (fun _ : Unit => intervalTest s t x)
    (fun _ : Unit => intervalTest s t y) (fun _ => intervalTest_memLp hs x)
    (fun _ => intervalTest_memLp hs y) (fun _ _ => ae_of_all latticeNoiseIntensity hd)
  have he (z : Site) : η (intervalTest s t z) =ᵐ[P]
      fun ω => η (timeSiteIndicator t z) ω - η (timeSiteIndicator s z) ω := by
    have H := hη.linear 1 _ _ (DynExist.memLp_timeSiteIndicator s z) (intervalTest_memLp (t := t) hs z)
    have h := DynExist.timeSiteIndicator_sub hs hst z
    change timeSiteIndicator t z = 1 • timeSiteIndicator s z + intervalTest s t z at h
    rw [← h] at H
    filter_upwards [H] with ω hω
    linarith
  exact (hi.comp (measurable_pi_apply ()) (measurable_pi_apply ())).congr (he x) (he y)

end Lattice
end Phi44.Proofs.Generator
