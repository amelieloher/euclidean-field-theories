module

public import SigmaModel.Proofs.Exp.Invariant.FactorRotation
public import SigmaModel.Proofs.Exp.Invariant.MeasurableFactors
public import SigmaModel.Proofs.Exp.Invariant.Empty

/-!
# WeightInvariant (paper L1481–L1486, L1749–L1750)

The measurability and invariance hold for the totalized sums and integrals on the extension,
including all selections. The short-graph masks restrict the incoming smooth errors to their
continuous domain. The sphere and Gaussian measures are invariant under simultaneous rotation.
-/

public section

open MeasureTheory

namespace SigmaModel.ExpInvariant

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
variable (B : Finset G') (C : Finset (StepLabel G G'))

local notation "m" => StepOn.patternOf C
local notation "VSpace" => Config G' n
local notation "EtaSpace" => Config (X.fixed B m) n
local notation "NoiseSpace" => (X.free B m × Fin n → ℝ)

private noncomputable def sampledProduct (A : G' → Option Lattice) :
    (VSpace × EtaSpace) × NoiseSpace → 𝕜 :=
  fun p => X.integrand B C p.1.1 A (X.sample B m p.1.1 p.1.2 p.2)

private theorem measurable_sampledProduct (hn : 0 < n) {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (hu : 0 < X.u)
    (A : G' → Option Lattice) : Measurable (sampledProduct X B C A) := by
  let e : Sph n := ⟨EuclideanSpace.basisFun (ι := Fin n) ℝ ⟨0,hn⟩, by simp⟩
  let p₀ : (VSpace × EtaSpace) × NoiseSpace := ((fun _ => e, fun _ => e), 0)
  have hV : Measurable (fun p : (VSpace × EtaSpace) × NoiseSpace => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hη : Measurable (fun p : (VSpace × EtaSpace) × NoiseSpace => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hZ : Measurable (fun p : (VSpace × EtaSpace) × NoiseSpace => p.2) := measurable_snd
  exact measurable_integrand X B hf hk hu hV (measurable_sample X B m hV hη hZ) p₀ C A

private noncomputable def sampleIntegral (A : G' → Option Lattice)
    (p : VSpace × EtaSpace) : 𝕜 :=
  ∫ Z, sampledProduct X B C A (p,Z) ∂X.noise n B m

private theorem measurable_sampleIntegral (hn : 0 < n) {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (hu : 0 < X.u)
    (A : G' → Option Lattice) : Measurable (sampleIntegral X B C A) := by
  have := probability_noise X B m
  exact (StronglyMeasurable.integral_prod_right' (ν := X.noise n B m)
    (measurable_sampledProduct X B C hn hf hk hu A).stronglyMeasurable).measurable

theorem measurable_weightIn (hn : 0 < n) {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (hu : 0 < X.u) :
    Measurable (X.weightIn B C) := by
  classical
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif (X.fixed B m) n) := by
    unfold productUnif
    infer_instance
  unfold StepOn.weightIn
  apply Measurable.ite (measurable_goodOutput X C) _ measurable_const
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact ((measurable_sampleIntegral X B C hn hf hk hu
    (X.choice B m σ)).stronglyMeasurable.integral_prod_right'
      (ν := productUnif (X.fixed B m) n)).measurable

private theorem sampleIntegral_rot (hn : 0 < n) {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (hu : 0 < X.u)
    (h : Amb n ≃ₗᵢ[ℝ] Amb n) (A : G' → Option Lattice) (V : VSpace)
    (η : EtaSpace) :
    sampleIntegral X B C A (rotConfig h V, rotConfig h η) =
      sampleIntegral X B C A (V, η) := by
  have hm := measurable_sampledProduct X B C hn hf hk hu A
  have hm' : Measurable (fun Z : NoiseSpace =>
        sampledProduct X B C A ((rotConfig h V, rotConfig h η), Z)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hi := integral_map (μ := X.noise n B m) (measurable_rotateNoise X B m h).aemeasurable
    (f := fun Z => sampledProduct X B C A ((rotConfig h V, rotConfig h η), Z))
    hm'.aestronglyMeasurable
  rw [noise_rotate_map] at hi
  unfold sampleIntegral
  rw [hi]
  apply integral_congr_ae
  filter_upwards [] with Z
  simp only [sampledProduct, sample_rot, integrand_rot h X hf hk]

theorem weightIn_rot (hn : 0 < n) {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (hu : 0 < X.u)
    (h : Amb n ≃ₗᵢ[ℝ] Amb n) (V : VSpace) :
    X.weightIn B C (rotConfig h V) = X.weightIn B C V := by
  classical
  unfold StepOn.weightIn
  rw [goodOutput_rot]
  by_cases hg : X.GoodOutput C V
  · rw [ite_eq_left hg, ite_eq_left hg]
    apply Finset.sum_congr rfl
    intro σ _
    let A := X.choice B m σ
    change (∫ η, sampleIntegral X B C A (rotConfig h V, η)
      ∂productUnif (X.fixed B m) n) =
      ∫ η, sampleIntegral X B C A (V, η) ∂productUnif (X.fixed B m) n
    have hm := measurable_sampleIntegral X B C hn hf hk hu A
    have hsec : Measurable (fun η : EtaSpace => sampleIntegral X B C A (rotConfig h V, η)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have hp := rotConfig_measure (I := X.fixed B m) h
    have hi := integral_map (μ := productUnif (X.fixed B m) n) hp.measurable.aemeasurable
      (f := fun η => sampleIntegral X B C A (rotConfig h V, η)) hsec.aestronglyMeasurable
    rw [hp.map_eq] at hi
    rw [hi]
    exact integral_congr_ae (ae_of_all _ fun η => sampleIntegral_rot X B C hn hf hk hu h A V η)
  · rw [ite_eq_right hg, ite_eq_right hg]

end SigmaModel.ExpInvariant

namespace SigmaModel

private theorem weightInvariant_core : WeightInvariant.Stmt := by
  intro n Cl hn _
  have hn' : 0 < n := by omega
  unfold ForDiskSteps Uniformly
  refine ⟨0, 1, 1, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, ?_⟩⟩⟩
  intro P _
  refine ⟨2, ?_⟩
  intro H hH k _ X₀ hX
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn₂) (Real.log_nonneg hL₁)) (by positivity)
  have hstep : 1 < stepH n L H k := by
    unfold stepH
    nlinarith [mul_nonneg hγ (by positivity : (0 : ℝ) ≤ k)]
  have hu : 0 < X₀.u := by
    rw [hX.scaleU.1]
    unfold stepU stepP
    exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hstep) P)
      (Real.sqrt_pos_of_pos (by linarith))
  intro 𝕜 _ G G' _ _ X r δ κ hData hR C
  have huX : 0 < X.u := hData ▸ hu
  refine ⟨ExpInvariant.measurable_weightIn X _ C hn' hR.smooth hR.cover huX, ?_, ?_⟩
  · exact ExpInvariant.weightIn_rot X _ C hn' hR.smooth hR.cover huX
  · exact ExpInvariant.empty_weight X hn'

theorem WeightInvariant.proof : WeightInvariant.Stmt := weightInvariant_core

end SigmaModel
