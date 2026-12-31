module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Proofs.S1011.Cov.GaussianNoise

/-! Second-moment recursions for the finite-torus laws in paper lines 3063–3070. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix ENNReal

private theorem memLp_two_of_moment {X : Type*} {μ : Measure (X → ℝ)}
    (x : X) (C : ℝ) (h : (∫⁻ φ, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal C) :
    MemLp (fun φ => φ x) 2 μ := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
  · exact h.trans_lt ENNReal.ofReal_lt_top
  · exact (measurable_pi_apply x).aestronglyMeasurable

/-- At each site the sub-Gaussian bound yields an actual (L^2) moment. -/
public theorem covariance_subGaussian_L2 {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ}
    (h : SubGaussianMoments b Q M C mass g M) :
    (∀ m ≤ M, ∀ x : TorusSite (levelSide Q b M m),
      MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g m)) ∧
    ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g) := by
  obtain ⟨hlevel, hspin⟩ := h 2 le_rfl
  exact ⟨fun m hm x => memLp_two_of_moment x _ (hlevel m hm x),
    fun x => memLp_two_of_moment x _ (hspin x)⟩

/-- The first observation applies the smoothing matrix and adds the first noise covariance. -/
public theorem covariance_level_zero_moments (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (hI : ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g)) :
    let B := smoothing (levelSide Q b M 0)
    covariance_secondMoments (levelLaw b Q M mass g 0) =
      B * covariance_secondMoments (spinLaw b Q M mass g) * Bᵀ + (64 : ℝ)⁻¹ • B := by
  let N := levelSide Q b M 0
  have hc := h b Q M mass g hg
  let : IsProbabilityMeasure (spinLaw b Q M mass g) := hc.1.isProbabilityMeasure
  let : IsProbabilityMeasure (noiseLaw N) := by unfold noiseLaw; infer_instance
  obtain ⟨hν, hm, hS⟩ := covariance_first_noise N
  dsimp only
  rw [hc.2.2.2.1, firstObservationLaw_levelSide b Q M mass g hc.1,
    covariance_transition_moments hI hν hm, hS]

/-- At a later level the block average propagates the previous second moments
and the standard noise adds the identity matrix. -/
public theorem covariance_level_succ_moments (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) {m : ℕ} (hm : m + 1 ≤ M)
    (hI : ∀ x : TorusSite (levelSide Q b M m), MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g m)) :
    let N := levelSide Q b M (m + 1)
    let A := blockAvg b N
    let e := siteCast (levelSide_succ Q b M m hm).symm
    covariance_secondMoments (levelLaw b Q M mass g (m + 1)) =
      A * (covariance_secondMoments (levelLaw b Q M mass g m)).submatrix e e * Aᵀ + 1 := by
  intro N A e
  have hc := h b Q M mass g hg
  let μ := levelLaw b Q M mass g m
  let E (φ : TorusField (levelSide Q b M m)) : TorusField (b * N) := φ ∘ e
  have he : Measurable E := Measurable.of_eval fun x => measurable_pi_apply (e x)
  let : IsProbabilityMeasure μ := (hc.2.1.1 m (by omega)).isProbabilityMeasure
  obtain ⟨hν, hz, hS⟩ := covariance_standard_noise (X := TorusSite N)
  have hi (x : TorusSite (b * N)) : MemLp (fun φ => φ x) 2 (μ.map E) :=
    (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable he.aemeasurable).mpr (hI (e x))
  have hcast : covariance_secondMoments (μ.map E) = (covariance_secondMoments μ).submatrix e e := by
    ext x y
    have hg' : Measurable (fun φ : TorusField (b * N) => φ x * φ y) :=
      (measurable_pi_apply x).mul (measurable_pi_apply y)
    change (∫ φ, φ x * φ y ∂μ.map E) = ∫ φ, φ (e x) * φ (e y) ∂μ
    exact integral_map he.aemeasurable hg'.aestronglyMeasurable
  rw [hc.2.2.2.2 m hm]
  change covariance_secondMoments (((μ.map E).prod (stdGaussianField (TorusSite N))).map
    (fun p => A *ᵥ p.1 + p.2)) = _
  rw [covariance_transition_moments hi hν hz, hcast, hS]

end Phi44.Proofs
