module

public import SigmaModel.Proofs.Step.Orbit.HighIntegral
public import SigmaModel.Proofs.Step.Orbit.IntegrandSmooth
public import SigmaModel.Proofs.Exp.Invariant.Sample

/-! Removing the zero-noise jet from the integral and estimating the difference
by a first Gaussian moment and the exceptional tail (L1842–L1857). -/

public section

namespace SigmaModel.Orbit

open MeasureTheory MovedLongAux
open scoped Matrix

theorem integral_linear_budget {I : Type} [Fintype I] [DecidableEq I]
    (cov : Matrix I I ℝ) (f : (I → ℝ) → ℝ) (t a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Integrable f (Bg.gaussianCoords 0 cov))
    (hgood : ∀ z, ‖z‖ ≤ t → f z ≤ a + b * (1 + ‖z‖))
    (hbad : (∫ z in {z : I → ℝ | t < ‖z‖}, f z ∂Bg.gaussianCoords 0 cov) ≤ d)
    (hmom : (∫ z, 1 + ‖z‖ ∂Bg.gaussianCoords 0 cov) ≤ c) :
    (∫ z, f z ∂Bg.gaussianCoords 0 cov) ≤ a + b * c + d := by
  let μ := Bg.gaussianCoords (0 : I → ℝ) cov
  let E := {z : I → ℝ | t < ‖z‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hi : Integrable (fun z : I → ℝ => 1 + ‖z‖) μ := by
    simpa only [pow_one] using Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov 1
  have hB : Integrable (fun z : I → ℝ => a + b * (1 + ‖z‖)) μ :=
    (integrable_const _).add (hi.const_mul _)
  have hgood' : (∫ z in Eᶜ, f z ∂μ) ≤ a + b * c := by
    calc
      _ ≤ ∫ z in Eᶜ, a + b * (1 + ‖z‖) ∂μ := by
        apply setIntegral_mono_on hf.integrableOn hB.integrableOn hE.compl
        intro z hz
        exact hgood z (le_of_not_gt hz)
      _ ≤ ∫ z, a + b * (1 + ‖z‖) ∂μ :=
        setIntegral_le_integral hB (Filter.Eventually.of_forall fun _ => by positivity)
      _ = a + b * ∫ z, 1 + ‖z‖ ∂μ := by
        rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hmom hb) _
  rw [← integral_add_compl hE hf]
  linarith

theorem noise_difference_derivatives {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G]
    [AddCommGroup G'] {n r m : ℕ} (X : StepOn 𝕜 n G G')
    (x : G) (Q : Finset G) (E : Finset (EdgeOf G)) (f : Config G n → 𝕜)
    (N : ℝ) (V : Config G' n) (A : Fin m → G' → Skew n)
    {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u) (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hf : X.T.IsTermAt r X.u x Q E f N)
    (hV : ∀ Y, ContDiff ℝ r (fun z => (rotateSpins A z V Y : Amb n))) :
    let μ := X.noise n (X.regionOf x Q) ∅
    let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
    let F := fun z => X.moved x Q E f Set.univ (rotateSpins A z V) -
      X.movedIntegrand x Q E f (rotateSpins A z V) 0
    ContDiffAt ℝ r F 0 ∧
      ∀ j ≤ r, Integrable (fun Z => iteratedFDeriv ℝ j (fun t => W t Z - W t 0) 0) μ ∧
        iteratedFDeriv ℝ j F 0 =
          ∫ Z, iteratedFDeriv ℝ j (fun t => W t Z - W t 0) 0 ∂μ := by
  classical
  intro μ W F
  let : IsProbabilityMeasure (X.noise n (X.regionOf x Q) ∅) :=
    ExpInvariant.probability_noise X (X.regionOf x Q) ∅
  have hdiff := integral_derivatives X x Q E f V m A (r := r)
    (OrbitDomination.moved_domination X x Q hg hc hu hK hcap E f N hf V m A)
  have hsm (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
      ContDiffAt ℝ r (fun t => W t Z) 0 :=
    (movedIntegrand_smooth X x Q hg hc hu hK hcap E f N hf _ hV Z).contDiffAt
  refine ⟨hdiff.1.sub (hsm 0), fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have heq (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
      iteratedFDeriv ℝ j (fun t => W t Z - W t 0) 0 =
        iteratedFDeriv ℝ j (fun t => W t Z) 0 - iteratedFDeriv ℝ j (fun t => W t 0) 0 :=
    iteratedFDeriv_sub_apply ((hsm Z).of_le hj') ((hsm 0).of_le hj')
  have hi := (hdiff.2.2 j hj).1
  have hi' : Integrable (fun _ : X.free (X.regionOf x Q) ∅ × Fin n → ℝ =>
      iteratedFDeriv ℝ j (fun t => W t 0) 0) μ := by
    dsimp [μ]
    exact integrable_const _
  simp_rw [heq]
  refine ⟨hi.sub hi', ?_⟩
  have hh := iteratedFDeriv_sub_apply (hdiff.1.of_le hj') ((hsm 0).of_le hj')
  change iteratedFDeriv ℝ j F 0 = _ at hh
  rw [hh, (hdiff.2.2 j hj).2, integral_sub hi hi', integral_const]
  have hμ : μ.real Set.univ = 1 := by dsimp [μ]; exact probReal_univ
  rw [hμ, one_smul]


/-- A common polynomial envelope for the noise jet also bounds its difference from zero. -/
theorem noise_difference_envelope {D I F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup I] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : D → I → F) (x : D) (j q : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ Z, ContDiffAt ℝ j (fun t => f t Z) x)
    (hb : ∀ Z, ‖iteratedFDeriv ℝ j (fun t => f t Z) x‖ ≤ B * (1 + ‖Z‖) ^ q)
    (Z : I) :
    ‖iteratedFDeriv ℝ j (fun t => f t Z - f t 0) x‖ ≤ 2 * B * (1 + ‖Z‖) ^ q := by
  have h := iteratedFDeriv_sub_apply (hs Z) (hs 0)
  change iteratedFDeriv ℝ j (fun t => f t Z - f t 0) x = _ at h
  rw [h]
  refine (norm_sub_le _ _).trans ((add_le_add (hb Z) (hb 0)).trans ?_)
  simp only [norm_zero, add_zero, one_pow, mul_one]
  have hpow : (1 : ℝ) ≤ (1 + ‖Z‖) ^ q :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_left hpow hB]

/-- Evaluate an integrated j-linear map on the coordinate test vectors. -/
theorem integral_coordinate_norm {I F : Type*} [MeasurableSpace I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} (μ : Measure I)
    (f : I → (ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin j → ℝ) F)) :
    ‖(∫ Z, f Z ∂μ) (fun i => Pi.single i 1)‖ ≤ ∫ Z, ‖f Z‖ ∂μ := by
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hv : (∏ i : Fin j, ‖(Pi.single i (1 : ℝ) : Fin j → ℝ)‖) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin j, (1 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
          by_cases hik : k = i <;> simp [hik]
      _ = 1 := by simp
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (norm_integral_le_integral_norm _)


/-- Integrated difference bound from a common envelope and a first-moment estimate
on the Gaussian measure. -/
theorem integrated_noise_key {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G]
    [AddCommGroup G'] {n r m : ℕ} (X : StepOn 𝕜 n G G')
    (x : G) (Q : Finset G) (E : Finset (EdgeOf G)) (f : Config G n → 𝕜)
    (N : ℝ) (V : Config G' n) (A : Fin m → G' → Skew n)
    {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u) (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hf : X.T.IsTermAt r X.u x Q E f N) (hm : m ≤ r)
    (hV : ∀ Y, ContDiff ℝ r (fun z => (rotateSpins A z V Y : Amb n)))
    (q : ℕ) (B t a b c d : ℝ) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let I := X.free (X.regionOf x Q) ∅ × Fin n
    let μ := X.noise n (X.regionOf x Q) ∅
    let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
    let D := fun Z => ‖iteratedFDeriv ℝ m (fun z => W z Z - W z 0) 0‖
    let F := fun z => X.moved x Q E f Set.univ (rotateSpins A z V) - W z 0
    (∀ Z : I → ℝ, ‖iteratedFDeriv ℝ m (fun z => W z Z) 0‖ ≤ B * (1 + ‖Z‖) ^ q) →
    (∀ Z : I → ℝ, ‖Z‖ ≤ t → D Z ≤ a + b * (1 + ‖Z‖)) →
    (∀ v : (I → ℝ) → ℝ, Integrable v μ → (∀ Z, v Z ≤ 2 * B * (1 + ‖Z‖) ^ q) →
      (∫ Z in {Z : I → ℝ | t < ‖Z‖}, v Z ∂μ) ≤ d) →
    (∫ Z : I → ℝ, 1 + ‖Z‖ ∂μ) ≤ c →
    ContDiffAt ℝ r F 0 ∧
      ‖iteratedFDeriv ℝ m F 0 (fun i => Pi.single i 1)‖ ≤ a + b * c + d := by
  classical
  intro I μ W D F henv hgood htail hmoment
  have hdiff := noise_difference_derivatives X x Q E f N V A hg hc hu hK hcap hf hV
  have hs (Z : I → ℝ) : ContDiffAt ℝ m (fun z => W z Z) 0 :=
    (movedIntegrand_smooth X x Q hg hc hu hK hcap E f N hf _ hV Z).contDiffAt.of_le
      (by exact_mod_cast hm)
  have hi : Integrable D μ := (hdiff.2 m hm).1.norm
  have hBnd (Z : I → ℝ) : D Z ≤ 2 * B * (1 + ‖Z‖) ^ q :=
    noise_difference_envelope W 0 m q B hB hs henv Z
  have hbad := htail D hi hBnd
  let cov : Matrix I I ℝ := Matrix.kronecker (X.matC (X.regionOf x Q) ∅) 1
  have hint := integral_linear_budget cov D t a b c d ha hb hi hgood hbad hmoment
  refine ⟨hdiff.1, ?_⟩
  rw [(hdiff.2 m hm).2]
  exact (integral_coordinate_norm _ _).trans hint

end SigmaModel.Orbit
