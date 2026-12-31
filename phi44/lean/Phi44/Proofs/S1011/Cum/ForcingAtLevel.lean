module

public import Phi44.Proofs.S1011.Cum.LinkForcing
public import Phi44.Proofs.S1011.Cum.MixturePath
import Mathlib.Tactic.Ring

/-!
# Applying the chain estimates to the forcing

The inserted energies in Lemma 11.7, paper lines 3718–3722, are the
two differences at the matched level and their affine combination.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {b N i : ℕ} [NeZero b] [NeZero N] {a : AdmConstants} {ε : ℝ}

/-- The posterior forcing bound after applying the second- and
third-cumulant estimates of Lemma 11.1 at one matched level. -/
theorem forcing_from_chain_estimates
    (μ η μref : Measure (TorusField N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (A B V F : TorusField (b * N) → ℝ)
    (hAs : ContDiff ℝ ∞ A) (hBs : ContDiff ℝ ∞ B) (hVs : ContDiff ℝ ∞ V)
    (hA : IsMixture a b i (b * N) ε A) (hB : IsMixture a b i (b * N) ε B)
    (hV : IsMixture a b i (b * N) ε V)
    (hAe : ∀ x, A (-x) = A x) (hBe : ∀ x, B (-x) = B x) (hVe : ∀ x, V (-x) = V x)
    (hF : HasExpGrowth F)
    (hH : HasExpGrowth (fun x => A x - B x)) (hG : HasExpGrowth (fun x => B x - V x))
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ U, IsMixture a b i (b * N) ε U → ∀ z, HessianGE c (conditionalPotential b U z))
    {ρ D E M K Q R T q Θ : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hHD₁ : DerivBound ρ 1 (fun x => A x - B x) D)
    (hHD₂ : DerivBound ρ 2 (fun x => A x - B x) D)
    (hGD₁ : DerivBound ρ 1 (fun x => B x - V x) E)
    (hGD₂ : DerivBound ρ 2 (fun x => B x - V x) E)
    (hμ : ∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂μ) ≤ ENNReal.ofReal M)
    (hη : ∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂η) ≤ ENNReal.ofReal M)
    (hstar : ∀ U, IsMixture a b i (b * N) ε U → (∀ x, U (-x) = U x) →
      ∃ f, IsStarBound (fun z => covariance F (fun x => B x - V x) (conditionalLaw b U z)) f ∧
        starSum f ≤ K * E)
    (hcum : ∀ U, IsMixture a b i (b * N) ε U → (∀ x, U (-x) = U x) →
      ∀ P : TorusField (b * N) → ℝ, Differentiable ℝ P → Differentiable ℝ (fderiv ℝ P) →
        DerivBound ρ 1 P (E + D) → DerivBound ρ 2 P (E + D) →
        (∫⁻ z, ENNReal.ofReal |jointCumulant
          (conditionalLaw b U z) ![F, fun x => A x - B x, P]| ∂μ) ≤ ENNReal.ofReal (K * D * (E + D)))
    (hrough : ∀ (U : TorusField N → ℝ) f, IsStarBound U f → starSum f ≤ K * E →
      Integrable U μ ∧ Integrable U η ∧ |(∫ z, U z ∂μ) - ∫ z, U z ∂η| ≤ Q)
    (hCovI : Integrable (fun z => covariance F (fun x => A x - B x) (conditionalLaw b V z)) μ)
    (hCompare : |(∫ z, covariance F (fun x => A x - B x) (conditionalLaw b V z) ∂μ) -
      ∫ z, covariance F (fun x => A x - B x) (conditionalLaw b V z) ∂μref| ≤ R)
    (hRef : |(∫ z, covariance F (fun x => A x - B x) (conditionalLaw b V z) ∂μref) - 6 * q * Θ| ≤ T) :
    let R₁ := fun z => condExp b A F z - condExp b B F z
    let R₂ := fun z => condExp b B F z - condExp b V F z
    let S := (∫ z, R₁ z ∂μ) + ((∫ z, R₂ z ∂μ) - ∫ z, R₂ z ∂η)
    Integrable R₁ μ ∧ Integrable R₂ μ ∧ Integrable R₂ η ∧
      |S + 6 * q * Θ| ≤ K * D * (E + D) + Q + R + T := by
  let G := fun x => B x - V x
  let H := fun x => A x - B x
  have hB' : (fun x => V x + G x) = B := by funext x; dsimp only [G]; ring
  have hA' : (fun x => B x + H x) = A := by funext x; dsimp only [H]; ring
  have hGs : ContDiff ℝ ∞ G := hBs.sub hVs
  have hHs : ContDiff ℝ ∞ H := hAs.sub hBs
  have hP (s : ℝ) :
      (fun x => B x + s * H x - V x) = fun x => G x + s * H x := by
    funext x
    dsimp only [G]
    ring
  have hGH (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : HasExpGrowth (fun x => B x + s * H x - V x) := by
    obtain ⟨hGc, U, u, hU⟩ := hG
    obtain ⟨hHc, W, w, hW⟩ := hH
    have hu : 0 ≤ U := by simpa using (abs_nonneg (G 0)).trans (hU 0)
    have hw : 0 ≤ W := by simpa using (abs_nonneg (H 0)).trans (hW 0)
    rw [hP]
    refine ⟨hGc.add (continuous_const.mul hHc), U + |s| * W, max u w, fun x => ?_⟩
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    have hg := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left u w) (norm_nonneg x))) hu
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right u w) (norm_nonneg x))) hw
    exact add_le_add ((hU x).trans hg) (mul_le_mul_of_nonneg_left ((hW x).trans hh) (abs_nonneg _))
  have hco' (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (z : TorusField N) :
      HessianGE c (conditionalPotential b (fun x => V x + u * (B x + s * H x - V x)) z) :=
    hco _ (forcing_mixture_path hA hB hV hAe hBe hVe hs hu).1 z
  have hstar' (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
      ∃ f, IsStarBound (fun z => covariance F G (conditionalLaw b (fun x => V x + u * G x) z)) f ∧
        starSum f ≤ K * E := by
    have hm := forcing_mixture_path hA hB hV hAe hBe hVe
      (s := 0) ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2⟩
    dsimp only at hm
    simp only [zero_mul, add_zero] at hm
    exact hstar _ hm.1 hm.2
  have htriple (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
      (∫⁻ z, ENNReal.ofReal |jointCumulant
        (conditionalLaw b (fun x => V x + u * (B x + s * H x - V x)) z)
        ![F,H,fun x => B x + s * H x - V x]| ∂μ) ≤ ENNReal.ofReal (K * D * (E + D)) := by
    obtain ⟨hm, hv⟩ := forcing_mixture_path hA hB hV hAe hBe hVe hs ⟨hu.1.le, hu.2⟩
    let P := fun x => B x + s * H x - V x
    have hPs : ContDiff ℝ ∞ P := (hBs.add (contDiff_const.mul hHs)).sub hVs
    have hPd : ContDiff ℝ 1 (fderiv ℝ P) := hPs.fderiv_right (by simp)
    refine hcum _ hm hv P (hPs.differentiable (by simp))
      (hPd.differentiable one_ne_zero) ?_ ?_
    · change DerivBound ρ 1 (fun x => B x + s * H x - V x) (E + D)
      rw [hP]
      exact forcing_mixture_derivBound (hGs.of_le (by simp)) (hHs.of_le (by simp)) hGD₁ hHD₁ hs
    · change DerivBound ρ 2 (fun x => B x + s * H x - V x) (E + D)
      rw [hP]
      exact forcing_mixture_derivBound (hGs.of_le (by simp)) (hHs.of_le (by simp)) hGD₂ hHD₂ hs
  obtain ⟨hi₁, hi₂, hi₂', hres⟩ := conditional_forcing_bound μ η μref hBs hVs hHs hGs hH hG hF hB'
    hGH hc hco' (E₁ := K * D * (E + D)) hM (by positivity) hμ hη htriple hstar' hrough hCovI hCompare hRef
  rw [hA'] at hi₁ hres
  exact ⟨hi₁, hi₂, hi₂', hres⟩

end Phi44.Proofs.Cum
