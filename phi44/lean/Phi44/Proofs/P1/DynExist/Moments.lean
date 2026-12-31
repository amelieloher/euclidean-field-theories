module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.P1.Gibbs
public import Phi44.Proofs.P1.DynExist.TorusInvariance
import Phi44.Proofs.Foundations.S7.Bg.Posterior

/-!
# Uniform moments of the Gibbs measures of the tuned tori

If the laws of the tori converge locally with all moments, the even moments of one spin of the Gibbs measure of the torus are
bounded uniformly in the torus (for large `M`) and in the site (translation invariance).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

/-- The Gibbs measure of the torus is a probability measure when `g > 0`. -/
theorem isProbabilityMeasure_torusGibbs (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g) :
    IsProbabilityMeasure (torusGibbs L mass g) :=
  isProbabilityMeasure_tilted (firstObservationPosterior L mass g hg).1

private theorem measurable_periodize (N : ℕ) [NeZero N] : Measurable (periodize N) := by
  unfold periodize
  fun_prop

/-- Uniform bound on the even moments of one spin: under the convergence with moments, for each `k` there is `C` such that for
large `M` and every site `z` of the torus of depth `M`, `∫ φ(z)^(2k) dGibbs ≤ C`. -/
theorem gibbs_moment_bound (L : ℕ → ℕ) [∀ M, NeZero (L M)] (mass : ℕ → ℝ) (g : ℝ) {μ : Measure Field}
    (hconv : ConvergesLocallyWithMoments (fun M => torusLaw (L M) (torusGibbs (L M) (mass M) g)) μ) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ M in atTop, ∀ z : TorusSite (L M),
      Integrable (fun φ : TorusField (L M) => φ z ^ (2 * k)) (torusGibbs (L M) (mass M) g) ∧
      ∫ φ, φ z ^ (2 * k) ∂torusGibbs (L M) (mass M) g ≤ C := by
  classical
  set s : Finset Site := {0} with hs
  have h0 : (0 : Site) ∈ s := by simp [hs]
  let F : (s → ℝ) → ℝ := fun z => z ⟨0, h0⟩ ^ (2 * k)
  have hF : Continuous F := by fun_prop
  have hP : PolyBounded F := by
    refine ⟨1, 2 * k, fun z => ?_⟩
    simp only [F, one_mul, abs_pow]
    have h1 : |z ⟨0, h0⟩| ≤ 1 + ∑ i, |z i| := by
      have : |z ⟨0, h0⟩| ≤ ∑ i, |z i| :=
        Finset.single_le_sum (f := fun i => |z i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
      linarith
    calc |z ⟨0, h0⟩| ^ (2 * k) ≤ (1 + ∑ i, |z i|) ^ (2 * k) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
      _ = _ := rfl
  obtain ⟨_, hint, htend⟩ := hconv s F hF hP
  set limit := ∫ φ, F (restrictTo s φ) ∂μ
  refine ⟨limit + 1, ?_⟩
  have hbd : ∀ᶠ M in atTop, ∫ φ, F (restrictTo s φ) ∂torusLaw (L M) (torusGibbs (L M) (mass M) g) ≤ limit + 1 :=
    htend.eventually (eventually_le_nhds (lt_add_one limit))
  filter_upwards [hint, hbd] with M hiM hbM z
  have hmeas : Measurable fun φ : Field => F (restrictTo s φ) := by
    simp only [F, restrictTo]
    fun_prop
  have hco : ∀ ψ : TorusField (L M), F (restrictTo s (periodize (L M) ψ)) = ψ 0 ^ (2 * k) := by
    intro ψ
    simp only [F, restrictTo, periodize]
    congr 2
    funext j
    simp
  unfold torusLaw at hiM hbM
  have hi0 : Integrable (fun ψ : TorusField (L M) => ψ 0 ^ (2 * k)) (torusGibbs (L M) (mass M) g) := by
    have := (integrable_map_measure hmeas.aestronglyMeasurable (measurable_periodize (L M)).aemeasurable).mp hiM
    simpa only [Function.comp_def, hco] using this
  have hb0 : ∫ ψ, ψ 0 ^ (2 * k) ∂torusGibbs (L M) (mass M) g ≤ limit + 1 := by
    rw [integral_map (measurable_periodize (L M)).aemeasurable hmeas.aestronglyMeasurable] at hbM
    simpa only [hco] using hbM
  -- transport to the site `z`
  have hnn : ∀ x : ℝ, 0 ≤ x ^ (2 * k) := fun x => by rw [pow_mul]; positivity
  have hmh : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (2 * k)) := by fun_prop
  have hlin := lintegral_torusGibbs_shift (L M) (mass M) g z hmh
  have hlin0 : ∫⁻ ψ, ENNReal.ofReal (ψ 0 ^ (2 * k)) ∂torusGibbs (L M) (mass M) g =
      ENNReal.ofReal (∫ ψ, ψ 0 ^ (2 * k) ∂torusGibbs (L M) (mass M) g) :=
    (ofReal_integral_eq_lintegral_ofReal hi0 (Filter.Eventually.of_forall fun ψ => hnn _)).symm
  have hmz : Measurable fun ψ : TorusField (L M) => ψ z ^ (2 * k) := by fun_prop
  have hiz : Integrable (fun ψ : TorusField (L M) => ψ z ^ (2 * k)) (torusGibbs (L M) (mass M) g) := by
    refine ⟨hmz.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ψ => hnn _), hlin, hlin0]
    exact ENNReal.ofReal_lt_top
  refine ⟨hiz, ?_⟩
  have : ENNReal.ofReal (∫ ψ, ψ z ^ (2 * k) ∂torusGibbs (L M) (mass M) g) =
      ENNReal.ofReal (∫ ψ, ψ 0 ^ (2 * k) ∂torusGibbs (L M) (mass M) g) := by
    rw [ofReal_integral_eq_lintegral_ofReal hiz (Filter.Eventually.of_forall fun ψ => hnn _), hlin, hlin0]
  have hnz : 0 ≤ ∫ ψ, ψ 0 ^ (2 * k) ∂torusGibbs (L M) (mass M) g := integral_nonneg fun ψ => hnn _
  have hnz' : 0 ≤ ∫ ψ, ψ z ^ (2 * k) ∂torusGibbs (L M) (mass M) g := integral_nonneg fun ψ => hnn _
  rw [ENNReal.ofReal_eq_ofReal_iff hnz' hnz] at this
  rw [this]
  exact hb0

end Phi44.Proofs.DynExist
