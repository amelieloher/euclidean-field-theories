module

public import Phi44.Proofs.P1.OU.SlowHeatGenerator
public import Phi44.Proofs.P1.OU.SampledBracket

/-!
# Smooth representatives for the slow bracket

The spatial derivatives of the smooth response observables represent
the weak gradient used in Step 3, at every fixed time on a heat piece.
-/

open Filter MeasureTheory Set
open scoped ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At fixed time, the smooth path bracket is almost everywhere the
scaled weak gradient bracket from the response families. -/
public theorem ou_smooth_heat_bracket_ae
    (μ : Measure (TorusField L)) (R : ℝ)
    (K : ℕ) (t : ℕ → ℝ) (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F Z : TorusSite L → TorusField L → ℂ)
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hGrad : ∀ j x, partialAt (F j) x =ᵐ[μ] fun z =>
      G j z x / (responseCoeff μ (wave j) (Z j) : ℂ))
    (k : ℕ) (s : ℝ) :
    let a := fun i => ouHeatPiece t K (d i) (fun j => c j i) k s
    let W := ouScaledSlowGrad μ a R Z G
    let f := ouTorusHeatObservable Finset.univ K t d c F k
    (fun z => R ^ 2 * ∑ x, (partialAt (fun y => f (s, y)) x z).re ^ 2) =ᵐ[μ]
      fun z => ∑ x, (W z x).re ^ 2 := by
  intro a W f
  have he : ∀ᵐ z ∂μ, ∀ j x, partialAt (F j) x z =
      G j z x / (responseCoeff μ (wave j) (Z j) : ℂ) :=
    eventually_all.mpr fun j => eventually_all.mpr (hGrad j)
  filter_upwards [he] with z hz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp := ou_torus_heat_partial_sum Finset.univ K t d c F
    (fun j _ => (hF j).differentiable (by simp)) k s x z
  change partialAt (fun y => f (s, y)) x z =
    ∑ j, a j * partialAt (F j) x z at hp
  rw [hp]
  simp only [W, ouScaledSlowGrad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_pow, hz]

/-- The normalized response gradients give the component envelope
required by the finite-torus Itô characteristic estimate. -/
public theorem ou_smooth_heat_bracket_envelope
    (μ : Measure (TorusField L))
    (K : ℕ) (t : ℕ → ℝ) (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F Z : TorusSite L → TorusField L → ℂ)
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hG : ∀ j x, MemLp (fun z => G j z x) 2 μ)
    (hGrad : ∀ j x, partialAt (F j) x =ᵐ[μ] fun z =>
      G j z x / (responseCoeff μ (wave j) (Z j) : ℂ))
    (k : ℕ) :
    let f := ouTorusHeatObservable Finset.univ K t d c F k
    let ν := μ.map (WithLp.toLp 2)
    ∃ B : TorusRev.TorusE L → ℝ, Integrable B ν ∧
      ∀ u ∈ Icc (t k) (t (k + 1)), ∀ᵐ x ∂ν,
        ‖ouItoNoiseVector ouTorusItoNoise (ouRealTorusObservable f) (u, x)‖ ^ 2 ≤ B x := by
  intro f ν
  let V := fun j z x => G j z x / (responseCoeff μ (wave j) (Z j) : ℂ)
  let a := fun j => ouHeatPiece t K (d j) (fun l => c l j) k
  have hf := ou_torus_heat_observable_smooth Finset.univ K t d c F (fun j _ => hF j) k
  apply ou_torus_noise_vector_envelope f (hf.differentiable (by simp)) Finset.univ a
    (fun j _ => (ou_heat_piece_smooth t K (d j) (fun l => c l j) k).continuous.continuousOn) V
  · intro j _ x
    simpa only [V, div_eq_mul_inv] using (hG j x).mul_const _
  · intro u _ x
    have hh := eventually_all.mpr (fun j => hGrad j x)
    filter_upwards [hh] with z hz
    rw [ou_torus_heat_partial_sum Finset.univ K t d c F
      (fun j _ => (hF j).differentiable (by simp))]
    exact Finset.sum_congr rfl fun j _ => congrArg (a j u * ·) (hz j)

end Phi44.Proofs
