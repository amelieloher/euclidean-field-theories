module

public import Phi44Eps.Proofs.S20.Square.Inputs
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Square.FibreMoments
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The covariances of the free chain

Paper `paper/phi44eps.tex`, lines 9010 and 9016–9018. The variances of `u⁰_t` in Lemma 20.9 bound `σ_t 𝒞ᵘ_{t,t}(0)`, and by the Cauchy–Schwarz inequality `σ_t σ_s 𝒞ᵘ_{t,s}(x)²`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSquare

private theorem cov_sq_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
  have h (c : ℝ) : 0 ≤ Var[Y; P] * (c * c) + 2 * cov[X, Y; P] * c + Var[X; P] := by
    have h1 := variance_nonneg (X + fun ω => c * Y ω) P
    rw [variance_add hX (hY.const_mul c), variance_const_mul, covariance_const_mul_right] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

/-- The size of the covariances of `u⁰`, from the variances in Lemma 20.9. -/
theorem cov_bounds {B : LowerBlock} {E : ℝ} (h : Bounds B E) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) (x : TorusSite B.N) :
    0 ≤ B.op (B.symCovU t t) 0 ∧ B.σ t * B.op (B.symCovU t t) 0 ≤ E ^ 2 * B.ε ∧ B.σ t * B.σ s * B.op (B.symCovU t s) x ^ 2 ≤ E ^ 4 * B.ε ^ 2 := by
  have hr := h.r_pos
  have hE : 0 < E := one_pos.trans_le h.one_le
  have hε := h.ε_pos
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam (.ofReal (B.len 0)) 0 h.ε_pos.le h.ε_le h.param
    ⟨ENNReal.ofReal_pos.2 (B.len_pos hr 0), fun h => absurd h ENNReal.ofReal_ne_top⟩
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  obtain ⟨β, -, hrep⟩ := LowerFree.exists_representation h.ε_pos h.ε_le h.param hr hch
  have hex : ∀ᵐ ω ∂P, ∃ q, B.IsFreeChain (B.path H ω) q := hrep.mono fun ω hω =>
    let ⟨q, hq, _⟩ := (freeChain B h.ε_pos h.ε_le h.param hr).1 _ hω.1; ⟨q, hq⟩
  classical
  let Q : Ω → ℝ → B.Fld := fun ω => if h : ∃ q, B.IsFreeChain (B.path H ω) q then h.choose else 0
  have hQ : ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω) := by
    filter_upwards [hex] with ω hω
    simpa only [Q, dite_eq_left hω] using hω.choose_spec
  obtain ⟨hG, -, -, hc⟩ := (freeChain B h.ε_pos h.ε_le h.param hr).2 0 Ω P φ H hch Q hQ
  have hL (r : ℝ) (hr : 0 ≤ r) (z : TorusSite B.N) : MemLp (fun ω => B.u r (Q ω r) z) 2 P := ((gaussian_u hG).hasGaussianLaw_prodMk (s := (⟨r, hr⟩, z)) (t := (⟨r, hr⟩, z))).fst.memLp_two
  have hv (r : ℝ) (hr : r ∈ Set.Icc 0 B.last) (z : TorusSite B.N) : Var[fun ω => B.u r (Q ω r) z; P] = B.op (B.symCovU r r) 0 := by
    rw [← covariance_self (hL r hr.1 z).aestronglyMeasurable.aemeasurable, hc r r hr.1 hr.1 z z, sub_self]
  have hσ (r : ℝ) (hr' : r ∈ Set.Icc 0 B.last) : B.σ r * B.op (B.symCovU r r) 0 ≤ E ^ 2 * B.ε := by
    have h1 := (h.free 0 Ω P φ H hch r hr' 0 Q hQ).2.2
    rw [hv r hr'] at h1
    have hl := B.len_pos hr r
    have h2 : B.len r ^ (3 - B.α) * B.len r ^ (-(3 - B.α)) = 1 := by rw [← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero]
    calc _ ≤ (E * B.ε * B.len r ^ (3 - B.α)) * (E * B.len r ^ (-(3 - B.α))) :=
          mul_le_mul (h.coef r hr').2 h1 (by rw [← hv r hr' 0]; exact variance_nonneg _ _) (by positivity)
      _ = E ^ 2 * B.ε * (B.len r ^ (3 - B.α) * B.len r ^ (-(3 - B.α))) := by ring
      _ = _ := by rw [h2, mul_one]
  have h0 (r : ℝ) (hr : r ∈ Set.Icc 0 B.last) : 0 ≤ B.op (B.symCovU r r) 0 := by rw [← hv r hr 0]; exact variance_nonneg _ _
  refine ⟨h0 t ht, hσ t ht, ?_⟩
  have h3 := cov_sq_le (hL t ht.1 x) (hL s hs.1 0)
  rw [hc t s ht.1 hs.1 x 0, sub_zero, hv t ht, hv s hs] at h3
  calc _ ≤ B.σ t * B.σ s * (B.op (B.symCovU t t) 0 * B.op (B.symCovU s s) 0) := mul_le_mul_of_nonneg_left h3 (mul_nonneg (h.coef t ht).1 (h.coef s hs).1)
    _ = (B.σ t * B.op (B.symCovU t t) 0) * (B.σ s * B.op (B.symCovU s s) 0) := by ring
    _ ≤ (E ^ 2 * B.ε) * (E ^ 2 * B.ε) := mul_le_mul (hσ t ht) (hσ s hs) (mul_nonneg (h.coef s hs).1 (h0 s hs)) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.LowerSquare
