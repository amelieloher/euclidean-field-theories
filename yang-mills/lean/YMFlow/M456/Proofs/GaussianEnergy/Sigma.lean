module

public import YMFlow.M456.Proofs.GaussianEnergy.Flat
public import YMFlow.M456.Proofs.GaussianEnergy.Quad
public import YMFlow.Paper.Defs.Coupling
import YMFlow.Lib.Gaussian.PH1
import YMFlow.Lib.Gaussian.PH2

/-!
# x.gaussianenergy, helper: clause (c), `E[(𝔣°)²] = σ_m²`

`E[(𝔣°)²] = ½T(𝔣,𝔣) = ½ dim(Lie) γ_m(0)²` (`Flat.lean`, clause (b)), and `dim(Lie) = N² - 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)}

/-- `Σ_{e,e' ∈ L} t(e)C(e,e')t(e') = curlCov C p p` for `t = curl*1_p`. -/
theorem flat_pair_eq (C : Kern) {p : Plaq ℤ} {L : Finset (Link ℤ)} (ht : ∀ e ∉ L, curlTest p e = 0)
    (htsum : ∀ g : Link ℤ → ℝ, ∑' e, curlTest p e * g e = ∑ s : Fin 4, plaqSign s * g (p.links s)) :
    ∑ e ∈ L, ∑ e' ∈ L, curlTest p e * C e e' * curlTest p e' = curlCov C p p := by
  have hfin : ∀ g : Link ℤ → ℝ, ∑ e ∈ L, curlTest p e * g e = ∑ s : Fin 4, plaqSign s * g (p.links s) :=
    fun g => by
      rw [← htsum g]
      exact (tsum_eq_sum fun e he => by rw [ht e he, zero_mul]).symm
  calc ∑ e ∈ L, ∑ e' ∈ L, curlTest p e * C e e' * curlTest p e'
      = ∑ e ∈ L, curlTest p e * ∑ e' ∈ L, curlTest p e' * C e e' := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e' _ => by ring
    _ = ∑ s : Fin 4, plaqSign s * ∑ s' : Fin 4, plaqSign s' * C (p.links s) (p.links s') := by
        rw [hfin fun e => ∑ e' ∈ L, curlTest p e' * C e e']
        exact Finset.sum_congr rfl fun s _ => by rw [hfin]
    _ = curlCov C p p := by
        unfold curlCov
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ => by ring

/-- `σ_m² = ½ dim(Lie) γ_m(0)²` when `dim(Lie) = N² - 1`. -/
theorem sigma_sq_eq {ε : ℝ} (K : Construction N ε) (m : ℕ) (hdim : Module.finrank ℝ (Lie N) = N ^ 2 - 1) :
    K.sigma m ^ 2 = (1 / 2) * ((Module.finrank ℝ (Lie N) : ℝ) * gammaM K.params m 0 ^ 2) := by
  unfold Construction.sigma Construction.sigmaSq
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    rw [hdim, Real.sqrt_eq_zero'.2 (by nlinarith [sq_nonneg (gammaM K.params m 0)])]
    simp
  · have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hpos
    have hN : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast h1
    rw [Real.sq_sqrt (by positivity), hdim, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    ring

/-- Clause (c): `E[(𝔣°)²] = σ_m²`. -/
theorem flat_energy (hM : Facts.Gauss.MomentStmt) {ε : ℝ} (K : Construction N ε) (m : ℕ)
    (hA : IsCentredGaussianField P A (scalarCov (Cm K.params m))) [IsProbabilityMeasure P] {M : ℝ} (hM0 : 0 ≤ M)
    (hCb : ∀ e e', |Cm K.params m e e'| ≤ M)
    (hdim : Module.finrank ℝ (Lie N) = N ^ 2 - 1) {L : Finset (Link ℤ)} (ht : ∀ e ∉ L, curlTest (plaqJ 0) e = 0)
    (htsum : ∀ g : Link ℤ → ℝ,
      ∑' e, curlTest (plaqJ 0) e * g e = ∑ s : Fin 4, plaqSign s * g ((plaqJ 0).links s)) :
    ∫ υ, centredQuad (flatHess (plaqJ 0)) (Cm K.params m) (A υ) ^ 2 ∂P = K.sigma m ^ 2 := by
  have hd : ∀ a : Link ℤ × LieIdx N, scalarCov (Cm K.params m) a a ≤ M := fun a =>
    (le_abs_self _).trans (Lib.Gaussian.abs_scalarCov_le hM0 hCb a a)
  have hfa := (flat_supp (N := N) ht).absSummable
  have h := integral_centredQuad_mul hM hA hd _ _ hfa hfa (Lib.Gaussian.flat_symm _)
  have ht2 := trT_flat (N := N) hM0 hCb ht
  unfold trT at ht2
  simp only [sq]
  rw [h, ht2, flat_pair_eq _ ht htsum, ← sq, sigma_sq_eq K m hdim]
  rfl

end YMFlow.M456.Proofs.GaussianEnergy
