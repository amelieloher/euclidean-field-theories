module

public import Phi44.Defs.S1011.Spectral
public import Phi44.Proofs.S1011.Slices.Localization
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Push

/-!
# Finite covariance forms in momentum space

The Fourier identity in Theorem 9.4(v) converts reflected finite spin
pairings to the weighted Fourier integrals used at paper lines 3157–3161.
-/

noncomputable section

open MeasureTheory Set Finset Filter Complex
open scoped ComplexConjugate

namespace Phi44.Proofs.Poisson

/-- The positive exponential corresponding to a lattice point. -/
@[expose] public def wave (x : Site) (p : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (momentumDot p x : ℂ))

public theorem wave_norm (x : Site) (p : Fin 4 → ℝ) : ‖wave x p‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

public theorem wave_continuous (x : Site) : Continuous (wave x) := by
  unfold wave momentumDot
  fun_prop

public theorem wave_sub (x y : Site) (p : Fin 4 → ℝ) :
    conj (wave x p) * wave y p = wave (y - x) p := by
  have he : momentumDot p (y - x) = momentumDot p y - momentumDot p x := by
    simp only [momentumDot, Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib]
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, he]
  push_cast
  ring_nf

public theorem wave_periodic (x : Site) (z : Fin 4 → ℤ) (p : Fin 4 → ℝ) :
    wave x ((fun i => (z i : ℝ) * (2 * Real.pi)) + p) = wave x p := by
  have he : momentumDot ((fun i => (z i : ℝ) * (2 * Real.pi)) + p) x =
      (2 * Real.pi) * ((∑ i, z i * x i : ℤ) : ℝ) + momentumDot p x := by
    simp only [momentumDot, Pi.add_apply, add_mul, sum_add_distrib, Int.cast_sum, Int.cast_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [wave, wave, he]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [mul_add, Complex.exp_add]
  have h : Complex.I * (2 * (Real.pi : ℂ) * (∑ i, z i * x i : ℤ)) =
      (∑ i, z i * x i : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Coordinate periodicity gives periodicity under the full momentum lattice. -/
public theorem periodic_lattice {E : Type*} {G : (Fin 4 → ℝ) → E}
    (hper : ∀ (k : Fin 4) p, G (p + (2 * Real.pi) • momentumUnit k) = G p)
    (z : Fin 4 → ℤ) (p : Fin 4 → ℝ) :
    G ((fun i => (z i : ℝ) * (2 * Real.pi)) + p) = G p := by
  have hcoord (k : Fin 4) : Function.Periodic G ((2 * Real.pi) • momentumUnit k) := hper k
  have hsum : ∀ (s : Finset (Fin 4)) p, G (p + ∑ k ∈ s, z k • ((2 * Real.pi) • momentumUnit k)) = G p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro p; simp
    | insert k s hk ih =>
      intro p
      rw [sum_insert hk, add_comm (z k • _), ← add_assoc, (hcoord k).zsmul, ih]
  have he : (fun i => (z i : ℝ) * (2 * Real.pi)) =
      ∑ k, z k • ((2 * Real.pi) • momentumUnit k) := by
    funext i
    simp only [Finset.sum_apply, zsmul_eq_mul]
    rw [sum_eq_single i]
    · simp [momentumUnit]
    · intro k _ hki
      simp [momentumUnit, Pi.single_eq_of_ne (Ne.symm hki)]
    · simp
  rw [he, add_comm, hsum]

/-- The half-open momentum box gives the same restricted measure as the
closed Brillouin zone. -/
public theorem fourierBox_restrict : volume.restrict (fourierBox 4) = volume.restrict brillouinZone :=
  Measure.restrict_congr_set (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun (_ : Fin 4) => volume))

/-- The one-wave Fourier identity, with unnormalized box volume. -/
public theorem wave_integral {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (x : Site) :
    (∫ p in fourierBox 4, wave x p * (G p : ℂ)) =
      (((2 * Real.pi) ^ 4 * twoPoint g x : ℝ) : ℂ) := by
  have h := hG.2.2 x
  rw [fourierBox_restrict]
  change ((twoPoint g x : ℝ) : ℂ) =
    (((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ) * ∫ p in brillouinZone, wave x p * (G p : ℂ) at h
  have hn : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  push_cast at h ⊢
  field_simp [hn] at h
  rw [← h]
  ring

/-- The product of two finite wave sums gives the bilinear covariance form. -/
public theorem wave_pairing {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) {ι : Type*} [Fintype ι]
    (x y : ι → Site) (v : ι → ℂ) :
    (∫ p in fourierBox 4, conj (∑ i, v i * wave (x i) p) *
      (∑ j, v j * wave (y j) p) * (G p : ℂ)) =
      (((2 * Real.pi) ^ 4 : ℝ) : ℂ) *
        ∑ i, ∑ j, conj (v i) * v j * (twoPoint g (y j - x i) : ℂ) := by
  have hi (z : Site) : IntegrableOn (fun p => wave z p * (G p : ℂ)) (fourierBox 4) := by
    unfold IntegrableOn
    rw [fourierBox_restrict]
    refine hG.1.ofReal.bdd_mul (wave_continuous z).aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (wave_norm z p))
  have heq (p : Fin 4 → ℝ) :
      conj (∑ i, v i * wave (x i) p) * (∑ j, v j * wave (y j) p) * (G p : ℂ) =
        ∑ i, ∑ j, (conj (v i) * v j) * (wave (y j - x i) p * (G p : ℂ)) := by
    simp only [map_sum, map_mul]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← wave_sub]
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => (hi _).const_mul _)]
  simp_rw [integral_finsetSum _ (fun j _ => (hi _).const_mul _), integral_const_mul,
    wave_integral hG, mul_sum, Complex.ofReal_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A symmetric nonnegative real quadratic form remains nonnegative for
complex coefficients with conjugation in the first factor. -/
public theorem complex_quadratic_nonneg {ι : Type*} [Fintype ι] (A : ι → ι → ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hp : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, (v i * v j) * A i j)
    (v : ι → ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∑ i, ∑ j, conj (v i) * v j * (A i j : ℂ)) = (c : ℂ) := by
  refine ⟨_, add_nonneg (hp fun i => (v i).re) (hp fun i => (v i).im), ?_⟩
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, add_mul, sum_add_distrib]
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, Complex.conj_re, Complex.conj_im, neg_mul, ← sub_eq_add_neg, sub_mul, sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j, mul_comm (v j).re (v i).im]

private theorem trigPoly_support (a : Site →₀ ℂ) (p : Fin 4 → ℝ) :
    (∑ i : a.support, a i * wave (-i.val) p) = trigPoly a p := by
  rw [trigPoly, Finsupp.sum, ← Finset.sum_coe_sort a.support]
  refine sum_congr rfl fun i _ => ?_
  unfold wave momentumDot
  congr 2
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, sum_neg_distrib, Complex.ofReal_neg]
  ring

private theorem weighted_integrable {d : ℕ} (a : (Fin d → ℤ) →₀ ℂ)
    {f : (Fin d → ℝ) → ℝ} (hf : IntegrableOn f (fourierBox d)) :
    IntegrableOn (fun p => ‖trigPoly a p‖ ^ 2 * f p) (fourierBox d) := by
  have hb (p : Fin d → ℝ) : ‖trigPoly a p‖ ≤ ∑ i ∈ a.support, ‖a i‖ := by
    unfold trigPoly Finsupp.sum
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_exp]
    simp
  refine hf.bdd_mul (c := (∑ i ∈ a.support, ‖a i‖) ^ 2) ((continuous_trigPoly a).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb p) 2

/-- Two integrable densities with the Fourier coefficients of the critical
two-point function agree on the fundamental box. -/
public theorem density_versions_on_box {g : ℝ} {G H : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (hH : IsCriticalSpectralDensity g H) :
    G =ᵐ[volume.restrict (fourierBox 4)] H := by
  have hGi : IntegrableOn G (fourierBox 4) := by simpa only [IntegrableOn, fourierBox_restrict] using hG.1
  have hHi : IntegrableOn H (fourierBox 4) := by simpa only [IntegrableOn, fourierBox_restrict] using hH.1
  have hweight (a : Site →₀ ℂ) : ∫ p in fourierBox 4, ‖trigPoly a p‖ ^ 2 * (G p - H p) = 0 := by
    let x (i : a.support) := -i.val
    let v (i : a.support) := a i
    have hg := wave_pairing hG x x v
    have hh := wave_pairing hH x x v
    simp_rw [x, v, trigPoly_support, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, integral_complex_ofReal] at hg hh
    have he := Complex.ofReal_injective (hg.trans hh.symm)
    simp_rw [mul_sub]
    rw [integral_sub (weighted_integrable a hGi) (weighted_integrable a hHi), he, sub_self]
  have h₁ := ae_nonneg_of_trig (f := fun p => G p - H p) (hGi.sub hHi) fun a => (hweight a).ge
  have h₂ := ae_nonneg_of_trig (f := fun p => -(G p - H p)) (hGi.sub hHi).neg fun a => by
    simp_rw [mul_neg, integral_neg, hweight, neg_zero]
    exact le_rfl
  filter_upwards [h₁, h₂] with p hp hq
  linarith

/-- Extend an almost-everywhere assertion on the half-open box using
invariance under coordinate period shifts. -/
public theorem ae_periodic_box {d : ℕ} {P : (Fin d → ℝ) → Prop}
    (hper : ∀ (z : Fin d → ℤ) p, P ((fun i => (z i : ℝ) * (2 * Real.pi)) + p) ↔ P p)
    (hP : ∀ᵐ p ∂volume.restrict (fourierBox d), P p) :
    ∀ᵐ p ∂volume, P p := by
  have hloc := (ae_restrict_iff' (measurableSet_fourierBox d)).1 hP
  have ht (z : Fin d → ℤ) : ∀ᵐ p : Fin d → ℝ,
      (fun i => (z i : ℝ) * (2 * Real.pi)) + p ∈ fourierBox d →
        P ((fun i => (z i : ℝ) * (2 * Real.pi)) + p) :=
    (measurePreserving_add_left volume (fun i => (z i : ℝ) * (2 * Real.pi))).quasiMeasurePreserving.ae hloc
  filter_upwards [ae_all_iff.mpr ht] with p hp
  let z : Fin d → ℤ := fun i => -toIcoDiv Real.two_pi_pos (-Real.pi) (p i)
  apply (hper z p).1 (hp z ?_)
  intro i _
  change (z i : ℝ) * (2 * Real.pi) + p i ∈ Ico (-Real.pi) Real.pi
  rw [add_comm, ← zsmul_eq_mul, show z i = -toIcoDiv Real.two_pi_pos (-Real.pi) (p i) from rfl,
    neg_zsmul, ← sub_eq_add_neg, self_sub_toIcoDiv_zsmul]
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (p i)

/-- The Fourier formula transfers the nonnegativity in Theorem 9.4(v) to
all periodic versions of the density (paper, line 3155). -/
public theorem density_nonneg {g : ℝ} {G H : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (hH : IsCriticalSpectralDensity g H)
    (hH₀ : ∀ᵐ p : Fin 4 → ℝ, 0 ≤ H p) : ∀ᵐ p : Fin 4 → ℝ, 0 ≤ G p := by
  apply ae_periodic_box (fun z p => by simp only [periodic_lattice hG.2.1 z p])
  filter_upwards [density_versions_on_box hG hH, ae_restrict_of_ae hH₀] with p hp hn
  rwa [hp]

end Phi44.Proofs.Poisson
