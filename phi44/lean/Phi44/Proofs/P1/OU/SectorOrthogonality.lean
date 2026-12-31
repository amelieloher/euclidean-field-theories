module

public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-!
# Orthogonality of momenta for slow observables

Translation invariance and orthogonality of the torus characters give the
sector orthogonality used in the response estimates of paper line 4954.
-/

open Filter MeasureTheory
open scoped ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

omit [NeZero N] in
private theorem ou_pair_integrable_complex {X Y : TorusField N → ℂ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun φ => conj (X φ) * Y φ) μ := by
  apply (hX.norm.integrable_mul hY.norm).mono'
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable hX.aestronglyMeasurable).mul
      hY.aestronglyMeasurable
  · exact Eventually.of_forall fun φ => by rw [Pi.mul_apply, norm_mul, Complex.norm_conj]

/-- Observables in distinct translation sectors are orthogonal. -/
public theorem ou_sector_inner_eq_zero
    (hShift : ∀ a : TorusSite N, μ.map (torusShiftField a) = μ)
    {k j : TorusSite N} (hkj : k ≠ j) {X Y : TorusField N → ℂ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXs : InSector μ k X) (hYs : InSector μ j Y) :
    l2Inner μ X Y = 0 := by
  let L := l2Inner μ X Y
  let χ := fun (i a : TorusSite N) => Complex.exp (wavePhase i a * Complex.I)
  have he (a : TorusSite N) : L = (χ j a * conj (χ k a)) * L := by
    have hm : Measurable (torusShiftField a) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply (x - a)
    let T := fun φ => conj (X φ) * Y φ
    have hi : AEStronglyMeasurable T (μ.map (torusShiftField a)) := by
      rw [hShift a]
      exact (ou_pair_integrable_complex hX hY).aestronglyMeasurable
    calc
      _ = ∫ φ, T φ ∂μ.map (torusShiftField a) := by rw [hShift a]; rfl
      _ = ∫ φ, T (torusShiftField a φ) ∂μ := integral_map hm.aemeasurable hi
      _ = ∫ φ, (χ j a * conj (χ k a)) * T φ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hXs a, hYs a] with φ h1 h2
        change conj (X (torusShiftField a φ)) * Y (torusShiftField a φ) = _
        rw [h1, h2, map_mul]
        dsimp only [χ, T]
        ring
      _ = _ := integral_const_mul _ _
  have hs : (∑ a : TorusSite N, χ j a * conj (χ k a)) = 0 := by
    have ho := (torusFourier N).1 j k
    simp only [ite_eq_right hkj.symm] at ho
    simpa only [χ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      mul_comm Complex.I] using ho
  have hL : (∑ _a : TorusSite N, L) = 0 := by
    calc
      _ = ∑ a : TorusSite N, (χ j a * conj (χ k a)) * L :=
        Finset.sum_congr rfl fun a _ => he a
      _ = 0 := by rw [← Finset.sum_mul, hs, zero_mul]
  rw [Finset.sum_const, nsmul_eq_mul] at hL
  have hcard : ((Finset.univ : Finset (TorusSite N)).card : ℂ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr Finset.univ_nonempty
  exact (mul_eq_zero.mp hL).resolve_left hcard

private theorem ou_sector_scale {k : TorusSite N} {X : TorusField N → ℂ}
    (hX : InSector μ k X) (c : ℂ) : InSector μ k (fun φ => c * X φ) := by
  intro a
  filter_upwards [hX a] with φ hφ
  rw [hφ]
  ring

omit [NeZero N] in
private theorem ou_sqNorm_toReal_integral {X : TorusField N → ℂ} (hX : MemLp X 2 μ) :
    (sqNorm μ X).toReal = ∫ φ, ‖X φ‖ ^ 2 ∂μ := by
  have hX2 : Integrable (fun φ => ‖X φ‖ ^ 2) μ := by
    change Integrable ((fun φ => ‖X φ‖) ^ (2 : ℕ)) μ
    rw [pow_two]
    exact hX.norm.integrable_mul hX.norm
  have he : sqNorm μ X = ENNReal.ofReal (∫ φ, ‖X φ‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hX2 (Eventually.of_forall fun φ => sq_nonneg _)]
    unfold sqNorm
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [he, ENNReal.toReal_ofReal (integral_nonneg fun φ => sq_nonneg _)]

omit [NeZero N] in
private theorem ou_sqNorm_toReal_eq {X : TorusField N → ℂ} (hX : MemLp X 2 μ) :
    (sqNorm μ X).toReal = (l2Inner μ X X).re := by
  rw [ou_sqNorm_toReal_integral hX]
  unfold l2Inner
  simp_rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, Complex.ofReal_re]

omit [NeZero N] in
private theorem ou_inner_sum_sum (J : Finset (TorusSite N))
    {Z : TorusSite N → TorusField N → ℂ} (hZ : ∀ j ∈ J, MemLp (Z j) 2 μ) :
    l2Inner μ (fun φ => ∑ j ∈ J, Z j φ) (fun φ => ∑ j ∈ J, Z j φ) =
      ∑ k ∈ J, ∑ j ∈ J, l2Inner μ (Z k) (Z j) := by
  unfold l2Inner
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum J (fun k hk =>
    integrable_finsetSum J (fun j hj => ou_pair_integrable_complex (hZ k hk) (hZ j hj)))]
  exact Finset.sum_congr rfl fun k hk =>
    integral_finsetSum J (fun j hj => ou_pair_integrable_complex (hZ k hk) (hZ j hj))

/-- The squared norm of a finite linear combination of sector observables is
the sum of the squared norms of its terms. -/
public theorem ou_sector_sqNorm_sum
    (hShift : ∀ a : TorusSite N, μ.map (torusShiftField a) = μ)
    (J : Finset (TorusSite N)) (Z : TorusSite N → TorusField N → ℂ)
    (hZ : ∀ j ∈ J, MemLp (Z j) 2 μ) (hSector : ∀ j ∈ J, InSector μ j (Z j))
    (c : TorusSite N → ℂ) :
    (sqNorm μ (fun φ => ∑ j ∈ J, c j * Z j φ)).toReal =
      ∑ j ∈ J, ‖c j‖ ^ 2 * (sqNorm μ (Z j)).toReal := by
  let W := fun j φ => c j * Z j φ
  have hW (j) (hj : j ∈ J) : MemLp (W j) 2 μ := (hZ j hj).const_mul _
  have hcross : ∑ k ∈ J, ∑ j ∈ J, l2Inner μ (W k) (W j) =
      ∑ k ∈ J, l2Inner μ (W k) (W k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact Finset.sum_eq_single_of_mem k hk fun j hj hjk =>
      ou_sector_inner_eq_zero hShift hjk.symm (hW k hk) (hW j hj)
        (ou_sector_scale (hSector k hk) (c k)) (ou_sector_scale (hSector j hj) (c j))
  change (sqNorm μ (fun φ => ∑ j ∈ J, W j φ)).toReal = _
  rw [ou_sqNorm_toReal_eq (memLp_finsetSum J hW), ou_inner_sum_sum J hW, hcross, Complex.re_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← ou_sqNorm_toReal_eq (hW j hj), ou_sqNorm_toReal_integral (hW j hj),
    ou_sqNorm_toReal_integral (hZ j hj)]
  simp_rw [W, norm_mul, mul_pow, integral_const_mul]

end Phi44.Proofs
