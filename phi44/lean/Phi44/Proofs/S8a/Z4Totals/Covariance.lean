module

public import Phi44.Defs.S7.ReferenceZ4
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Stiffness derivative of the covariance kernel

Differentiate the alias symbol under the integral and bound the resulting
covariance entry by the massless diagonal at stiffness one (paper line 1750).
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.Z4Totals

private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p j)))

private theorem omega_le (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num

private theorem omega_pos_on_box {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (h0 : q ≠ 0) :
    0 < omegaSymbol q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
  have hc : Real.cos (q j) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun he => hj ?_
    have h := hq j (Set.mem_univ _)
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1, Real.pi_pos])
      (by linarith [h.2, Real.pi_pos])).mp he
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le
    (Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
      (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q i))))
      (Finset.mem_univ j))

private theorem omega_pos_alias {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hω : 0 < omegaSymbol q) (k : Fin 4 → Fin s) :
    0 < omegaSymbol (aliasMomentum s q k) := by
  by_contra! h
  have he : omegaSymbol (aliasMomentum s q k) = 0 := le_antisymm h (omega_nonneg _)
  have hc (j : Fin 4) : Real.cos (aliasMomentum s q k j) = 1 := by
    have hh := Finset.single_le_sum
      (f := fun i => 2 * (1 - Real.cos (aliasMomentum s q k i)))
      (fun i _ => mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.cos_le_one (aliasMomentum s q k i))))
      (Finset.mem_univ j)
    change _ ≤ omegaSymbol (aliasMomentum s q k) at hh
    linarith only [he, hh, Real.cos_le_one (aliasMomentum s q k j)]
  have hcq (j : Fin 4) : Real.cos (q j) = 1 := by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (hc j)
    have ha : (s : ℝ) * aliasMomentum s q k j = q j + (k j : ℕ) * (2 * Real.pi) := by
      unfold aliasMomentum
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s)]
    rw [← hn] at ha
    rw [← Real.cos_add_nat_mul_two_pi (q j) (k j : ℕ), ← ha]
    rw [show (s : ℝ) * (n * (2 * Real.pi)) = ((s : ℤ) * n : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_int_mul_two_pi _
  simp [omegaSymbol, hcq] at hω

private theorem aliasA_pos {s : ℕ} [NeZero s] {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q)
    (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k := by
  have hB : 0 < 1 - omegaSymbol (aliasMomentum s q k) / 64 := by linarith [omega_le (aliasMomentum s q k)]
  unfold aliasA
  exact add_pos_of_pos_of_nonneg
    (div_pos (mul_pos (mul_pos hν (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos s))))
      (omega_pos_alias hω k)) hB) ht

private theorem ae_box : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox,
    q ∈ momentumBox ∧ q ≠ 0 := by
  have h : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)), q ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)
  have hm : MeasurableSet momentumBox :=
    (isCompact_univ_pi (fun _ => isCompact_Icc) : IsCompact momentumBox).measurableSet
  have hm' : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox, q ∈ momentumBox :=
    self_mem_ae_restrict hm
  exact hm'.and (ae_restrict_of_ae h)

@[local fun_prop] private theorem mass_measurableFactor (s : ℕ) : Measurable (aliasFactor s) := by
  unfold aliasFactor
  apply Measurable.ite
  · exact MeasurableSet.preimage (measurableSet_singleton 0) (by fun_prop)
  · fun_prop
  · fun_prop

@[local fun_prop] private theorem mass_measurableMomentum (s : ℕ) (k : Fin 4 → Fin s) :
    Measurable (fun q => aliasMomentum s q k) := by
  apply Measurable.of_eval
  intro j
  unfold aliasMomentum
  fun_prop

@[local fun_prop] private theorem mass_measurableOmega : Measurable omegaSymbol := by
  unfold omegaSymbol
  fun_prop

@[local fun_prop] private theorem mass_measurableWeight (s : ℕ) (k : Fin 4 → Fin s) :
    Measurable (fun q => aliasF s q k) := by
  unfold aliasF
  exact Finset.measurable_prod _ fun j _ =>
    (mass_measurableFactor s).comp ((measurable_pi_apply j).comp (mass_measurableMomentum s k))

@[local fun_prop] private theorem mass_measurableCov (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    Measurable (refSymbol b m ν t) := by
  unfold refSymbol aliasA
  fun_prop

private noncomputable def energy {s : ℕ} (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) : ℝ :=
  (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) / (1 - omegaSymbol (aliasMomentum s q k) / 64)

private theorem energy_nonneg {s : ℕ} (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) : 0 ≤ energy q k := by
  have hB : 0 ≤ 1 - omegaSymbol (aliasMomentum s q k) / 64 := by
    linarith only [omega_le (aliasMomentum s q k)]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (omega_nonneg _)) hB

private theorem aliasA_energy {s : ℕ} (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    aliasA s ν t q k = ν * energy q k + t := by unfold aliasA energy; ring

private noncomputable def covSlope (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 * energy q k / aliasA (b ^ m) ν t q k ^ 2

private theorem cov_hasDeriv {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    HasDerivAt (fun v => refSymbol b m v t q) (-covSlope b m ν t q) ν := by
  unfold refSymbol covSlope
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro k _
  have ha : HasDerivAt (fun v => aliasA (b ^ m) v t q k) (energy q k) ν := by
    simp only [aliasA_energy]
    simpa only [id_eq, one_mul] using ((hasDerivAt_id ν).mul_const (energy q k)).add_const t
  convert (hasDerivAt_const ν (aliasF (b ^ m) q k ^ 2)).div ha
    (aliasA_pos hν ht hω k).ne' using 1
  ring

private theorem slope_nonneg {b : ℕ} [NeZero b] (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) :
    0 ≤ covSlope b m ν t q :=
  Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg q k)) (sq_nonneg _)

private theorem slope_le {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ} (hν : 1 / 4 ≤ ν) (ht : 0 ≤ t)
    {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    covSlope b m ν t q ≤ 4 * refSymbol b m ν t q := by
  have hν' := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hν
  unfold covSlope refSymbol
  rw [mul_add, Finset.mul_sum]
  apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity))
  apply Finset.sum_le_sum
  intro k _
  have hA := aliasA_pos hν' ht hω k
  have hE : energy q k ≤ 4 * aliasA (b ^ m) ν t q k := by
    rw [aliasA_energy]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hν) (energy_nonneg q k), ht]
  calc
    _ ≤ aliasF (b ^ m) q k ^ 2 * (4 * aliasA (b ^ m) ν t q k) / aliasA (b ^ m) ν t q k ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by field_simp [hA.ne']

private theorem covariance_compare {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ} (hν : 1 / 4 ≤ ν)
    (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    refSymbol b m ν t q ≤ 4 * refSymbol b m 1 0 q := by
  have htau : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  unfold refSymbol
  rw [mul_add, Finset.mul_sum]
  apply add_le_add (by linarith only [htau])
  apply Finset.sum_le_sum
  intro k _
  have hA : aliasA (b ^ m) 1 0 q k ≤ 4 * aliasA (b ^ m) ν t q k := by
    simp only [aliasA_energy, one_mul, add_zero]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hν) (energy_nonneg q k), ht]
  calc
    _ = 4 * (aliasF (b ^ m) q k ^ 2 / (4 * aliasA (b ^ m) ν t q k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) (aliasA_pos one_pos le_rfl hω k) hA) (by norm_num)


@[local fun_prop] private theorem slope_measurable (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    Measurable (covSlope b m ν t) := by unfold covSlope energy aliasA; fun_prop
private theorem integral_hasDeriv {F D : ℝ → (Fin 4 → ℝ) → ℝ} {ν : ℝ} {M : (Fin 4 → ℝ) → ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hm : ∀ v, Measurable (F v)) (hd : Measurable (D ν))
    (hi : IntegrableOn (F ν) momentumBox) (hM : IntegrableOn M momentumBox)
    (hbound : ∀ q ∈ momentumBox, q ≠ 0 → ∀ v ∈ Set.Icc (1 / 4 : ℝ) 3, |D v q| ≤ M q)
    (hderiv : ∀ q ∈ momentumBox, q ≠ 0 → ∀ v ∈ Set.Icc (1 / 4 : ℝ) 3,
      HasDerivAt (fun u => F u q) (D v q) v) :
    HasDerivAt (fun v => ∫ q in momentumBox, F v q) (∫ q in momentumBox, D ν q) ν := by
  have hn : Set.Icc (1 / 4 : ℝ) 3 ∈ 𝓝 ν :=
    Icc_mem_nhds ((by norm_num : (1 / 4 : ℝ) < 1 / 2).trans_le hν.1)
      (hν.2.trans_lt (by norm_num))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall fun v => (hm v).aestronglyMeasurable) hi hd.aestronglyMeasurable
    (ae_box.mono fun q ⟨hq, h0⟩ v hv => by rw [Real.norm_eq_abs]; exact hbound q hq h0 v hv) hM
    (ae_box.mono fun q ⟨hq, h0⟩ => hderiv q hq h0)).2


public theorem covariance_derivative {b : ℕ} [NeZero b] (m : ℕ) {ν t C : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 ≤ t)
    (hi : IntegrableOn (refSymbol b m ν t) momentumBox)
    (h0 : IntegrableOn (refSymbol b m 1 0) momentumBox)
    (hdiag : |refCovKernelZ4 b m 1 0 0| ≤ C) (x : Site) :
    DifferentiableAt ℝ (fun v => refCovKernelZ4 b m v t x) ν ∧
      |deriv (fun v => refCovKernelZ4 b m v t x) ν| ≤ 16 * C := by
  let w (q : Fin 4 → ℝ) := Real.cos (∑ j, q j * (x j : ℝ))
  have hw : Measurable w := by unfold w; fun_prop
  have hh := integral_hasDeriv
    (F := fun u q => refSymbol b m u t q * w q)
    (D := fun u q => -covSlope b m u t q * w q)
    (M := fun q => 16 * refSymbol b m 1 0 q) hν
    (fun u => (mass_measurableCov b m u t).mul hw)
    ((slope_measurable b m ν t).neg.mul hw)
    (hi.mul_bdd hw.aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _))
    (h0.const_mul _) (fun q hq hq0 u hu => ?_) (fun q hq hq0 u hu =>
      (cov_hasDeriv m (lt_of_lt_of_le (by norm_num) hu.1) ht (omega_pos_on_box hq hq0)).mul_const (w q))
  · let p : ℝ := (2 * Real.pi)⁻¹ ^ 4
    have hp : 0 ≤ p := by positivity
    have hh' : HasDerivAt (fun v => refCovKernelZ4 b m v t x)
        (p * ∫ q in momentumBox, -covSlope b m ν t q * w q) ν := hh.const_mul p
    have hbound : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox,
        ‖-covSlope b m ν t q * w q‖ ≤ 16 * refSymbol b m 1 0 q := by
      apply ae_box.mono
      rintro q ⟨hq, hq0⟩
      have hω := omega_pos_on_box hq hq0
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (slope_nonneg m ν t q)]
      calc
        _ ≤ covSlope b m ν t q :=
          mul_le_of_le_one_right (slope_nonneg m ν t q) (Real.abs_cos_le_one _)
        _ ≤ 4 * refSymbol b m ν t q := slope_le m (by linarith only [hν.1]) ht hω
        _ ≤ 4 * (4 * refSymbol b m 1 0 q) := mul_le_mul_of_nonneg_left (covariance_compare m (ν := ν) (by linarith only [hν.1]) ht hω) (by norm_num)
        _ = 16 * refSymbol b m 1 0 q := by ring
    refine ⟨hh'.differentiableAt, ?_⟩
    rw [hh'.deriv, abs_mul, abs_of_nonneg hp]
    have hle := norm_integral_le_of_norm_le (h0.const_mul (16 : ℝ)) hbound
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    have hdiag' : p * (∫ q in momentumBox, refSymbol b m 1 0 q) ≤ C := by
      have he : refCovKernelZ4 b m 1 0 0 = p * ∫ q in momentumBox, refSymbol b m 1 0 q := by
        simp only [refCovKernelZ4, p, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Real.cos_zero, mul_one]
      rw [← he]
      exact (le_abs_self _).trans hdiag
    calc
      _ ≤ p * (16 * ∫ q in momentumBox, refSymbol b m 1 0 q) :=
        mul_le_mul_of_nonneg_left hle hp
      _ ≤ _ := by linarith only [hdiag']
  · have hω := omega_pos_on_box hq hq0
    rw [abs_mul, abs_neg, abs_of_nonneg (slope_nonneg m u t q)]
    calc
      _ ≤ covSlope b m u t q :=
        mul_le_of_le_one_right (slope_nonneg m u t q) (Real.abs_cos_le_one _)
      _ ≤ 4 * refSymbol b m u t q := slope_le m hu.1 ht hω
      _ ≤ 4 * (4 * refSymbol b m 1 0 q) := mul_le_mul_of_nonneg_left (covariance_compare m hu.1 ht hω) (by norm_num)
      _ = 16 * refSymbol b m 1 0 q := by ring

end Phi44.Proofs.Z4Totals
