module

public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating the lattice kernels in stiffness

The massless pole is confined to the origin, which has measure zero.
The logarithmic derivatives of the positive covariance symbols are bounded
by the reciprocal stiffness. This controls the derivatives in lines 621–623
under the Fourier integrals, including at the endpoints of the stiffness interval.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.RefZ4Stiffness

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

private theorem alias_one (q : Fin 4 → ℝ) (k : Fin 4 → Fin 1) :
    aliasMomentum 1 q k = q := by
  funext j
  simp [aliasMomentum]

private theorem factor_one (x : ℝ) : aliasFactor 1 x = 1 := by
  unfold aliasFactor
  simp only [Nat.cast_one, one_mul]
  split_ifs with h
  · exact div_self ((Real.sin_eq_zero_iff_cos_eq.mp h).elim
      (fun he => he ▸ one_ne_zero) (fun he => he ▸ neg_ne_zero.mpr one_ne_zero))
  · exact div_self h

private theorem cov_level_zero {b : ℕ} [NeZero b] (ν t : ℝ) (q : Fin 4 → ℝ) :
    refSymbol b 0 ν t q = (ν * omegaSymbol q / (1 - omegaSymbol q / 64) + t)⁻¹ := by
  rw [refSymbol, tau, Finset.range_zero, Finset.sum_empty, zero_add]
  let : Unique (Fin 4 → Fin (b ^ 0)) := inferInstanceAs (Unique (Fin 4 → Fin 1))
  rw [Fintype.sum_unique]
  have hk : aliasMomentum (b ^ 0) q (default : Fin 4 → Fin (b ^ 0)) = q :=
    alias_one q _
  simp only [aliasF, aliasA, hk, pow_zero, factor_one, Finset.prod_const_one, one_pow,
    Nat.cast_one, mul_one, one_div]

private theorem inv_bound {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 4 : ℝ) 3) (ht : t ∈ Set.Icc (0 : ℝ) 1) (q : Fin 4 → ℝ) :
    |(refSymbol b m ν t q)⁻¹| ≤ 65 := by
  have hν₀ : 0 ≤ ν := by linarith only [hν.1]
  cases m with
  | zero =>
    rw [cov_level_zero, inv_inv]
    have hB : 3 / 4 ≤ 1 - omegaSymbol q / 64 := by linarith only [omega_le q]
    have hn : 0 ≤ ν * omegaSymbol q := mul_nonneg hν₀ (omega_nonneg q)
    rw [abs_of_nonneg (add_nonneg (div_nonneg hn (by linarith)) ht.1)]
    have hd : ν * omegaSymbol q / (1 - omegaSymbol q / 64) ≤ 64 := by
      apply (div_le_iff₀ (by linarith)).mpr
      have hh := mul_le_mul hν.2 (omega_le q) (omega_nonneg q) (by norm_num)
      linarith only [hh, hB]
    linarith only [hd, ht.2]
  | succ m =>
    have hτ : 1 ≤ tau b (m + 1) := by
      simpa only [tau, pow_zero] using Finset.single_le_sum
        (f := fun j : ℕ => (((b : ℝ) ^ 2)⁻¹) ^ j)
        (fun j _ => by positivity) (show 0 ∈ Finset.range (m + 1) by simp)
    have hC : 1 ≤ refSymbol b (m + 1) ν t q := by
      apply hτ.trans
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro k _
      apply div_nonneg (sq_nonneg _)
      have hB : 0 ≤ 1 - omegaSymbol (aliasMomentum (b ^ (m + 1)) q k) / 64 := by
        linarith only [omega_le (aliasMomentum (b ^ (m + 1)) q k)]
      unfold aliasA
      exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hν₀ (sq_nonneg _)) (omega_nonneg _)) hB) ht.1
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hC))]
    exact (inv_le_one_of_one_le₀ hC).trans (by norm_num)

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

private theorem abs_sin_mul_nat (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

private theorem factor_bound {s : ℕ} [NeZero s] (x : ℝ) : |aliasFactor s x| ≤ 1 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  unfold aliasFactor
  split_ifs with h
  · have hc : |Real.cos (x / 2)| = 1 :=
      ((Real.sin_eq_zero_iff_cos_eq.mp h).elim
        (fun he => by simp [he]) (fun he => by simp [he]))
    rw [abs_div, hc, div_one]
    exact Real.abs_cos_le_one _
  · rw [abs_div, abs_mul, abs_of_pos hs, div_le_iff₀ (mul_pos hs (abs_pos.mpr h)),
      show (s : ℝ) * x / 2 = (s : ℝ) * (x / 2) by ring, one_mul]
    exact abs_sin_mul_nat s (x / 2)

private theorem filter_bound {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    |aliasF s q k| ≤ 1 := by
  rw [aliasF, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => factor_bound _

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

private theorem cov_pos {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) : 0 < refSymbol b m ν t q := by
  cases m with
  | zero =>
    rw [cov_level_zero]
    have hB : 0 < 1 - omegaSymbol q / 64 := by linarith only [omega_le q]
    exact inv_pos.mpr (add_pos_of_pos_of_nonneg (div_pos (mul_pos hν hω) hB) ht)
  | succ m =>
    have hτ : 1 ≤ tau b (m + 1) := by
      simpa only [tau, pow_zero] using Finset.single_le_sum
        (f := fun j : ℕ => (((b : ℝ) ^ 2)⁻¹) ^ j)
        (fun j _ => by positivity) (show 0 ∈ Finset.range (m + 1) by simp)
    exact (zero_lt_one.trans_le hτ).trans_le
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
        div_nonneg (sq_nonneg _) (aliasA_pos hν ht hω k).le))

private noncomputable def invSlope (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  covSlope b m ν t q / refSymbol b m ν t q ^ 2

private theorem inv_hasDeriv {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    HasDerivAt (fun v => (refSymbol b m v t q)⁻¹) (invSlope b m ν t q) ν := by
  change HasDerivAt ((fun v => refSymbol b m v t q)⁻¹) (invSlope b m ν t q) ν
  simpa only [invSlope, neg_neg] using (cov_hasDeriv (b := b) m hν ht hω).inv (cov_pos m hν ht hω).ne' 

private theorem invSlope_le {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 4 : ℝ) 3)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    |invSlope b m ν t q| ≤ 260 := by
  have hA := cov_pos (b := b) m ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hν.1) ht.1 hω
  have hh := inv_bound (b := b) m hν ht q
  rw [abs_of_pos (inv_pos.mpr hA)] at hh
  unfold invSlope
  rw [abs_of_nonneg (div_nonneg (slope_nonneg m ν t q) (sq_nonneg _))]
  calc
    _ ≤ (4 * refSymbol b m ν t q) / refSymbol b m ν t q ^ 2 :=
      div_le_div_of_nonneg_right (slope_le m hν.1 ht.1 hω) (sq_nonneg _)
    _ = 4 * (refSymbol b m ν t q)⁻¹ := by field_simp [hA.ne']
    _ ≤ 260 := by linarith only [hh]

@[local fun_prop] private theorem slope_measurable (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    Measurable (covSlope b m ν t) := by unfold covSlope energy aliasA; fun_prop

@[local fun_prop] private theorem invSlope_measurable (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    Measurable (invSlope b m ν t) := by unfold invSlope; fun_prop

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

/-- The precision kernel is differentiable in stiffness, including at mass zero. -/
public theorem inv_differentiable (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Site) :
    DifferentiableAt ℝ (fun v => refInvZ4 b m v t x) ν := by
  let w (q : Fin 4 → ℝ) := Real.cos (∑ j, q j * (x j : ℝ))
  have hw : Measurable w := by unfold w; fun_prop
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have : IsFiniteMeasure ((volume : Measure (Fin 4 → ℝ)).restrict momentumBox) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt hc.measure_lt_top⟩
  have hi := (referenceChainSymbolsIntegrable b m hν ht).2.1.mul_bdd
    hw.aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  have hh := integral_hasDeriv (F := fun v q => (refSymbol b m v t q)⁻¹ * w q)
    (D := fun v q => invSlope b m v t q * w q) (M := fun _ => 260) hν
    (fun v => by fun_prop) (by fun_prop) hi (integrable_const _)
    (fun q hq h0 v hv => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (invSlope_le m hv ht (omega_pos_on_box hq h0)))
    (fun q hq h0 v hv =>
      (inv_hasDeriv m ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hv.1) ht.1
        (omega_pos_on_box hq h0)).mul_const (w q))
  exact (hh.const_mul _).differentiableAt

private noncomputable def meanSlope (b : ℕ) [NeZero b] (i m : ℕ) (ν t : ℝ)
    (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ (m - i))) : ℝ :=
  let s := b ^ (m - i)
  let p := aliasMomentum s q k
  let u := t / ((b : ℝ) ^ (m - i)) ^ 2
  aliasF s q k * (-covSlope b i ν u p * (refSymbol b m ν t q)⁻¹ +
    refSymbol b i ν u p * invSlope b m ν t q)

private theorem mean_hasDeriv {b : ℕ} [NeZero b] (i m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q)
    (k : Fin 4 → Fin (b ^ (m - i))) :
    HasDerivAt (fun v => condMeanSymbol b i m v t q k) (meanSlope b i m ν t q k) ν := by
  unfold condMeanSymbol meanSlope
  simp only [div_eq_mul_inv, mul_assoc]
  have hu : 0 ≤ t / ((b : ℝ) ^ (m - i)) ^ 2 := div_nonneg ht (sq_nonneg _)
  have hC := cov_hasDeriv (b := b) i hν hu (omega_pos_alias hω k)
  exact (hC.fun_mul (inv_hasDeriv (b := b) m hν ht hω)).const_mul (aliasF _ q k)

private theorem meanSlope_le {b : ℕ} [NeZero b] (i m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 4 : ℝ) 3) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) (k : Fin 4 → Fin (b ^ (m - i))) :
    |meanSlope b i m ν t q k| ≤ 2080 * refSymbol b i 1 0 (aliasMomentum (b ^ (m - i)) q k) := by
  let s := b ^ (m - i)
  let p := aliasMomentum s q k
  let u := t / ((b : ℝ) ^ (m - i)) ^ 2
  let A := refSymbol b i ν u p
  let B := refSymbol b i 1 0 p
  have hu : 0 ≤ u := div_nonneg ht.1 (sq_nonneg _)
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hν.1
  have hA : 0 ≤ A := referenceChain_refSymbol_nonneg i hν' hu p
  have hd : covSlope b i ν u p ≤ 4 * A := slope_le i hν.1 hu (omega_pos_alias hω k)
  have hB : A ≤ 4 * B := covariance_compare i hν.1 hu (omega_pos_alias hω k)
  unfold meanSlope
  dsimp only
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (filter_bound q k)).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (slope_nonneg i ν u p), abs_of_nonneg hA]
  have h1 := mul_le_mul hd (inv_bound (b := b) m hν ht q) (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (invSlope_le (b := b) m hν ht hω) hA
  linarith only [h1, h2, hB]

/-- Every lattice conditional mean is differentiable in stiffness. -/
public theorem mean_differentiable (b : ℕ) [NeZero b] (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
    DifferentiableAt ℝ (fun v => condMeanZ4 b i m v t x y) ν := by
  let s := b ^ (m - i)
  let w (k : Fin 4 → Fin s) (q : Fin 4 → ℝ) :=
    Real.cos (∑ j, aliasMomentum s q k j * ((x j : ℝ) - (s : ℝ) * (y j : ℝ)))
  have hw (k : Fin 4 → Fin s) : Measurable (w k) := by unfold w; fun_prop
  have hi' {v : ℝ} (hv : v ∈ Set.Icc (1 / 4 : ℝ) 3) (k : Fin 4 → Fin s) :
      IntegrableOn (fun q => condMeanSymbol b i m v t q k * w k q) momentumBox := by
    let A (q : Fin 4 → ℝ) := refSymbol b i 1 0 (aliasMomentum s q k)
    have hA : IntegrableOn A momentumBox :=
      referenceChain_integrable_alias_cov i (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2)
        ⟨le_rfl, zero_le_one⟩ k
    apply (hA.const_mul 260).mono' (Measurable.aestronglyMeasurable (by unfold condMeanSymbol; fun_prop))
    filter_upwards [ae_box] with q ⟨hq, h0⟩
    let u := t / ((b : ℝ) ^ (m - i)) ^ 2
    let p := aliasMomentum s q k
    have hu : 0 ≤ u := div_nonneg ht.1 (sq_nonneg _)
    have hp := omega_pos_alias (omega_pos_on_box hq h0) k
    have hv' : 0 ≤ v := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hv.1
    have hc := referenceChain_refSymbol_nonneg (b := b) i hv' hu p
    have hC := covariance_compare (b := b) i hv.1 hu hp
    unfold condMeanSymbol
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    have h := mul_le_mul ((mul_le_of_le_one_left hc (filter_bound q k)).trans hC)
      (inv_bound (b := b) m hv ht q) (abs_nonneg _) (hc.trans hC)
    exact h.trans_eq (by unfold A; ring)
  have hd (k : Fin 4 → Fin s) :
      DifferentiableAt ℝ (fun v => ∫ q in momentumBox, condMeanSymbol b i m v t q k * w k q) ν := by
    have hA := referenceChain_integrable_alias_cov (b := b) i
      (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2) ⟨le_rfl, zero_le_one⟩ k
    have hh := integral_hasDeriv (F := fun v q => condMeanSymbol b i m v t q k * w k q)
      (D := fun v q => meanSlope b i m v t q k * w k q)
      (M := fun q => 2080 * refSymbol b i 1 0 (aliasMomentum s q k)) hν
      (fun _ => by unfold condMeanSymbol; fun_prop) (by unfold meanSlope; dsimp only; fun_prop)
      ((referenceChainSymbolsIntegrable b m hν ht).2.2.2.2 i hi k |>.mul_bdd
        (hw k).aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _))
      (hA.const_mul _)
      (fun q hq h0 v hv => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (meanSlope_le i m hv ht (omega_pos_on_box hq h0) k))
      (fun q hq h0 v hv =>
        (mean_hasDeriv i m ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hv.1) ht.1
          (omega_pos_on_box hq h0) k).mul_const (w k q))
    exact hh.differentiableAt
  have hh := (DifferentiableAt.fun_sum (u := Finset.univ) (fun k _ => hd k)).const_mul
    ((2 * Real.pi)⁻¹ ^ 4 * (((b : ℝ) ^ (m - i)) ^ 3)⁻¹)
  have hn : Set.Icc (1 / 4 : ℝ) 3 ∈ 𝓝 ν :=
    Icc_mem_nhds ((by norm_num : (1 / 4 : ℝ) < 1 / 2).trans_le hν.1)
      (hν.2.trans_lt (by norm_num))
  apply hh.congr_of_eventuallyEq
  filter_upwards [hn] with v hv
  unfold condMeanZ4
  rw [integral_finsetSum _ (fun k _ => hi' hv k)]

end Phi44.Proofs.RefZ4Stiffness
