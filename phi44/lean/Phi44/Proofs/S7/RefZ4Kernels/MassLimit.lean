module

public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The mass-zero Fourier integrals

The integrable majorants for the limit in paper line 790 come from the mass-zero
alias covariances. For the Woodbury term, the denominator controls the product
of the two alias covariances, as in the integrability proof at fixed mass.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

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

private theorem cov_le_zero_mass {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    refSymbol b m ν t q ≤ refSymbol b m ν 0 q := by
  unfold refSymbol
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro k _
  exact div_le_div_of_nonneg_left (sq_nonneg _) (aliasA_pos hν le_rfl hω k) (by
    unfold aliasA
    linarith only [ht])

private theorem continuousAt_cov_mass {b : ℕ} [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : 0 < ν) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    ContinuousAt (fun t => refSymbol b m ν t q) 0 := by
  unfold refSymbol
  apply continuousAt_const.add
  have h (k : Fin 4 → Fin (b ^ m)) :
      ContinuousAt (fun t => aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k) 0 :=
    continuousAt_const.div (by unfold aliasA; fun_prop) (aliasA_pos hν le_rfl hω k).ne'
  exact tendsto_finsetSum _ (fun k _ => (h k).tendsto)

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

/-- The covariance symbol is strictly positive at every real momentum for positive mass. -/
public theorem refZ4_cov_pos {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) : 0 < refSymbol b m ν t q := by
  cases m with
  | zero =>
    rw [cov_level_zero]
    have hB : 0 ≤ 1 - omegaSymbol q / 64 := by linarith only [omega_le q]
    exact inv_pos.mpr (add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hν (omega_nonneg q)) hB) ht)
  | succ m =>
    have hτ : 1 ≤ tau b (m + 1) := by
      simpa only [tau, pow_zero] using Finset.single_le_sum
        (f := fun j : ℕ => (((b : ℝ) ^ 2)⁻¹) ^ j)
        (fun j _ => by positivity) (show 0 ∈ Finset.range (m + 1) by simp)
    apply (zero_lt_one.trans_le hτ).trans_le
    unfold refSymbol
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro k _
    apply div_nonneg (sq_nonneg _)
    have hB : 0 ≤ 1 - omegaSymbol (aliasMomentum (b ^ (m + 1)) q k) / 64 := by
      linarith only [omega_le (aliasMomentum (b ^ (m + 1)) q k)]
    unfold aliasA
    exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hν (sq_nonneg _)) (omega_nonneg _)) hB) ht.le

private theorem inv_bound {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (q : Fin 4 → ℝ) :
    |(refSymbol b m ν t q)⁻¹| ≤ 44 := by
  have hν₀ : 0 ≤ ν := by linarith only [hν.1]
  cases m with
  | zero =>
    rw [cov_level_zero, inv_inv]
    have hB : 3 / 4 ≤ 1 - omegaSymbol q / 64 := by linarith only [omega_le q]
    have hn : 0 ≤ ν * omegaSymbol q := mul_nonneg hν₀ (omega_nonneg q)
    rw [abs_of_nonneg (add_nonneg (div_nonneg hn (by linarith)) ht.1)]
    have hd : ν * omegaSymbol q / (1 - omegaSymbol q / 64) ≤ 43 := by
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

private theorem integral_mass_limit {F : ℝ → (Fin 4 → ℝ) → ℝ} {M : (Fin 4 → ℝ) → ℝ}
    (hmeas : ∀ t, Measurable (F t)) (hint : IntegrableOn M momentumBox)
    (hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ q ∈ momentumBox, q ≠ 0 → |F t q| ≤ M q)
    (hcont : ∀ q ∈ momentumBox, q ≠ 0 → ContinuousAt (fun t => F t q) 0)
    (w : (Fin 4 → ℝ) → ℝ) (hw : Measurable w) (hw₁ : ∀ q, |w q| ≤ 1) :
    Tendsto (fun t => ∫ q in momentumBox, F t q * w q) (𝓝[>] 0)
      (𝓝 (∫ q in momentumBox, F 0 q * w q)) := by
  apply tendsto_integral_filter_of_dominated_convergence M
  · exact Eventually.of_forall fun t => ((hmeas t).mul hw).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards [ae_box] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw₁ q)).trans (hbound t ht q hq.1 hq.2)
  · exact hint
  · filter_upwards [ae_box] with q hq
    exact ((hcont q hq.1 hq.2).tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds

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

private theorem inv_tendsto_zero {b : ℕ} [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) :
    Tendsto (fun t => refInvZ4 b m ν t x) (𝓝[>] 0) (𝓝 (refInvZ4 b m ν 0 x)) := by
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have : IsFiniteMeasure ((volume : Measure (Fin 4 → ℝ)).restrict momentumBox) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt hc.measure_lt_top⟩
  have hν' : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  unfold refInvZ4
  apply Tendsto.const_mul
  refine integral_mass_limit (F := fun t q => (refSymbol b m ν t q)⁻¹)
    (M := fun _ => 44) (fun _ => by fun_prop) (integrable_const _) ?_ ?_ _ (by fun_prop)
    (fun _ => Real.abs_cos_le_one _)
  · exact fun t ht q _ _ => inv_bound m hν ⟨ht.1.le, ht.2⟩ q
  · intro q hq h0
    apply (continuousAt_cov_mass m hν' (omega_pos_on_box hq h0)).inv₀
    simpa only [alias_one] using
      referenceChain_refSymbolAlias_ne_zero (b := b) (s := 1) m hν.1 le_rfl hq h0 0

private theorem cov_tendsto_zero {b : ℕ} [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) :
    Tendsto (fun t => refCovKernelZ4 b m ν t x) (𝓝[>] 0) (𝓝 (refCovKernelZ4 b m ν 0 x)) := by
  have hν' : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  unfold refCovKernelZ4
  apply Tendsto.const_mul
  refine integral_mass_limit (F := fun t => refSymbol b m ν t)
    (M := refSymbol b m ν 0) (fun _ => by fun_prop)
    (referenceChainSymbolsIntegrable b m hν ⟨le_rfl, zero_le_one⟩).1 ?_ ?_ _
    (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  · intro t ht q hq h0
    rw [abs_of_nonneg (referenceChain_refSymbol_nonneg m hν'.le ht.1.le q)]
    exact cov_le_zero_mass m hν' ht.1.le (omega_pos_on_box hq h0)
  · exact fun _ hq h0 => continuousAt_cov_mass m hν' (omega_pos_on_box hq h0)

private theorem linkDenom_one_le {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (q : Fin 4 → ℝ) : 1 ≤ linkDenom b m ν t q :=
  (one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b))).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (referenceChain_refSymbol_nonneg m hν ht _)))

private theorem continuousAt_linkDenom {b : ℕ} [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : 0 < ν) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    ContinuousAt (fun t => linkDenom b m ν t q) 0 := by
  unfold linkDenom
  apply continuousAt_const.add
  exact tendsto_finsetSum _ fun k _ =>
    (continuousAt_const.mul (continuousAt_cov_mass m hν (omega_pos_alias hω k))).tendsto

private theorem link_tendsto_zero {b : ℕ} [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : Site) :
    Tendsto (fun t => refJZ4 b m ν t x y) (𝓝[>] 0) (𝓝 (refJZ4 b m ν 0 x y)) := by
  have hν' : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  let w (k : Fin 4 → Fin b) (q : Fin 4 → ℝ) :=
    Real.cos (∑ j, aliasMomentum b q k j * ((x j : ℝ) - b * (y j : ℝ)))
  have hm (t : ℝ) (k : Fin 4 → Fin b) : Measurable (fun q => linkSymbol b m ν t q k) := by
    unfold linkSymbol linkDenom
    fun_prop
  have hw (k : Fin 4 → Fin b) : Measurable (w k) := by unfold w; fun_prop
  have hlim (k : Fin 4 → Fin b) :
      Tendsto (fun t => ∫ q in momentumBox, linkSymbol b m ν t q k * w k q) (𝓝[>] 0)
        (𝓝 (∫ q in momentumBox, linkSymbol b m ν 0 q k * w k q)) := by
    refine integral_mass_limit (F := fun t q => linkSymbol b m ν t q k)
      (M := fun q => refSymbol b m ν 0 (aliasMomentum b q k)) (fun t => hm t k)
      (referenceChain_integrable_alias_cov m hν ⟨le_rfl, zero_le_one⟩ k) ?_ ?_ _
      (hw k) (fun _ => Real.abs_cos_le_one _)
    · intro t ht q hq h0
      have ha := referenceChain_refSymbol_nonneg (b := b) m hν'.le ht.1.le (aliasMomentum b q k)
      have hd := linkDenom_one_le (b := b) m hν'.le ht.1.le q
      rw [linkSymbol, abs_div, abs_mul, abs_of_nonneg ha, abs_of_nonneg (zero_le_one.trans hd)]
      exact ((div_le_self (mul_nonneg (abs_nonneg _) ha) hd).trans
        (mul_le_of_le_one_left ha (filter_bound q k))).trans
        (cov_le_zero_mass m hν' ht.1.le (omega_pos_alias (omega_pos_on_box hq h0) k))
    · intro q hq h0
      have hω := omega_pos_on_box hq h0
      unfold linkSymbol
      exact (continuousAt_const.mul (continuousAt_cov_mass m hν' (omega_pos_alias hω k))).div
        (continuousAt_linkDenom m hν' hω)
        (zero_lt_one.trans_le (linkDenom_one_le m hν'.le le_rfl q)).ne'
  have he {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      refJZ4 b m ν t x y = (2 * Real.pi)⁻¹ ^ 4 * (b : ℝ)⁻¹ *
        ∑ k : Fin 4 → Fin b, ∫ q in momentumBox, linkSymbol b m ν t q k * w k q := by
    unfold refJZ4
    congr 1
    apply integral_finsetSum
    intro k _
    exact ((referenceChainSymbolsIntegrable b m hν ht).2.2.2.1 k).mul_bdd
      (hw k).aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  rw [he ⟨le_rfl, zero_le_one⟩]
  apply Tendsto.congr' _ ((tendsto_finsetSum _ fun k _ => hlim k).const_mul _)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using (he ⟨ht.1.le, ht.2⟩).symm

private theorem gamma_le_covariances {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (q : Fin 4 → ℝ) (k l : Fin 4 → Fin b) :
    |gammaSymbol b m ν t q k l| ≤
      refSymbol b m ν t (aliasMomentum b q k) + refSymbol b m ν t (aliasMomentum b q k) +
        refSymbol b m ν t (aliasMomentum b q l) := by
  classical
  let a := fun j => refSymbol b m ν t (aliasMomentum b q j)
  let f := aliasF b q
  let D := linkDenom b m ν t q
  have ha (j) : 0 ≤ a j := referenceChain_refSymbol_nonneg m hν ht _
  have hm (j) : f j ^ 2 * a j ≤ D :=
    (Finset.single_le_sum (f := fun j => f j ^ 2 * a j)
      (fun r _ => mul_nonneg (sq_nonneg _) (ha r)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hd : 0 < D := zero_lt_one.trans_le (linkDenom_one_le m hν ht q)
  have hc : |f k * f l * a k * a l / D| ≤ a k + a l := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ha k), abs_of_nonneg (ha l), abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    have h₁ := mul_le_mul_of_nonneg_left (hm k) (ha l)
    have h₂ := mul_le_mul_of_nonneg_left (hm l) (ha k)
    have hs := mul_nonneg (sq_nonneg (|f k| - |f l|)) (mul_nonneg (ha k) (ha l))
    have he : (|f k| - |f l|) ^ 2 * (a k * a l) =
        f k ^ 2 * a k * a l + f l ^ 2 * a l * a k - 2 * (|f k| * |f l| * a k * a l) := by
      rw [sub_sq, sq_abs, sq_abs]
      ring
    rw [he] at hs
    nlinarith only [h₁, h₂, hs, mul_nonneg (add_nonneg (ha k) (ha l)) hd.le]
  have hdiag : |if k = l then a k else 0| ≤ a k := by
    split_ifs
    · exact (abs_of_nonneg (ha k)).le
    · simpa only [abs_zero] using ha k
  unfold gammaSymbol
  exact (abs_sub _ _).trans ((add_le_add hdiag hc).trans_eq (add_assoc _ _ _).symm)

private theorem gamma_tendsto_zero {b : ℕ} [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : Site) :
    Tendsto (fun t => refGammaZ4 b m ν t x y) (𝓝[>] 0) (𝓝 (refGammaZ4 b m ν 0 x y)) := by
  classical
  have hν' : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  let w (k l : Fin 4 → Fin b) (q : Fin 4 → ℝ) :=
    Real.cos (∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q l j * (y j : ℝ)))
  let A (k : Fin 4 → Fin b) (q : Fin 4 → ℝ) := refSymbol b m ν 0 (aliasMomentum b q k)
  have hA (k) : IntegrableOn (A k) momentumBox :=
    referenceChain_integrable_alias_cov m hν ⟨le_rfl, zero_le_one⟩ k
  have hw (k l : Fin 4 → Fin b) : Measurable (w k l) := by unfold w; fun_prop
  have hlim (k l : Fin 4 → Fin b) :
      Tendsto (fun t => ∫ q in momentumBox, gammaSymbol b m ν t q k l * w k l q) (𝓝[>] 0)
        (𝓝 (∫ q in momentumBox, gammaSymbol b m ν 0 q k l * w k l q)) := by
    refine integral_mass_limit (F := fun t q => gammaSymbol b m ν t q k l)
      (M := fun q => A k q + A k q + A l q) ?_ (((hA k).add (hA k)).add (hA l)) ?_ ?_ _
      (hw k l) (fun _ => Real.abs_cos_le_one _)
    · intro t
      by_cases h : k = l <;> simp only [gammaSymbol, h, ↓reduceIte, linkDenom] <;> fun_prop
    · intro t ht q hq h0
      have hk := cov_le_zero_mass (b := b) m hν' ht.1.le (omega_pos_alias (omega_pos_on_box hq h0) k)
      have hl := cov_le_zero_mass (b := b) m hν' ht.1.le (omega_pos_alias (omega_pos_on_box hq h0) l)
      exact (gamma_le_covariances m hν'.le ht.1.le q k l).trans (add_le_add (add_le_add hk hk) hl)
    · intro q hq h0
      have hω := omega_pos_on_box hq h0
      have hk := continuousAt_cov_mass (b := b) m hν' (omega_pos_alias hω k)
      have hl := continuousAt_cov_mass (b := b) m hν' (omega_pos_alias hω l)
      unfold gammaSymbol
      have hd : ContinuousAt (fun t => if k = l then refSymbol b m ν t (aliasMomentum b q k) else 0) 0 := by
        by_cases h : k = l
        · simpa only [h, ↓reduceIte] using hk
        · simpa only [h, ↓reduceIte] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0)
      exact hd.sub (((continuousAt_const.mul hk).mul hl).div (continuousAt_linkDenom m hν' hω)
        (zero_lt_one.trans_le (linkDenom_one_le m hν'.le le_rfl q)).ne')
  have he {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      refGammaZ4 b m ν t x y = (2 * Real.pi)⁻¹ ^ 4 * ((b : ℝ) ^ 4)⁻¹ *
        ∑ k : Fin 4 → Fin b, ∑ l : Fin 4 → Fin b,
          ∫ q in momentumBox, gammaSymbol b m ν t q k l * w k l q := by
    unfold refGammaZ4
    congr 1
    have hi (k l : Fin 4 → Fin b) :
        IntegrableOn (fun q => gammaSymbol b m ν t q k l * w k l q) momentumBox :=
      ((referenceChainSymbolsIntegrable b m hν ht).2.2.1 k l).mul_bdd
        (hw k l).aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hi k l))]
    exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ (fun l _ => hi k l)
  rw [he ⟨le_rfl, zero_le_one⟩]
  apply Tendsto.congr' _ ((tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun l _ => hlim k l).const_mul _)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using (he ⟨ht.1.le, ht.2⟩).symm

private theorem mean_tendsto_zero {b : ℕ} [NeZero b] (i m : ℕ) (hi : i ≤ m) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : Site) :
    Tendsto (fun t => condMeanZ4 b i m ν t x y) (𝓝[>] 0) (𝓝 (condMeanZ4 b i m ν 0 x y)) := by
  have hν' : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  let s := b ^ (m - i)
  let d := ((b : ℝ) ^ (m - i)) ^ 2
  let w (k : Fin 4 → Fin s) (q : Fin 4 → ℝ) :=
    Real.cos (∑ j, aliasMomentum s q k j * ((x j : ℝ) - (s : ℝ) * (y j : ℝ)))
  let A (k : Fin 4 → Fin s) (q : Fin 4 → ℝ) := refSymbol b i ν 0 (aliasMomentum s q k)
  have hw (k : Fin 4 → Fin s) : Measurable (w k) := by unfold w; fun_prop
  have hlim (k : Fin 4 → Fin s) :
      Tendsto (fun t => ∫ q in momentumBox, condMeanSymbol b i m ν t q k * w k q) (𝓝[>] 0)
        (𝓝 (∫ q in momentumBox, condMeanSymbol b i m ν 0 q k * w k q)) := by
    have hA : IntegrableOn (A k) momentumBox :=
      referenceChain_integrable_alias_cov i hν ⟨le_rfl, zero_le_one⟩ k
    refine integral_mass_limit (F := fun t q => condMeanSymbol b i m ν t q k)
      (M := fun q => 44 * A k q) (fun t => by unfold condMeanSymbol; fun_prop)
      (hA.const_mul _) ?_ ?_ _ (hw k) (fun _ => Real.abs_cos_le_one _)
    · intro t ht q hq h0
      have ht' : 0 ≤ t / d := div_nonneg ht.1.le (sq_nonneg _)
      have ha := referenceChain_refSymbol_nonneg (b := b) i hν'.le ht' (aliasMomentum s q k)
      have hb := cov_le_zero_mass (b := b) i hν' ht' (omega_pos_alias (omega_pos_on_box hq h0) k)
      unfold condMeanSymbol
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg ha]
      exact (mul_le_mul ((mul_le_of_le_one_left ha (filter_bound q k)).trans hb)
        (inv_bound m hν ⟨ht.1.le, ht.2⟩ q) (abs_nonneg _) (ha.trans hb)).trans_eq (mul_comm _ _)
    · intro q hq h0
      have hω := omega_pos_on_box hq h0
      have hn : refSymbol b m ν 0 q ≠ 0 := by
        simpa only [alias_one] using
          referenceChain_refSymbolAlias_ne_zero (b := b) (s := 1) m hν.1 le_rfl hq h0 0
      have hC := continuousAt_cov_mass (b := b) i hν' (omega_pos_alias hω k)
      have hscale : ContinuousAt (fun t : ℝ => t / d) 0 := by fun_prop
      have hscaled : ContinuousAt (fun t => refSymbol b i ν (t / d) (aliasMomentum s q k)) 0 := by
        have hscale' : Tendsto (fun t : ℝ => t / d) (𝓝 0) (𝓝 0) := by
          simpa only [zero_div] using hscale.tendsto
        simpa only [Function.comp_def, ContinuousAt, zero_div] using hC.tendsto.comp hscale' 
      exact (continuousAt_const.mul hscaled).div (continuousAt_cov_mass m hν' hω) hn
  have he {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      condMeanZ4 b i m ν t x y = (2 * Real.pi)⁻¹ ^ 4 * (((b : ℝ) ^ (m - i)) ^ 3)⁻¹ *
        ∑ k : Fin 4 → Fin s, ∫ q in momentumBox, condMeanSymbol b i m ν t q k * w k q := by
    unfold condMeanZ4
    congr 1
    apply integral_finsetSum
    intro k _
    exact ((referenceChainSymbolsIntegrable b m hν ht).2.2.2.2 i hi k).mul_bdd
      (hw k).aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  rw [he ⟨le_rfl, zero_le_one⟩]
  apply Tendsto.congr' _ ((tendsto_finsetSum _ fun k _ => hlim k).const_mul _)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using (he ⟨ht.1.le, ht.2⟩).symm

/-- All five types of Fourier kernels tend to their mass-zero integrals. -/
public theorem refZ4_kernels_massLimit (b : ℕ) [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : Site) :
    Tendsto (fun t => refCovKernelZ4 b m ν t x) (𝓝[>] 0) (𝓝 (refCovKernelZ4 b m ν 0 x)) ∧
    Tendsto (fun t => refInvZ4 b m ν t x) (𝓝[>] 0) (𝓝 (refInvZ4 b m ν 0 x)) ∧
    Tendsto (fun t => refGammaZ4 b m ν t x y) (𝓝[>] 0) (𝓝 (refGammaZ4 b m ν 0 x y)) ∧
    Tendsto (fun t => refJZ4 b m ν t x y) (𝓝[>] 0) (𝓝 (refJZ4 b m ν 0 x y)) ∧
    ∀ i ≤ m, Tendsto (fun t => condMeanZ4 b i m ν t x y) (𝓝[>] 0) (𝓝 (condMeanZ4 b i m ν 0 x y)) :=
  ⟨cov_tendsto_zero m hν x, inv_tendsto_zero m hν x, gamma_tendsto_zero m hν x y,
    link_tendsto_zero m hν x y, fun i hi => mean_tendsto_zero i m hi hν x y⟩

end Phi44.Proofs
