module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Defs.S8a.StepObjectsZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.S7.RefZ4Kernels.Fourier
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mass differentiation and continuity of the lattice symbols

The momentum origin is removed only under the integral. The regularized
symbols provide the continuous parameter dependence up to zero mass.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Phi44.Proofs.Z4Kernels

private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p j)))

private theorem omega_le_sixteen (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num

private theorem dispersion_sine (x : ℝ) : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith only [h, Real.sin_sq_add_cos_sq (x / 2)]

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

private theorem omega_alias_lower {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : omegaSymbol q ≤ (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) := by
  rw [omegaSymbol, omegaSymbol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let p := aliasMomentum s q k j
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have he : (s : ℝ) * p = q j + (k j : ℕ) * (2 * Real.pi) := by
    dsimp [p, aliasMomentum]
    field_simp
  have hcos : Real.cos ((s : ℝ) * p) = Real.cos (q j) := by
    rw [he, Real.cos_add_nat_mul_two_pi]
  rw [← hcos, dispersion_sine, dispersion_sine]
  have h := abs_sin_nat_mul s (p / 2)
  rw [show (s : ℝ) * (p / 2) = ((s : ℝ) * p) / 2 by ring] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  change _ ≤ (s : ℝ) ^ 2 * (4 * Real.sin (p / 2) ^ 2)
  nlinarith only [hsq]

private theorem norm_sq_le_dispersion {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    ‖q‖ ^ 2 ≤ 4 * omegaSymbol q := by
  have hcoord (j : Fin 4) : |q j| ^ 2 ≤ 4 * omegaSymbol q := by
    have ha : |q j| ≤ Real.pi := abs_le.mpr (hq j (Set.mem_univ _))
    have hj := Real.cos_le_one_sub_mul_cos_sq ha
    have hπ : Real.pi ^ 2 ≤ 16 := by
      nlinarith only [Real.pi_pos, Real.pi_le_four, sq_nonneg (Real.pi - 4)]
    have hsum : 2 * (1 - Real.cos (q j)) ≤ omegaSymbol q :=
      Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
        (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
        (Finset.mem_univ j)
    rw [sq_abs]
    have hq' : q j ^ 2 ≤ (Real.pi ^ 2) * (1 - Real.cos (q j)) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hh := (le_sub_iff_add_le.mp hj)
      have hd : 2 / Real.pi ^ 2 * q j ^ 2 ≤ 1 - Real.cos (q j) := by linarith only [hh]
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at hd
      linarith only [hd]
    have hprod := mul_le_mul_of_nonneg_right hπ (sub_nonneg.mpr (Real.cos_le_one (q j)))
    linarith only [hq', hprod, hsum]
  have hn := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (4 * omegaSymbol q))).2
    fun j => by
      rw [Real.norm_eq_abs]
      exact (Real.le_sqrt (abs_nonneg _) (by positivity [omega_nonneg q])).2 (hcoord j)
  exact (pow_le_pow_left₀ (norm_nonneg q) hn 2).trans_eq
    (Real.sq_sqrt (by positivity [omega_nonneg q]))

private theorem aliasA_lower {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) : (omegaSymbol q + t) / 2 ≤ aliasA s ν t q k := by
  let w := omegaSymbol (aliasMomentum s q k)
  have hw : 0 ≤ w := omega_nonneg _
  have hB : 0 < 1 - w / 64 := by linarith only [omega_le_sixteen (aliasMomentum s q k)]
  have hνpos : 0 ≤ ν := by linarith
  have hνw : omegaSymbol q / 2 ≤ ν * (s : ℝ) ^ 2 * w := by
    calc
      _ ≤ (1 / 2 : ℝ) * ((s : ℝ) ^ 2 * w) := by linarith only [omega_alias_lower q k]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hν (mul_nonneg (sq_nonneg _) hw)
  have hdiv : ν * (s : ℝ) ^ 2 * w ≤ ν * (s : ℝ) ^ 2 * w / (1 - w / 64) :=
    (le_div_iff₀ hB).mpr (mul_le_of_le_one_right (by positivity) (by linarith))
  change _ ≤ ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t
  linarith only [hνw, hdiv, ht]

@[fun_prop] private theorem measurable_aliasFactor (s : ℕ) : Measurable (aliasFactor s) := by
  unfold aliasFactor
  apply Measurable.ite
  · exact MeasurableSet.preimage (measurableSet_singleton 0) (by fun_prop)
  · fun_prop
  · fun_prop

@[fun_prop] private theorem measurable_aliasMomentum (s : ℕ) (k : Fin 4 → Fin s) :
    Measurable (fun q => aliasMomentum s q k) := by
  apply Measurable.of_eval
  intro j
  unfold aliasMomentum
  fun_prop

@[fun_prop] private theorem measurable_omegaSymbol : Measurable omegaSymbol := by
  unfold omegaSymbol
  fun_prop

@[fun_prop] private theorem measurable_aliasF (s : ℕ) (k : Fin 4 → Fin s) :
    Measurable (fun q => aliasF s q k) := by
  unfold aliasF
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_aliasFactor s).comp ((measurable_pi_apply j).comp (measurable_aliasMomentum s k))

@[fun_prop] private theorem measurable_refSymbol (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    Measurable (refSymbol b m ν t) := by
  unfold refSymbol aliasA
  fun_prop

private theorem isCompact_momentumBox : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc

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

private theorem energy_pos {s : ℕ} [NeZero s] {q : Fin 4 → ℝ} (hq : q ∈ momentumBox)
    (hq₀ : q ≠ 0) {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) (k : Fin 4 → Fin s) :
    0 < aliasA s ν t q k := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hq₀)
  have he := norm_sq_le_dispersion hq
  exact lt_of_lt_of_le (by linarith : 0 < (omegaSymbol q + t) / 2) (aliasA_lower q k hν ht)

private noncomputable def slopeSymbol (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) :
    ℝ := ∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν t q k ^ 2

private theorem invSymbol_hasDeriv {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (q : Fin 4 → ℝ) (hA : ∀ k, 0 < aliasA (b ^ m) ν t q k) (hD : 0 < refSymbolD b m ν t q) :
    HasDerivAt (fun u => (refSymbol b m ν u q)⁻¹) (slopeSymbol b m ν t q) t := by
  have hC : refSymbol b m ν t q ≠ 0 := by
    intro hz
    exact hD.ne' (by rw [refSymbolD_eq b m ν t q (hA 0).ne', hz, mul_zero])
  have hd : HasDerivAt (fun u => refSymbol b m ν u q)
      (-(∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k ^ 2)) t := by
    unfold refSymbol
    rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro k _
    have ha : HasDerivAt (fun u => aliasA (b ^ m) ν u q k) 1 t := by
      unfold aliasA
      exact (hasDerivAt_id t).const_add _
    convert (hasDerivAt_const t (aliasF (b ^ m) q k ^ 2)).div ha (hA k).ne' using 1
    ring
  have hi := hd.inv hC
  change HasDerivAt (fun u => (refSymbol b m ν u q)⁻¹) _ t at hi
  convert hi using 1
  simp only [slopeSymbol, neg_neg, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [jhatSymbol_eq b m ν t q k (hA 0).ne', refSymbolD_eq b m ν t q (hA 0).ne']
  field_simp [(hA 0).ne', (hA k).ne', hC]

private theorem slope_bound {b : ℕ} [NeZero b] (m : ℕ) {ν t C : ℝ} {q : Fin 4 → ℝ}
    (hC : 0 ≤ C)
    (h : ∑ k : Fin 4 → Fin (b ^ m),
      (|jhatSymbol b m ν t q k| + |deriv (fun u => jhatSymbol b m ν u q k) t|) ≤ C) :
    ‖slopeSymbol b m ν t q‖ ≤ C ^ 2 := by
  have hs : ∑ k : Fin 4 → Fin (b ^ m), |jhatSymbol b m ν t q k| ≤ C :=
    (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (abs_nonneg _)).trans h
  have hk (k : Fin 4 → Fin (b ^ m)) : |jhatSymbol b m ν t q k| ≤ C :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (jhatSymbol b m ν t q j))
      (Finset.mem_univ k)).trans hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), slopeSymbol]
  calc
    _ ≤ ∑ k : Fin 4 → Fin (b ^ m), C * |jhatSymbol b m ν t q k| :=
      Finset.sum_le_sum fun k _ => by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (hk k) (abs_nonneg _)
    _ ≤ C ^ 2 := by rw [← Finset.mul_sum, sq]; exact mul_le_mul_of_nonneg_left hs hC

private theorem measurable_slopeSymbol (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    Measurable (slopeSymbol b m ν t) := by
  have ha (k : Fin 4 → Fin (b ^ m)) : Measurable (fun q => aliasA (b ^ m) ν t q k) := by
    unfold aliasA
    fun_prop
  have hd : Measurable (refSymbolD b m ν t) := by
    unfold refSymbolD
    fun_prop
  unfold slopeSymbol jhatSymbol
  apply Finset.measurable_sum
  intro k _
  split_ifs <;> fun_prop

private theorem measurable_phase (x : Site) : Measurable (fun q : Fin 4 → ℝ =>
    Real.cos (∑ j, q j * (x j : ℝ))) := by fun_prop

private theorem derivative_integral_on {F D : ℝ → (Fin 4 → ℝ) → ℝ} {K t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hF : ∀ u ∈ Icc (0 : ℝ) 1, IntegrableOn (F u) momentumBox)
    (hd : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox,
      ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun v => F v q) (D u q) (Icc 0 1) u ∧ ‖D u q‖ ≤ K) :
    HasDerivWithinAt (fun u => ∫ q in momentumBox, F u q) (∫ q in momentumBox, D t q)
      (Icc 0 1) t := by
  let μ := (volume : Measure (Fin 4 → ℝ)).restrict momentumBox
  have : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ _).trans_lt isCompact_momentumBox.measure_lt_top⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => K)
    (F := fun u q => slope (fun v => F v q) t u) ?_ ?_ (integrable_const _) ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [slope_def_module]
    exact (((hF u hu.1).sub (hF t ht)).const_mul _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [hd] with q hq
    have hut : u ≠ t := fun e => hu.2 (mem_singleton_iff.mpr e)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hq v hv).1) (fun v hv => (hq v hv).2) (convex_Icc 0 1) ht hu.1
    rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hut))).mpr h
  · exact hd.mono fun q hq => hasDerivWithinAt_iff_tendsto_slope.mp (hq t ht).1
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [slope_def_module, smul_eq_mul, integral_const_mul]
    rw [integral_sub (μ := μ) (hF u hu.1) (hF t ht)]

/-- The mass slope of the precision kernel is the Fourier integral of the squared aliases. -/
public theorem invDerivativeIntegral (h2 : ReferenceSymbols.Stmt) (h3 : GaussianReference.onZ4.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site) :
    refInvDerivTZ4 b m ν t x = (2 * Real.pi)⁻¹ ^ 4 * ∫ q in momentumBox,
      (∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν t q k ^ 2) * Real.cos (∑ j, q j * (x j : ℝ)) := by
  obtain ⟨c, hc, C, hC, hS⟩ := h2
  obtain ⟨_, _, _, _, hG⟩ := h3
  let w (q : Fin 4 → ℝ) := Real.cos (∑ j, q j * (x j : ℝ))
  have h := derivative_integral_on (F := fun u q => (refSymbol b m ν u q)⁻¹ * w q)
    (D := fun u q => slopeSymbol b m ν u q * w q) (K := C ^ 2) ht
    (fun u hu => ((hG b hb ho m ν hν u hu).1.2.1).mul_bdd
      (measurable_phase x).aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _))
    (ae_box.mono fun q ⟨hq, hq₀⟩ u hu => by
      have hh := (hS b hb ho m ν hν).2.1 u hu q hq
      refine ⟨((invSymbol_hasDeriv m q (energy_pos hq hq₀ hν.1 hu.1)
        (hc.trans_le hh.2.2.1)).mul_const (w q)).hasDerivWithinAt, ?_⟩
      rw [norm_mul, Real.norm_eq_abs (w q)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
        (slope_bound m hC.le hh.2.2.2.2))
  have h' := (h.const_mul ((2 * Real.pi)⁻¹ ^ 4)).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have hg := ((hG b hb ho m ν hν t ht).2.2.2.2.2.2.2.2.2.1 x 0).2
  rw [sub_zero] at hg
  rw [refInvDerivTZ4, hg.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht.1)]
  exact ((hg.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans h'

private theorem cov_le_base {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ} {q : Fin 4 → ℝ}
    (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) (hq : q ∈ momentumBox) (hq₀ : q ≠ 0) :
    refSymbol b m ν t q ≤ refSymbol b m (1 / 2) 0 q := by
  unfold refSymbol
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro k _
  have hp := energy_pos hq hq₀ (s := b ^ m) le_rfl le_rfl k
  apply div_le_div_of_nonneg_left (sq_nonneg _) hp
  have hw := omega_nonneg (aliasMomentum (b ^ m) q k)
  have hB : 0 ≤ 1 - omegaSymbol (aliasMomentum (b ^ m) q k) / 64 := by
    linarith only [omega_le_sixteen (aliasMomentum (b ^ m) q k)]
  unfold aliasA
  rw [add_zero]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν (sq_nonneg _)) hw) hB).trans
    (le_add_of_nonneg_right ht)

private theorem continuous_integral_on {F : (ℝ × ℝ) → (Fin 4 → ℝ) → ℝ} {M : (Fin 4 → ℝ) → ℝ}
    {s : Set (ℝ × ℝ)} (hF : ∀ p ∈ s, AEStronglyMeasurable (F p) (volume.restrict momentumBox))
    (hM : IntegrableOn M momentumBox)
    (hb : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox, ∀ p ∈ s, ‖F p q‖ ≤ M q)
    (hc : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox, ContinuousOn (fun p => F p q) s) :
    ContinuousOn (fun p => ∫ q in momentumBox, F p q) s := by
  intro p hp
  apply tendsto_integral_filter_of_dominated_convergence M _ _ hM (hc.mono fun q hq => hq p hp)
  · filter_upwards [self_mem_nhdsWithin] with u hu using hF u hu
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact hb.mono fun q hq => hq u hu

/-- All three reference kernels are jointly continuous in stiffness and mass. -/
public theorem kernelsContinuous (h2 : ReferenceSymbols.Stmt) (h3 : GaussianReference.onZ4.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) (x : Site) :
    ContinuousOn (fun p : ℝ × ℝ => refCovKernelZ4 b m p.1 p.2 x) (Icc (1 / 2) 2 ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => refInvZ4 b m p.1 p.2 x) (Icc (1 / 2) 2 ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => refInvDerivTZ4 b m p.1 p.2 x) (Icc (1 / 2) 2 ×ˢ Icc 0 1) := by
  obtain ⟨c, hc, C, hC, hS⟩ := h2
  obtain ⟨a, ha, K, hK, hG⟩ := h3
  let w (q : Fin 4 → ℝ) := Real.cos (∑ j, q j * (x j : ℝ))
  have hmeas : AEStronglyMeasurable w (volume.restrict momentumBox) :=
    (measurable_phase x).aestronglyMeasurable
  have hbase : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have : IsFiniteMeasure ((volume : Measure (Fin 4 → ℝ)).restrict momentumBox) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt isCompact_momentumBox.measure_lt_top⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold refCovKernelZ4
    apply ContinuousOn.const_mul
    apply continuous_integral_on
      (M := refSymbol b m (1 / 2) 0)
      (fun p _ => (measurable_refSymbol b m p.1 p.2).aestronglyMeasurable.mul hmeas)
      ((hG b hb ho m (1 / 2) hbase 0 hz).1.1)
    · filter_upwards [ae_box] with q ⟨hq, hq₀⟩ p hp
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (w q), Real.norm_eq_abs (refSymbol b m p.1 p.2 q),
        abs_of_nonneg (referenceChain_refSymbol_nonneg m (by linarith only [hp.1.1]) hp.2.1 q)]
      exact (mul_le_of_le_one_right (referenceChain_refSymbol_nonneg m
        (by linarith only [hp.1.1]) hp.2.1 q) (Real.abs_cos_le_one _)).trans
          (cov_le_base m hp.1.1 hp.2.1 hq hq₀)
    · filter_upwards [ae_box] with q ⟨hq, hq₀⟩ p hp
      exact (((hS b hb ho m p.1 hp.1).1 p.2 hp.2 q hq (Or.inr hq₀)).1.continuousAt
        |>.mul continuousAt_const).continuousWithinAt
  · unfold refInvZ4
    apply ContinuousOn.const_mul
    apply continuous_integral_on (M := fun _ => K * 17)
      (fun p _ => (measurable_refSymbol b m p.1 p.2).inv.aestronglyMeasurable.mul hmeas)
      (integrable_const _)
    · filter_upwards [ae_box] with q ⟨hq, hq₀⟩ p hp
      have hn := inv_nonneg.mpr (referenceChain_refSymbol_nonneg (b := b) m
        (by linarith only [hp.1.1]) hp.2.1 q)
      have h := ((hG b hb ho m p.1 hp.1 p.2 hp.2).2.2.2.1 q hq (Or.inr hq₀)).2
      rw [Pi.mul_apply, Pi.inv_apply, norm_mul, Real.norm_eq_abs (w q), Real.norm_eq_abs ((refSymbol b m p.1 p.2 q)⁻¹), abs_of_nonneg hn]
      exact ((mul_le_of_le_one_right hn (Real.abs_cos_le_one _)).trans h).trans
        (mul_le_mul_of_nonneg_left (by linarith only [omega_le_sixteen q, hp.2.2]) hK.le)
    · filter_upwards [ae_box] with q ⟨hq, hq₀⟩ p hp
      have hD := (hS b hb ho m p.1 hp.1).2.1 p.2 hp.2 q hq
      have hn : refSymbol b m p.1 p.2 q ≠ 0 := by
        intro he
        exact (hc.trans_le hD.2.2.1).ne' (by rw [refSymbolD_eq b m p.1 p.2 q
          (energy_pos hq hq₀ hp.1.1 hp.2.1 0).ne', he, mul_zero])
      exact ((((hS b hb ho m p.1 hp.1).1 p.2 hp.2 q hq (Or.inr hq₀)).1.continuousAt.inv₀ hn).mul
        continuousAt_const).continuousWithinAt
  · have hh : ContinuousOn (fun p : ℝ × ℝ => ∫ q in momentumBox, slopeSymbol b m p.1 p.2 q * w q)
        (Icc (1 / 2) 2 ×ˢ Icc 0 1) := by
      apply continuous_integral_on (M := fun _ => C ^ 2)
        (fun p _ => (measurable_slopeSymbol b m p.1 p.2).aestronglyMeasurable.mul hmeas)
        (integrable_const _)
      · filter_upwards [ae_box] with q ⟨hq, _⟩ p hp
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (w q)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
          (slope_bound m hC.le ((hS b hb ho m p.1 hp.1).2.1 p.2 hp.2 q hq).2.2.2.2)
      · filter_upwards [ae_box] with q ⟨hq, _⟩
        apply ContinuousOn.mul _ continuousOn_const
        unfold slopeSymbol
        apply continuousOn_finsetSum
        intro k _ p hp
        exact ((((hS b hb ho m p.1 hp.1).2.1 p.2 hp.2 q hq).2.1 k).continuousAt.pow 2).continuousWithinAt
    refine (hh.const_mul ((2 * Real.pi)⁻¹ ^ 4)).congr fun p hp => ?_
    exact invDerivativeIntegral ⟨c, hc, C, hC, hS⟩ ⟨a, ha, K, hK, hG⟩ hb ho m hp.1 hp.2 x

/-- At positive mass the regularized precision and its slope are continuous on
the full momentum space and agree with the reciprocal symbol and its derivative. -/
public theorem positiveMassSymbols {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    Continuous (fun q => (refSymbol b m ν t q)⁻¹) ∧
    Continuous (fun q => ∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν t q k ^ 2) ∧
    ∀ q : Fin 4 → ℝ, (refSymbol b m ν t q)⁻¹ = aliasA (b ^ m) ν t q 0 / refSymbolD b m ν t q ∧
      deriv (fun u => (refSymbol b m ν u q)⁻¹) t =
        ∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν t q k ^ 2 := by
  have ha (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ m)) : 0 < aliasA (b ^ m) ν t q k := by
    have hw := omega_nonneg (aliasMomentum (b ^ m) q k)
    have hB : 0 ≤ 1 - omegaSymbol (aliasMomentum (b ^ m) q k) / 64 := by
      linarith only [omega_le_sixteen (aliasMomentum (b ^ m) q k)]
    unfold aliasA
    exact add_pos_of_nonneg_of_pos (by positivity) ht
  have hc := (RefZ4Fourier.covarianceData b ho m hν ht).1.1
  have hcov : Continuous (refSymbol b m ν t) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hc
  have hD (q : Fin 4 → ℝ) := refSymbolD_eq b m ν t q (ha q 0).ne'
  have hv (q : Fin 4 → ℝ) := refZ4_cov_pos (b := b) m hν ht q
  refine ⟨hcov.inv₀ (fun q => (hv q).ne'), ?_, fun q => ⟨?_, ?_⟩⟩
  · have hj (k : Fin 4 → Fin (b ^ m)) :
        (fun q => jhatSymbol b m ν t q k) = fun q => aliasF (b ^ m) q k /
          (aliasA (b ^ m) ν t q k * refSymbol b m ν t q) := by
      funext q
      rw [jhatSymbol_eq b m ν t q k (ha q 0).ne', hD q]
      field_simp [(ha q 0).ne', (ha q k).ne', (hv q).ne']
    apply continuous_finsetSum
    intro k _
    simp_rw [congrFun (hj k)]
    change Continuous (fun q => (aliasF (b ^ m) q k /
          (aliasA (b ^ m) ν t q k * refSymbol b m ν t q)) ^ 2)
    apply Continuous.pow
    apply Continuous.div _ _ (fun q => mul_ne_zero (ha q k).ne' (hv q).ne')
    · unfold aliasF
      apply continuous_finsetProd
      intro j _
      have hF : Continuous (aliasFactor (b ^ m)) := by
        have h : Continuous (fun x : ℝ => (referenceChainCenteredFactor (b ^ m) (x : ℂ)).re) := by
          unfold referenceChainCenteredFactor
          fun_prop
        simpa only [referenceChainCenteredFactor_ofReal _ ho.pow, Complex.ofReal_re] using h
      exact hF.comp (by unfold aliasMomentum; fun_prop)
    · apply Continuous.mul _ hcov
      have hw : Continuous (fun q => omegaSymbol (aliasMomentum (b ^ m) q k)) := by
        unfold omegaSymbol aliasMomentum
        fun_prop
      unfold aliasA
      exact ((continuous_const.mul hw).div (continuous_const.sub (hw.div_const _))
        (fun q => by
          change 1 - omegaSymbol (aliasMomentum (b ^ m) q k) / 64 ≠ 0
          linarith only [omega_le_sixteen (aliasMomentum (b ^ m) q k)])).add continuous_const
  · rw [hD q]
    field_simp [(ha q 0).ne', (hv q).ne']
  · exact (invSymbol_hasDeriv m q (ha q) (by rw [hD q]; exact mul_pos (ha q 0) (hv q))).deriv

end Phi44.Proofs.Z4Kernels
