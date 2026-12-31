module

public import Phi44.Defs.S7.ReferenceZ4
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
public import Phi44.Proofs.S7.RefZ4Kernels.Fourier
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier series of a conditional-mean row

Recover the folded momentum multiplier from the lattice row, using
absolute Fourier convergence as in paper lines 660 and 2150–2154.
-/

namespace Phi44.Proofs

open Complex MeasureTheory Set Filter
open scoped Pointwise Topology

private noncomputable def circleProjection (t : Fin 4 → ℝ) : UnitAddTorus (Fin 4) :=
  fun i => (t i : UnitAddCircle)

private theorem circleProjection_quotient : Topology.IsQuotientMap circleProjection := by
  let f : Fin 4 → ℝ → UnitAddCircle := fun _ t => (t : UnitAddCircle)
  have hf (i : Fin 4) : IsOpenQuotientMap (f i) :=
    ⟨Quotient.mk_surjective, AddCircle.continuous_mk' 1, QuotientAddGroup.isOpenMap_coe⟩
  exact (IsOpenQuotientMap.piMap hf).isQuotientMap

private theorem periodic_translate (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (t : Fin 4 → ℝ) (v : Site) :
    h (fun i => 2 * Real.pi * (t i + v i)) = h (fun i => 2 * Real.pi * t i) := by
  classical
  have hp' (q : Fin 4 → ℝ) (i : Fin 4) (m : ℤ) :
      h (Function.update q i (q i + (m : ℝ) * (2 * Real.pi))) = h q := by
    have H : Function.Periodic (fun u => h (Function.update q i u)) (2 * Real.pi) := by
      intro u
      simpa only [Function.update_self, Function.update_idem] using hp (Function.update q i u) i
    simpa only [Function.update_eq_self] using (H.int_mul m) (q i)
  have H (s : Finset (Fin 4)) :
      h (fun i => if i ∈ s then 2 * Real.pi * (t i + v i) else 2 * Real.pi * t i) =
        h (fun i => 2 * Real.pi * t i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert i s hi ih =>
      rw [← ih]
      convert hp' (fun k => if k ∈ s then 2 * Real.pi * (t k + v k) else 2 * Real.pi * t k) i (v i) using 2
      ext k
      by_cases hk : k = i
      · subst k
        simp only [Finset.mem_insert, true_or, ite_true, Function.update_self, hi, ite_false]
        ring
      · simp only [Finset.mem_insert, hk, false_or, Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using H Finset.univ

private noncomputable def periodicOnCircle (h : (Fin 4 → ℝ) → ℂ) : UnitAddTorus (Fin 4) → ℂ :=
  fun x => h ((2 * Real.pi) • (circleProjection_quotient.surjective.hasRightInverse.choose x))

private theorem periodicOnCircle_apply (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) (t : Fin 4 → ℝ) :
    periodicOnCircle h (circleProjection t) = h ((2 * Real.pi) • t) := by
  let u := circleProjection_quotient.surjective.hasRightInverse.choose (circleProjection t)
  have hu : circleProjection u = circleProjection t :=
    circleProjection_quotient.surjective.hasRightInverse.choose_spec _
  have hx (i : Fin 4) : ∃ n : ℤ, (n : ℝ) = u i - t i := by
    have hi : ((u i - t i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, show (u i : UnitAddCircle) = (t i : UnitAddCircle) from congrFun hu i, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hi
  choose v hv using hx
  have hu' : u = fun i => t i + v i := by ext i; rw [hv]; ring
  change h ((2 * Real.pi) • u) = _
  rw [hu']
  exact periodic_translate h hp t v

private theorem continuous_periodicOnCircle (h : (Fin 4 → ℝ) → ℂ) (hc : Continuous h)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q) :
    Continuous (periodicOnCircle h) := by
  apply circleProjection_quotient.continuous_iff.mpr
  simpa only [Function.comp_def, periodicOnCircle_apply h hp, Pi.smul_apply, id_eq] using hc.comp
    (continuous_id.const_smul (2 * Real.pi) : Continuous (fun t : Fin 4 → ℝ => (2 * Real.pi) • t))

private theorem mFourier_at_projection (w : Site) (t : Fin 4 → ℝ) :
    UnitAddTorus.mFourier w (circleProjection t) =
      exp (momentumDot ((2 * Real.pi) • t) w * I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, circleProjection, fourier_coe_apply,
    Complex.exp_sum, momentumDot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem periodicCoeff (h : (Fin 4 → ℝ) → ℂ)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (z : Site) : UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z) = fourierCoeff4 h z := by
  let a : Fin 4 → ℝ := fun _ => -(1 / 2)
  let F : (Fin 4 → ℝ) → ℂ := fun q => h q * exp (momentumDot q z * I)
  have hbox : {x : Fin 4 → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)} = Set.univ.pi
      (fun i => Ioc (a i) (-a i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioc, a]
    have ha' : -(1 / 2 : ℝ) + 1 = -(-(1 / 2)) := by norm_num
    simp only [ha']
  have hscale : (2 * Real.pi) • Icc a (-a) = brillouinZone := by
    have hp' : 0 < 2 * Real.pi := by positivity
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hp'.ne']
    change (a ≤ (2 * Real.pi)⁻¹ • x ∧ (2 * Real.pi)⁻¹ • x ≤ -a) ↔
      (∀ i, -Real.pi ≤ x i) ∧ (∀ i, x i ≤ Real.pi)
    simp only [Pi.le_def, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, a, inv_mul_eq_div]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨fun i => by have hi := (le_div_iff₀ hp').mp (hl i); linarith,
        fun i => by have hi := (div_le_iff₀ hp').mp (hu i); linarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨fun i => (le_div_iff₀ hp').mpr (by linarith [hl i]),
        fun i => (div_le_iff₀ hp').mpr (by linarith [hu i])⟩
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ a]
  simp only [neg_neg]
  change (∫ x in _, UnitAddTorus.mFourier z (circleProjection x) • periodicOnCircle h (circleProjection x)) = _
  simp_rw [mFourier_at_projection, periodicOnCircle_apply h hp, smul_eq_mul, mul_comm (exp _)]
  change (∫ x in _, F ((2 * Real.pi) • x)) = _
  have hbox' : Set.univ.pi (fun i => Ioc (a i) (-a i)) =ᵐ[volume] Icc a (-a) :=
    Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)
  rw [hbox, setIntegral_congr_set hbox',
    Measure.setIntegral_comp_smul_of_pos volume F _ (by positivity), hscale]
  simp only [Module.finrank_pi, Fintype.card_fin, fourierCoeff4, F, Complex.real_smul, inv_pow]

private theorem periodicFourier_inversion (h : (Fin 4 → ℝ) → ℂ) (hc : Continuous h)
    (hp : ∀ q k, h (Function.update q k (q k + 2 * Real.pi)) = h q)
    (hs : Summable (fun z : Site => ‖fourierCoeff4 h z‖)) (t : Fin 4 → ℝ) :
    HasSum (fun z : Site => fourierCoeff4 h z * exp (-(momentumDot ((2 * Real.pi) • t) z * I)))
      (h ((2 * Real.pi) • t)) := by
  let f : C(UnitAddTorus (Fin 4), ℂ) := ⟨periodicOnCircle h, continuous_periodicOnCircle h hc hp⟩
  have hs' : Summable (UnitAddTorus.mFourierCoeff f) := by
    apply (Equiv.neg Site).summable_iff.mp
    change Summable (fun z : Site => UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z))
    simpa only [periodicCoeff h hp] using hs.of_norm
  have H := ((Equiv.neg Site).hasSum_iff).mpr
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (circleProjection t))
  change HasSum (fun z : Site => UnitAddTorus.mFourierCoeff (periodicOnCircle h) (-z) •
    UnitAddTorus.mFourier (-z) (circleProjection t)) (periodicOnCircle h (circleProjection t)) at H
  rw [periodicOnCircle_apply h hp] at H
  refine H.congr_fun fun z => ?_
  rw [periodicCoeff h hp, mFourier_at_projection, smul_eq_mul]
  congr 2
  simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, neg_mul]


open RefZ4Fourier

private theorem coeff_re {F : (Fin 4 → ℝ) → ℂ} (hF : Continuous F) (z : Site) :
    (fourierCoeff4 F z).re = (2 * Real.pi)⁻¹ ^ 4 *
      ∫ q in momentumBox, (F q * phase q z).re := by
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hp : Continuous (fun q => phase q z) := by unfold phase momentumDot; fun_prop
  have hi : IntegrableOn (fun q => F q * phase q z) momentumBox :=
    (hF.mul hp).continuousOn.integrableOn_compact hc
  have he : brillouinZone = momentumBox := by rw [brillouinZone, momentumBox, Set.pi_univ_Icc]
  rw [fourierCoeff4, he, re_ofReal_mul]
  congr 1
  exact (integral_re hi).symm

private theorem phase_pair_re (p r : Fin 4 → ℝ) (x y : Site) (a : ℝ) :
    ((a : ℂ) * phase p x * phase r (-y)).re =
      a * Real.cos (∑ j, (p j * (x j : ℝ) - r j * (y j : ℝ))) := by
  rw [mul_assoc, re_ofReal_mul]
  unfold phase momentumDot
  rw [← exp_add, ← add_mul, ← ofReal_add, exp_ofReal_mul_I_re]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

private theorem phase_mean_re (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    (x y : Site) (a : ℝ) :
    ((a : ℂ) * phase (aliasMomentum s q k) x * phase q (-y)).re =
      a * Real.cos (∑ j, aliasMomentum s q k j * ((x j : ℝ) - (s : ℝ) * (y j : ℝ))) := by
  rw [← phase_fold s q k (-y), smul_neg, phase_pair_re]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_sub]

private theorem mean_coeff {b : ℕ} [NeZero b] (i m : ℕ) (ν t : ℝ) (x y z : Site)
    (hc : Continuous (meanMultiplier b i m ν t x y)) :
    (fourierCoeff4 (meanMultiplier b i m ν t x y) z).re =
      condMeanZ4 b i m ν t (x + ((b ^ (m - i) : ℕ) : ℤ) • z) y := by
  rw [coeff_re hc, condMeanZ4, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext q
  simp only [meanMultiplier, mul_assoc, ← ofReal_natCast, ← ofReal_pow, ← ofReal_inv,
    re_ofReal_mul, Finset.sum_mul, re_sum]
  rw [← Nat.cast_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← phase_mean_re (b ^ (m - i)) q k, phase_add, phase_fold]
  ring_nf
  rw [mul_comm _ ((condMeanSymbol b i m ν t q k : ℝ) : ℂ), re_ofReal_mul]

private theorem phase_neg_site (q : Fin 4 → ℝ) (x : Site) :
    phase q (-x) = phase (-q) x := by
  simp only [phase, momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul]

private theorem phase_conj (q : Fin 4 → ℝ) (x : Site) :
    star (phase q x) = phase (-q) x := by
  rw [← phase_neg_site]
  unfold phase momentumDot
  change (starRingEnd ℂ) (exp _) = _
  rw [← Complex.exp_conj]
  simp [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Complex.conj_I]

/-- At positive mass the Fourier series of the real conditional-mean row is
the real-coefficient part of the folded multiplier. -/
public theorem coef_condMean_row_fourier_pos (b : ℕ) [NeZero b] (hb : Odd b) (i m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x : Site) (q : Fin 4 → ℝ) :
    HasSum (fun y : Site => (condMeanZ4 b i m ν t x y : ℂ) * phase q y)
      ((meanMultiplier b i m ν t x 0 q + star (meanMultiplier b i m ν t x 0 (-q))) / 2) := by
  let M := meanMultiplier b i m ν t x 0
  obtain ⟨hc, hp, hs⟩ := meanData b hb i m hν ht x 0
  have inv (p : Fin 4 → ℝ) : HasSum (fun z : Site => fourierCoeff4 M z * phase (-p) z) (M p) := by
    let u : Fin 4 → ℝ := (2 * Real.pi)⁻¹ • p
    have hu : (2 * Real.pi) • u = p := by
      rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
    have h := periodicFourier_inversion M hc hp hs u
    rw [hu] at h
    simpa only [phase, momentumDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ofReal_neg,
      neg_mul] using h
  have hinv := (inv q).add ((inv (-q)).map (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.conjCLE.continuous)
  apply (Equiv.neg Site).hasSum_iff.mp
  refine (hinv.div_const (2 : ℂ)).congr_fun fun z => ?_
  change (condMeanZ4 b i m ν t x (-z) : ℂ) * phase q (-z) =
    (fourierCoeff4 M z * phase (-q) z + star (fourierCoeff4 M z * phase (- -q) z)) / 2
  rw [neg_neg, star_mul, phase_conj, mul_comm (phase (-q) z), ← add_mul, ← div_mul_eq_mul_div,
    ← phase_neg_site]
  have hc' (w : ℂ) : (w + star w) / 2 = (w.re : ℂ) := by
    change (w + (starRingEnd ℂ) w) / 2 = _
    apply Complex.ext <;> simp
  rw [hc']
  refine congrArg (fun r : ℝ => (r : ℂ) * phase q (-z)) ?_
  rw [mean_coeff i m ν t x 0 z hc]
  unfold condMeanZ4
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The level-zero row multiplier written with the removable zero-mass
values of the aliases. -/
@[expose] public noncomputable def coef_clearedMeanMultiplier (b : ℕ) [NeZero b]
    (m : ℕ) (ν t : ℝ) (x : Site) (q : Fin 4 → ℝ) : ℂ :=
  ((b : ℂ) ^ m)⁻¹ * ∑ k : Fin 4 → Fin (b ^ m),
    (jhatSymbol b m ν t q k : ℂ) * phase (aliasMomentum (b ^ m) q k) x

private theorem coef_row_aliasFactor_one (p : ℝ) : aliasFactor 1 p = 1 := by
  unfold aliasFactor
  simp only [Nat.cast_one, one_mul]
  split_ifs with h
  · have hs := Real.sin_sq_add_cos_sq (p / 2)
    rw [h] at hs
    exact div_self (fun hz => by rw [hz] at hs; norm_num at hs)
  · exact div_self h

private theorem coef_row_refSymbol_zero (b : ℕ) [NeZero b] (ν t : ℝ) (q : Fin 4 → ℝ) :
    refSymbol b 0 ν t q = (ν * omegaSymbol q / (1 - omegaSymbol q / 64) + t)⁻¹ := by
  have he (k : Fin 4 → Fin 1) : aliasMomentum 1 q k = q := by funext i; simp [aliasMomentum]
  simp [refSymbol, tau, aliasF, aliasA, coef_row_aliasFactor_one, he, one_div]
  change ((Fintype.card (Fin 4 → Fin 1) : ℕ) : ℝ) * _ = _
  simp

private theorem coef_row_aliasA_pos {s : ℕ} [NeZero s] {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t)
    (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k := by
  let w := omegaSymbol (aliasMomentum s q k)
  have hw : 0 ≤ w := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hw' : w ≤ 16 := by
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
        linarith only [Real.neg_one_le_cos (aliasMomentum s q k j)]
      _ = _ := by norm_num
  have hB : 0 < 1 - w / 64 := by linarith
  change 0 < ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t
  exact add_pos_of_nonneg_of_pos (by positivity) ht

private theorem coef_row_condMeanSymbol_cleared (b : ℕ) [NeZero b] (m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ m)) :
    condMeanSymbol b 0 m ν t q k = ((b : ℝ) ^ m) ^ 2 * jhatSymbol b m ν t q k := by
  let s := (b : ℝ) ^ m
  have hs : s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b))
  have hA₀ := (coef_row_aliasA_pos hν ht q (0 : Fin 4 → Fin (b ^ m))).ne'
  have hAk := (coef_row_aliasA_pos hν ht q k).ne'
  unfold condMeanSymbol
  simp only [Nat.sub_zero]
  rw [jhatSymbol_eq _ _ _ _ _ _ hA₀, refSymbolD_eq _ _ _ _ _ hA₀, coef_row_refSymbol_zero]
  have he : ν * omegaSymbol (aliasMomentum (b ^ m) q k) /
      (1 - omegaSymbol (aliasMomentum (b ^ m) q k) / 64) + t / s ^ 2 =
        aliasA (b ^ m) ν t q k / s ^ 2 := by
    unfold aliasA
    rw [Nat.cast_pow]
    change _ = (ν * s ^ 2 * omegaSymbol (aliasMomentum (b ^ m) q k) /
      (1 - omegaSymbol (aliasMomentum (b ^ m) q k) / 64) + t) / s ^ 2
    rw [add_div, mul_div_assoc (ν * s ^ 2), mul_right_comm ν, mul_div_cancel_right₀ _ (pow_ne_zero _ hs)]
    ring
  change aliasF (b ^ m) q k *
    (ν * omegaSymbol (aliasMomentum (b ^ m) q k) /
      (1 - omegaSymbol (aliasMomentum (b ^ m) q k) / 64) + t / s ^ 2)⁻¹ /
      refSymbol b m ν t q = _
  rw [he, inv_div]
  by_cases h : refSymbol b m ν t q = 0
  · simp [h]
  · field_simp [hA₀, hAk, h]; rfl

private theorem coef_row_meanMultiplier_cleared (b : ℕ) [NeZero b] (m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x : Site) (q : Fin 4 → ℝ) :
    meanMultiplier b 0 m ν t x 0 q = coef_clearedMeanMultiplier b m ν t x q := by
  simp only [meanMultiplier, coef_clearedMeanMultiplier, Nat.sub_zero, neg_zero,
    show phase q 0 = 1 by simp [phase, momentumDot], mul_one,
    coef_row_condMeanSymbol_cleared b m hν ht, ofReal_mul, ofReal_pow, ofReal_natCast]
  simp only [mul_assoc, ← Finset.mul_sum]
  have h : (b : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b))
  rw [← mul_assoc, show (((b : ℂ) ^ m) ^ 3)⁻¹ * ((b : ℂ) ^ m) ^ 2 = ((b : ℂ) ^ m)⁻¹ by field_simp]

private theorem coef_clearedMeanMultiplier_tendsto
    (hs : ReferenceSymbols.Stmt) (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (x : Site) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    Tendsto (fun t => coef_clearedMeanMultiplier b m ν t x q) (𝓝[>] 0)
      (𝓝 (coef_clearedMeanMultiplier b m ν 0 x q)) := by
  obtain ⟨_, _, _, _, hs⟩ := hs
  have h (k : Fin 4 → Fin (b ^ m)) :
      ContinuousAt (fun p : ℝ × ℝ => jhatSymbol b m p.1 p.2 q k) (ν, 0) :=
    (((hs b hb ho m ν hν).2.1 0 ⟨le_rfl, zero_le_one⟩ q hq).2.1 k).continuousAt
  have hh (k : Fin 4 → Fin (b ^ m)) :
      Tendsto (fun t => (jhatSymbol b m ν t q k : ℂ) * phase (aliasMomentum (b ^ m) q k) x)
        (𝓝[>] 0) (𝓝 ((jhatSymbol b m ν 0 q k : ℂ) * phase (aliasMomentum (b ^ m) q k) x)) := by
    have hg : Tendsto (fun t : ℝ => (ν, t)) (𝓝[>] (0 : ℝ)) (𝓝 (ν, 0)) :=
      tendsto_const_nhds.prodMk_nhds ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    exact (continuous_ofReal.continuousAt.tendsto.comp ((h k).tendsto.comp hg)).mul_const _
  exact (tendsto_finsetSum Finset.univ fun k _ => hh k).const_mul _

/-- At zero mass, the row multiplier is the average of the cleared alias
formula and the conjugate of that formula at opposite momentum. -/
public theorem coef_condMean_row_fourier_zero
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (x : Site) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    HasSum (fun y : Site => (condMeanZ4 b 0 m ν 0 x y : ℂ) * phase q y)
      ((coef_clearedMeanMultiplier b m ν 0 x q + star (coef_clearedMeanMultiplier b m ν 0 x (-q))) / 2) := by
  obtain ⟨a, ha, C, hC, hg⟩ := hg
  let s := b ^ m
  have hs₀ : (0 : ℝ) < s := by dsimp [s]; positivity
  let w (y : Site) := C * (s : ℝ)⁻¹ * Real.exp (-(a / (s : ℝ)) * siteNorm (x - (s : ℤ) • y))
  have hsum : Summable w := by
    have hi : Function.Injective (fun y : Site => (s : ℤ) • y) := by
      intro y z he
      funext i
      have hh := congrFun he i
      simp only [Pi.smul_apply, smul_eq_mul] at hh
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne s)) hh
    have h := (refZ4_exp_summable (div_pos ha hs₀) x).comp_injective hi
    refine (h.mul_left (C * (s : ℝ)⁻¹)).congr fun y => ?_
    dsimp [w, Function.comp_def]
    rw [refZ4_siteNorm_sub_comm]
  let F (t : ℝ) (y : Site) := (condMeanZ4 b 0 m ν t x y : ℂ) * phase q y
  have hbound t (ht : t ∈ Icc (0 : ℝ) 1) y : ‖F t y‖ ≤ w y := by
    have h := (hg b hb ho m ν hν t ht).2.2.2.2.2.1 0 m.zero_le x y
    have h₁ : |condMeanZ4 b 0 m ν t x y| ≤
        C * ((b : ℝ) ^ (m - 0))⁻¹ *
          Real.exp (-a * siteNorm (x - (↑(b ^ (m - 0)) : ℤ) • y) / (b : ℝ) ^ (m - 0)) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_add_of_nonneg_right (by positivity)).trans h)
    rw [show -a * siteNorm (x - (↑(b ^ (m - 0)) : ℤ) • y) / (b : ℝ) ^ (m - 0) =
      -(a / ((b : ℝ) ^ (m - 0))) * siteNorm (x - (↑(b ^ (m - 0)) : ℤ) • y) by ring] at h₁
    simpa only [F, w, norm_mul, norm_real, Real.norm_eq_abs, phase, norm_exp_ofReal_mul_I, mul_one,
      Nat.sub_zero, s, Nat.cast_pow] using h₁
  have hconv y : Tendsto (fun t => F t y) (𝓝[>] 0) (𝓝 (F 0 y)) :=
    (continuous_ofReal.continuousAt.tendsto.comp
      (((hv b hb ho m ν hν).2.2 x y).2.2.2.2 0 m.zero_le)).mul_const _
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hlim := tendsto_tsum_of_dominated_convergence hsum hconv
    (hnear.mono fun t ht y => hbound t ⟨ht.1.le, ht.2.le⟩ y)
  have hq' : -q ∈ momentumBox := by
    intro i hi
    have hh : q i ∈ Icc (-Real.pi) Real.pi := hq i hi
    exact ⟨neg_le_neg hh.2, neg_le.mp hh.1⟩
  have h₁ := coef_clearedMeanMultiplier_tendsto hs b hb ho m hν x hq
  have h₂ := coef_clearedMeanMultiplier_tendsto hs b hb ho m hν x hq'
  have hh := (h₁.add (Complex.conjCLE.continuous.continuousAt.tendsto.comp h₂)).div_const (2 : ℂ)
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have he : (fun t => ∑' y, F t y) =ᶠ[𝓝[>] (0 : ℝ)] (fun t =>
      (coef_clearedMeanMultiplier b m ν t x q + star (coef_clearedMeanMultiplier b m ν t x (-q))) / 2) := by
    refine hnear.mono fun t ht => ?_
    have h := (coef_condMean_row_fourier_pos b ho 0 m hν₀ ht.1 x q).tsum_eq
    simpa only [coef_row_meanMultiplier_cleared b m hν₀ ht.1] using h
  have h_eq := tendsto_nhds_unique hlim (hh.congr' he.symm)
  change HasSum (F 0) ((coef_clearedMeanMultiplier b m ν 0 x q +
    Complex.conjCLE (coef_clearedMeanMultiplier b m ν 0 x (-q))) / 2)
  rw [← h_eq]
  exact (hsum.of_norm_bounded (hbound 0 ⟨le_rfl, zero_le_one⟩)).hasSum

end Phi44.Proofs
