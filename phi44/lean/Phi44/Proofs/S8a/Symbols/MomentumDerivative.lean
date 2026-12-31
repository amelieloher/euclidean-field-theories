module

public import Phi44.Proofs.S8a.Symbols.MassComparison
public import Phi44.Proofs.S8a.Symbols.StripDerivatives
import Phi44.Proofs.S7.Ref.StripPrecision
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Momentum derivative of the positive-mass covariance

For the gradient bound at paper line 1731, use the bounded holomorphic
precision from Section 7. Its real derivative vanishes at zero by
reflection symmetry, and Cauchy's estimate bounds its change.
-/

open Complex
open scoped ContDiff

namespace Phi44.Proofs.Symbols

private theorem alias_neg_translation (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    ∃ v : Site, aliasMomentum s (-q) k = fun j =>
      -(aliasMomentum s q (-k) j) + (v j : ℝ) * (2 * Real.pi) := by
  let v : Site := fun j => if k j = 0 then 0 else 1
  refine ⟨v, funext fun j => ?_⟩
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  by_cases hk : k j = 0
  · simp [v, aliasMomentum, hk, neg_div]
  · have hpos : 0 < (k j : ℕ) := Nat.pos_of_ne_zero (fun hz => hk (Fin.ext hz))
    have hj : (k j : ℕ) < s := (k j).isLt
    have hval : ((-k j : Fin s) : ℕ) = s - (k j : ℕ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    simp only [v, ite_eq_right hk, Int.cast_one, one_mul, aliasMomentum, Pi.neg_apply, hval,
      Nat.cast_sub hj.le]
    field_simp [hs]
    ring

private theorem aliasFactor_neg (s : ℕ) (p : ℝ) : aliasFactor s (-p) = aliasFactor s p := by
  simp only [aliasFactor, neg_div, Real.sin_neg, neg_eq_zero, mul_neg, Real.cos_neg, div_neg, neg_neg]

private theorem aliasF_neg_alias (s : ℕ) [NeZero s] (hs : Odd s) (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : aliasF s (-q) k = aliasF s q (-k) := by
  obtain ⟨v, hv⟩ := alias_neg_translation s q k
  unfold aliasF
  rw [hv]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : aliasFactor s (-(aliasMomentum s q (-k) j) + (v j : ℝ) * (2 * Real.pi)) =
      aliasFactor s (-(aliasMomentum s q (-k) j)) := by
    apply Complex.ofReal_injective
    rw [← complexAliasFactor_ofReal _ hs, ← complexAliasFactor_ofReal _ hs]
    push_cast
    exact complexAliasFactor_add_period s _ (v j)
  rw [h, aliasFactor_neg]

private theorem omega_neg_alias (s : ℕ) [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    omegaSymbol (aliasMomentum s (-q) k) = omegaSymbol (aliasMomentum s q (-k)) := by
  obtain ⟨v, hv⟩ := alias_neg_translation s q k
  unfold omegaSymbol
  rw [hv]
  exact Finset.sum_congr rfl fun j _ => by rw [Real.cos_add_int_mul_two_pi, Real.cos_neg]

private theorem refSymbol_neg (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) :
    refSymbol b m ν t (-q) = refSymbol b m ν t q := by
  unfold refSymbol
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by
    simp only [Equiv.neg_apply, aliasA, aliasF_neg_alias (b ^ m) hb.pow, omega_neg_alias]

private theorem real_fderiv {F : (Fin 4 → ℂ) → ℂ} {q : Fin 4 → ℝ}
    (h : DifferentiableAt ℂ F (realMomentum q)) :
    HasFDerivAt (fun x => (F (realMomentum x)).re)
      (reCLM.comp (((fderiv ℂ F (realMomentum q)).restrictScalars ℝ).comp realMomentum)) q := by
  exact reCLM.hasFDerivAt.comp q
    ((h.hasFDerivAt.restrictScalars ℝ).comp q realMomentum.hasFDerivAt)

private theorem even_fderiv_zero {P : (Fin 4 → ℝ) → ℝ}
    (he : ∀ q, P (-q) = P q) (hP : DifferentiableAt ℝ P 0) : fderiv ℝ P 0 = 0 := by
  have hn : HasFDerivAt (fun q : Fin 4 → ℝ => -q) (-(ContinuousLinearMap.id ℝ _)) 0 :=
    (hasFDerivAt_id _).neg
  have hp : HasFDerivAt P (fderiv ℝ P 0) (-(0 : Fin 4 → ℝ)) := by
    rw [neg_zero]
    exact hP.hasFDerivAt
  have hh := (hp.comp 0 hn).fderiv
  have heq : P ∘ (fun q : Fin 4 → ℝ => -q) = P := funext he
  rw [heq, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hh
  ext q
  have h := DFunLike.congr_fun hh q
  simp only [neg_apply] at h
  exact (show fderiv ℝ P 0 q = 0 by linarith only [h])

private theorem covariance_pos {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ} (hν : 0 ≤ ν)
    (ht : 0 < t) (q : Fin 4 → ℝ) : 0 < refSymbol b m ν t q := by
  by_cases hm : m = 0
  · subst m
    have hF (k : Fin 4 → Fin (b ^ 0)) : aliasF (b ^ 0) q k = 1 := by
      unfold aliasF
      have hh (p : ℝ) : aliasFactor 1 p = 1 := by
        unfold aliasFactor
        simp only [Nat.cast_one, one_mul]
        split_ifs with h
        · have hc : Real.cos (p / 2) ≠ 0 := by
            intro hz
            have := Real.sin_sq_add_cos_sq (p / 2)
            simp [h, hz] at this
          exact div_self hc
        · exact div_self h
      simp only [pow_zero, hh, Finset.prod_const_one]
    rw [refSymbol, tau, Finset.range_zero, Finset.sum_empty, zero_add]
    refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    rw [hF, one_pow, aliasA_affine]
    exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos (mul_nonneg hν (stiffness_nonneg _ _ _)) ht)
  · have hτ : 0 < tau b m := by
      have hh : (1 : ℝ) ≤ tau b m := by
        unfold tau
        have h := Finset.single_le_sum (s := Finset.range m)
          (f := fun h => (((b : ℝ) ^ 2)⁻¹) ^ h)
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm))
        simpa only [pow_zero] using h
      exact zero_lt_one.trans_le hh
    apply add_pos_of_pos_of_nonneg hτ
    exact Finset.sum_nonneg fun k _ => by
      rw [aliasA_affine]
      exact div_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hν (stiffness_nonneg _ _ _)) ht.le)

/-- The positive-mass symbol is differentiable on the full real momentum space.
Its derivative on the box is bounded by the real momentum divided by the
square of the massive dispersion. -/
public theorem covariance_gradient :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Differentiable ℝ (refSymbol b m ν t) ∧
      ∀ q ∈ momentumBox, ‖fderiv ℝ (refSymbol b m ν t) q‖ ≤ B * ‖q‖ / (‖q‖ ^ 2 + t) ^ 2 := by
  obtain ⟨r, hr, hstrip⟩ := periodicRefPrecision_differentiable_bounded
  let L : ℝ := 16 * 614400 / r ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨144 ^ 2 * L, by positivity, ?_⟩
  intro b _ hb ho m ν hν t ht
  have hν₀ : 0 ≤ ν := by linarith only [hν.1]
  let F := periodicRefPrecision (b ^ m) (tau b m) (ν : ℂ) (t : ℂ)
  let P (q : Fin 4 → ℝ) := (F (realMomentum q)).re
  let D (q : Fin 4 → ℝ) := reCLM.comp (((fderiv ℂ F (realMomentum q)).restrictScalars ℝ).comp realMomentum)
  have he (q : Fin 4 → ℝ) : P q = (refSymbol b m ν t q)⁻¹ := by
    unfold P F
    simp_rw [show realMomentum q = (fun j => (q j : ℂ)) from rfl]
    rw [periodicRefPrecision_ofReal ho.pow (tau b m) ν t hν₀ ht.1, ofReal_re]
    rfl
  have hF (w : Fin 4 → ℂ) (hw : ∀ j, |(w j).im| < r) :
      DifferentiableAt ℂ F w ∧ ‖F w‖ ≤ 614400 := by
    obtain ⟨hd, hn⟩ := hstrip (b ^ m) ho.pow (tau b m) (tau_mem_Icc hb m)
      ν hν t ⟨ht.1.le, ht.2⟩ ((ν : ℂ), (t : ℂ), w)
      (by simpa only [sub_self, norm_zero] using hr)
      (by simpa only [sub_self, norm_zero] using hr) hw
    have hh := hd.comp w (show DifferentiableAt ℂ (fun z : Fin 4 → ℂ => ((ν : ℂ), (t : ℂ), z)) w by fun_prop)
    exact ⟨hh, hn⟩
  have hD (q : Fin 4 → ℝ) : HasFDerivAt P (D q) q :=
    real_fderiv ((hF _ (fun j => by simp [realMomentum_apply, hr])).1)
  have hP (q : Fin 4 → ℝ) : 0 < P q := (he q).symm ▸ inv_pos.mpr (covariance_pos m hν₀ ht.1 q)
  have hCe (q : Fin 4 → ℝ) : refSymbol b m ν t q = (P q)⁻¹ := by rw [he, inv_inv]
  have hC (q : Fin 4 → ℝ) : HasFDerivAt (refSymbol b m ν t) (-(P q ^ 2)⁻¹ • D q) q := by
    rw [show refSymbol b m ν t = (fun q => (P q)⁻¹) from funext hCe]
    have hh := (hasFDerivAt_inv (hP q).ne').comp q (hD q)
    rw [show (ContinuousLinearMap.toSpanSingleton ℝ (-(P q ^ 2)⁻¹)).comp (D q) =
      -(P q ^ 2)⁻¹ • D q by ext v; simp [mul_comm]] at hh
    exact hh
  refine ⟨fun q => (hC q).differentiableAt, ?_⟩
  have hD0 : D 0 = 0 := (hD 0).fderiv.symm.trans
    (even_fderiv_zero (fun q => by rw [he, he, refSymbol_neg b ho m ν t q]) (hD 0).differentiableAt)
  intro q hq
  have hLq := strip_fderiv_change hr (by norm_num : (0 : ℝ) ≤ 614400) hF q
  have hDq : ‖D q‖ ≤ L * ‖q‖ := by
    rw [← sub_zero (D q), ← hD0]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL.le (norm_nonneg _))
    intro v
    have heq : (D q - D 0) v =
        ((fderiv ℂ F (realMomentum q) - fderiv ℂ F 0) (realMomentum v)).re := by
      simp only [D, sub_apply, ContinuousLinearMap.comp_apply, map_zero, reCLM_apply, sub_re]
      rfl
    rw [heq, Real.norm_eq_abs]
    exact (abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [realMomentum_norm]; exact mul_le_mul_of_nonneg_right hLq (norm_nonneg _)))
  have hc : refSymbol b m ν t q ≤ 144 / (‖q‖ ^ 2 + t) :=
    (covariance_le m hb ho hν ⟨ht.1.le, ht.2⟩ hq (Or.inl ht.1)).trans
      (div_le_div_of_nonneg_left (by norm_num)
        (add_pos_of_nonneg_of_pos (sq_nonneg _) ht.1) (add_le_add (norm_sq_le_sum_sq q) le_rfl))
  rw [(hC q).fderiv, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he2 : (P q ^ 2)⁻¹ = refSymbol b m ν t q ^ 2 := by rw [hCe, inv_pow]
  rw [he2]
  calc
    _ ≤ (144 / (‖q‖ ^ 2 + t)) ^ 2 * (L * ‖q‖) :=
      mul_le_mul (pow_le_pow_left₀ (covariance_pos m hν₀ ht.1 q).le hc 2) hDq
        (norm_nonneg _) (sq_nonneg _)
    _ = _ := by rw [div_pow]; ring

end Phi44.Proofs.Symbols
