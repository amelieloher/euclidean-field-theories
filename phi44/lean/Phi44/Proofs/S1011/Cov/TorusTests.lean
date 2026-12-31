module

public import Phi44.Proofs.S1011.Cov.SpinLimit
public import Phi44.Proofs.S1011.Cov.AliasGrid
import Phi44.Proofs.S7.Ref.ComplexFactor

/-! Continuous dispersion, smoothing, and block factors on the momentum torus,
for the tests in paper lines 3081–3085. -/

namespace Phi44.Proofs

open Complex UnitAddTorus
open scoped Topology

/-- The periodic dispersion as a continuous function on the quotient. -/
@[expose] public noncomputable def covariance_torusDispersion : C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun p => ∑ i, 2 * (1 - (fourier 1 (p i)).re),
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.sub (continuous_re.comp
        ((fourier 1).continuous.comp (continuous_apply i))))⟩

private theorem torus_char_phase (k : ℤ) (x : ℝ) :
    fourier k (((x / (2 * Real.pi) : ℝ)) : UnitAddCircle) = exp (k * (x : ℂ) * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

public theorem covariance_torusDispersion_eval (p : Fin 4 → ℝ) :
    covariance_torusDispersion (covariance_momentumQuotient p) = omegaSymbol p := by
  simp only [covariance_torusDispersion, ContinuousMap.coe_mk, covariance_momentumQuotient,
    torus_char_phase, Int.cast_one, one_mul, omegaSymbol]
  simp only [exp_ofReal_mul_I_re]

/-- The symbol of the first observation matrix on the momentum torus. -/
@[expose] public noncomputable def covariance_torusSmoothing : C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun p => 1 - covariance_torusDispersion p / 64,
    continuous_const.sub (covariance_torusDispersion.continuous.div_const _)⟩

public theorem covariance_torusSmoothing_eval (p : Fin 4 → ℝ) :
    covariance_torusSmoothing (covariance_momentumQuotient p) = 1 - omegaSymbol p / 64 := by
  change 1 - covariance_torusDispersion (covariance_momentumQuotient p) / 64 = _
  rw [covariance_torusDispersion_eval]

@[expose] public noncomputable def covariance_torusBlockFactor (s : ℕ) : C(UnitAddCircle, ℝ) :=
  ⟨fun p => (s : ℝ)⁻¹ * ∑ u ∈ Finset.range s, (fourier ((u : ℤ) - ((s : ℤ) - 1) / 2) p).re,
    continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_re.comp (fourier _).continuous)⟩

private theorem torusBlockFactor_eval (s : ℕ) [NeZero s] (hs : Odd s) (x : ℝ) :
    covariance_torusBlockFactor s (((x / (2 * Real.pi) : ℝ)) : UnitAddCircle) = aliasFactor s x := by
  have h := congrArg Complex.re (complexAliasFactor_ofReal s hs x)
  simp only [covariance_torusBlockFactor, ContinuousMap.coe_mk, complexAliasFactor, ofReal_re,
    ← ofReal_natCast, ← ofReal_inv, re_ofReal_mul, Complex.re_sum, torus_char_phase, Int.cast_sub,
    Int.cast_natCast] at h ⊢
  exact h

/-- The squared block factor as a function of the fine momentum, without a choice of alias branch. -/
@[expose] public noncomputable def covariance_torusBlockWeight (s : ℕ) : C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun p => (∏ i, covariance_torusBlockFactor s (p i)) ^ 2,
    (continuous_finsetProd _ fun i _ => (covariance_torusBlockFactor s).continuous.comp (continuous_apply i)).pow 2⟩

public theorem covariance_torusBlockWeight_eval (s : ℕ) [NeZero s] (hs : Odd s)
    (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    covariance_torusBlockWeight s (covariance_momentumQuotient (aliasMomentum s q k)) =
      aliasF s q k ^ 2 := by
  change (∏ i, covariance_torusBlockFactor s
    (((aliasMomentum s q k i / (2 * Real.pi) : ℝ)) : UnitAddCircle)) ^ 2 = _
  simp only [torusBlockFactor_eval s hs, aliasF]

/-- Folding a fine grid index gives its coarse Fourier test coordinate. -/
public theorem covariance_momentum_folding {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    s • covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k)) =
      covariance_momentumQuotient (torusMomentum j) := by
  rw [covariance_aliasIndex_momentum]
  funext i
  simp only [Pi.smul_apply, covariance_momentumQuotient, ← QuotientAddGroup.mk_nsmul]
  have h₀ : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hp := Real.pi_ne_zero
  have he : s • (aliasMomentum s (torusMomentum j) k i / (2 * Real.pi)) =
      torusMomentum j i / (2 * Real.pi) + (k i : ℕ) • (1 : ℝ) := by
    simp only [aliasMomentum, nsmul_eq_mul, mul_one]
    field_simp
  rw [he, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, AddCircle.coe_period, nsmul_zero, add_zero]

/-- The torus quotient is surjective. -/
public theorem covariance_momentumQuotient_surjective :
    Function.Surjective covariance_momentumQuotient := by
  intro p
  choose x hx using fun i : Fin 4 => QuotientAddGroup.mk_surjective (p i)
  refine ⟨fun i => 2 * Real.pi * x i, ?_⟩
  funext i
  change (((2 * Real.pi * x i / (2 * Real.pi) : ℝ)) : UnitAddCircle) = p i
  rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  exact hx i

public theorem covariance_momentumQuotient_nsmul (s : ℕ) (p : Fin 4 → ℝ) :
    covariance_momentumQuotient (s • p) = s • covariance_momentumQuotient p := by
  funext i
  simp only [covariance_momentumQuotient, Pi.smul_apply, ← QuotientAddGroup.mk_nsmul,
    nsmul_eq_mul, mul_div_assoc]

private theorem dispersion_sine (x : ℝ) : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
  have hh := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hh
  nlinarith only [hh, Real.sin_sq_add_cos_sq (x / 2)]

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

/-- The folded dispersion is bounded above by the fine dispersion times `s²`. -/
public theorem covariance_torusDispersion_fold_le (s : ℕ) (p : UnitAddTorus (Fin 4)) :
    covariance_torusDispersion (s • p) ≤ (s : ℝ) ^ 2 * covariance_torusDispersion p := by
  obtain ⟨q, rfl⟩ := covariance_momentumQuotient_surjective p
  rw [← covariance_momentumQuotient_nsmul, covariance_torusDispersion_eval,
    covariance_torusDispersion_eval]
  simp only [omegaSymbol, Finset.mul_sum, Pi.smul_apply, nsmul_eq_mul, dispersion_sine]
  apply Finset.sum_le_sum
  intro i _
  have hh := abs_sin_nat_mul s (q i / 2)
  rw [← mul_div_assoc] at hh
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  nlinarith only [hsq]

/-- The observation smoothing never vanishes. -/
public theorem covariance_torusSmoothing_bounds (p : UnitAddTorus (Fin 4)) :
    (3 / 4 : ℝ) ≤ covariance_torusSmoothing p ∧ covariance_torusSmoothing p ≤ 1 := by
  obtain ⟨q, rfl⟩ := covariance_momentumQuotient_surjective p
  rw [covariance_torusSmoothing_eval]
  have h₀ : 0 ≤ omegaSymbol q :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q k)))
  have h₁ : omegaSymbol q ≤ 16 := calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun k _ => by
      linarith only [Real.neg_one_le_cos (q k)]
    _ = _ := by norm_num
  constructor <;> linarith only [h₀, h₁]

end Phi44.Proofs
