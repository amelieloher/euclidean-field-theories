module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
public import Phi44Eps.Proofs.S9.ChainEquation.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Phi44Eps.Proofs.Foundations.Innovation.Main
import Phi44Eps.Proofs.S9.ChainEquation.Additive

/-!
# The noise in the filtration of the observations

Paper `paper/phi44eps.tex`, lines 2993–2995. Let `N_t = M_t + ∫₀ᵗ S_u ψ_u du`, where `∫ A dM` is an additive noise with the covariance `1` for a filtration `𝓕`, and let `N` be adapted to
a smaller filtration `𝓖` with `E[ψ_t | 𝓖_t] = 0` for `t > 0`. Then `∫ A dN` is an additive noise with the covariance `1` for `𝓖`. In the paper this is Lévy's theorem; here it
is `GaussianInnovation`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs.ChainEquation

variable {X Ω : Type} [Fintype X] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {M ψ : ℝ → Ω → X → ℝ} {S σ A : ℝ → Matrix X X ℝ} {𝓕 𝓖 : Filtration ℝ m}

omit [IsProbabilityMeasure P] in
/-- The second moments of `σ ψ`. -/
private theorem second_moment {K : ℝ} {a : X → ℝ} {f : Ω → X → ℝ} (hf : ∀ y, MemLp (fun ω => f ω y) 2 P ∧ ∫ ω, f ω y ^ 2 ∂P ≤ K) :
    MemLp (fun ω => ∑ y, a y * f ω y) 2 P ∧ ∫ ω, (∑ y, a y * f ω y) ^ 2 ∂P ≤ (∑ y, a y ^ 2) * (Fintype.card X * K) := by
  have h1 : MemLp (fun ω => ∑ y, a y * f ω y) 2 P := memLp_finsetSum _ fun y _ => (hf y).1.const_mul _
  have h2 (y : X) : Integrable (fun ω => f ω y ^ 2) P := (hf y).1.integrable_sq
  refine ⟨h1, ?_⟩
  calc ∫ ω, (∑ y, a y * f ω y) ^ 2 ∂P ≤ ∫ ω, (∑ y, a y ^ 2) * ∑ y, f ω y ^ 2 ∂P :=
        integral_mono h1.integrable_sq ((integrable_finsetSum _ fun y _ => h2 y).const_mul _) fun ω => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ y, a y ^ 2) * ∑ y, ∫ ω, f ω y ^ 2 ∂P := by rw [integral_const_mul, integral_finsetSum _ fun y _ => h2 y]
    _ ≤ (∑ y, a y ^ 2) * (Fintype.card X * K) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ => (hf y).2).trans_eq ?_) (Finset.sum_nonneg fun y _ => sq_nonneg _)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [IsProbabilityMeasure P] in
/-- A linear function of variables with vanishing conditional means. -/
private theorem condExp_linear {m' : MeasurableSpace Ω} {a : X → ℝ} {f : Ω → X → ℝ} (hf : ∀ y, Integrable (fun ω => f ω y) P) (h : ∀ y, P[fun ω => f ω y | m'] =ᵐ[P] 0) :
    P[fun ω => ∑ y, a y * f ω y | m'] =ᵐ[P] 0 := by
  have e : (fun ω => ∑ y, a y * f ω y) = ∑ y, a y • fun ω => f ω y := by
    funext ω
    simp [Finset.sum_apply]
  rw [e]
  refine (condExp_finsetSum (fun y _ => (hf y).smul (a y)) m').trans ?_
  have h1 : ∀ᵐ ω ∂P, ∀ y, (P[a y • fun ω => f ω y | m']) ω = 0 := ae_all_iff.2 fun y => by
    filter_upwards [condExp_smul (μ := P) (a y) (fun ω => f ω y) m', h y] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  filter_upwards [h1] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun y _ => hω y

omit [IsProbabilityMeasure P] in
private theorem continuous_mulVec_apply {a : ℝ → Matrix X X ℝ} {p : ℝ → X → ℝ} (ha : ∀ x y, Continuous fun t => a t x y) (hp : Continuous p) (x : X) :
    Continuous fun t => (a t *ᵥ p t) x := continuous_finsetSum _ fun y _ => (ha x y).mul ((continuous_apply y).comp hp)

private theorem continuous_shift {F p : ℝ → X → ℝ} (hS : ∀ x y, Continuous fun t => S t x y) (hF : Continuous F) (hp : Continuous p) :
    Continuous fun t x => F t x + ∫ u in (0 : ℝ)..t, (S u *ᵥ p u) x :=
  continuous_pi fun x => ((continuous_apply x).comp hF).add (continuous_primitive (continuous_mulVec_apply hS hp x) 0)

/-- The drift `σ p`, set to zero at the time zero. -/
private noncomputable def drift (σ : ℝ → Matrix X X ℝ) (p : ℝ → X → ℝ) (t : ℝ) : X → ℝ := open Classical in if t = 0 then 0 else σ t *ᵥ p t

private theorem drift_zero (p : ℝ → X → ℝ) (x : X) : drift σ p 0 x = 0 := by simp only [drift, ite_true, Pi.zero_apply]

private theorem drift_of_ne {t : ℝ} (ht : t ≠ 0) (p : ℝ → X → ℝ) (x : X) : drift σ p t x = ∑ y, σ t x y * p t y := by
  simp only [drift, ite_eq_right ht, Matrix.mulVec, dotProduct]

private theorem drift_ae (p : ℝ → X → ℝ) (x : X) : (fun t => (σ t *ᵥ p t) x) =ᵐ[volume] fun t => drift σ p t x := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℝ)) 0)] with t ht
  exact (drift_of_ne ht p x).symm

/-- `∫ A d(F + ∫ S p) = ∫ A dF + ∫ σ p`. -/
private theorem pathIntegral_shift {F p : ℝ → X → ℝ} (hS : ∀ x y, Continuous fun t => S t x y) (hA : ∀ x y, ContDiff ℝ 1 fun t => A t x y) (hAS : ∀ t, A t * S t = σ t)
    (hF : Continuous F) (hp : Continuous p) (t : ℝ) (x : X) :
    pathIntegral A (fun t x => F t x + ∫ u in (0 : ℝ)..t, (S u *ᵥ p u) x) t x = pathIntegral A F t x + ∫ u in (0 : ℝ)..t, drift σ p u x := by
  have h1 := continuous_mulVec_apply hS hp
  refine (pathIntegral_add hA hF (G := fun t x => ∫ u in (0 : ℝ)..t, (S u *ᵥ p u) x) (continuous_pi fun x => continuous_primitive (h1 x) 0) t x).trans ?_
  rw [pathIntegral_primitive hA (g := fun u => S u *ᵥ p u) (continuous_pi h1)]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [drift_ae (σ := σ) p x] with u hu _
  rw [← hu, ← hAS, ← Matrix.mulVec_mulVec]
  rfl

omit [IsProbabilityMeasure P] in
private theorem measurable_drift (hσ : ∀ x y, Continuous fun t => σ t x y) (hψ : ∀ ω, Continuous fun t => ψ t ω) (hψm : ∀ t, Measurable (ψ t)) :
    Measurable (Function.uncurry fun t ω => drift σ (fun t => ψ t ω) t) := by
  have h0 (ω : Ω) : Continuous fun t => σ t *ᵥ ψ t ω := continuous_pi (continuous_mulVec_apply hσ (hψ ω))
  have h2 (t : ℝ) : Measurable fun ω => σ t *ᵥ ψ t ω :=
    Measurable.of_eval fun x => Finset.measurable_fun_sum _ fun y _ => ((measurable_pi_apply y).comp (hψm t)).const_mul _
  have h1 : Measurable (Function.uncurry fun t ω => σ t *ᵥ ψ t ω) := measurable_uncurry_of_continuous_of_measurable (u := fun t ω => σ t *ᵥ ψ t ω) h0 h2
  exact Measurable.ite (measurable_fst (measurableSet_singleton (0 : ℝ))) measurable_const h1

omit [IsProbabilityMeasure P] in
private theorem drift_moment {K : ℝ} (hσ : ∀ x y, Continuous fun t => σ t x y) (hK : ∀ t, 0 < t → ∀ y, MemLp (fun ω => ψ t ω y) 2 P ∧ ∫ ω, ψ t ω y ^ 2 ∂P ≤ K) (T : ℝ) :
    ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ x, MemLp (fun ω => drift σ (fun t => ψ t ω) t x) 2 P ∧ ∫ ω, drift σ (fun t => ψ t ω) t x ^ 2 ∂P ≤ L := by
  have hq (x y : X) : Continuous fun t => σ t x y ^ 2 := (hσ x y).pow 2
  have hs (x : X) : Continuous fun t => ∑ y, σ t x y ^ 2 := continuous_finsetSum _ fun y _ => hq x y
  have hc : Continuous fun t => ∑ x, ∑ y, σ t x y ^ 2 := continuous_finsetSum _ fun x _ => hs x
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C| * (Fintype.card X * |K|), fun t ht x => ?_⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    simp only [drift_zero]
    refine ⟨MemLp.zero', ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  · simp only [drift_of_ne h0.ne']
    have h1 := second_moment (a := fun y => σ t x y) (hK t h0)
    have h2 : ∑ y, σ t x y ^ 2 ≤ C := (Finset.single_le_sum (f := fun x => ∑ y, σ t x y ^ 2) (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) (Finset.mem_univ x)).trans
      ((le_abs_self _).trans (hC t ht))
    have h3 : 0 ≤ K := (integral_nonneg fun ω => sq_nonneg _).trans (hK t h0 x).2
    exact ⟨h1.1, h1.2.trans (mul_le_mul (h2.trans (le_abs_self C)) (mul_le_mul_of_nonneg_left (le_abs_self K) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) h3) (abs_nonneg C))⟩

/-- **`∫ A dN` is an additive noise for the filtration of the observations.** -/
theorem additive_of_conditional [DecidableEq X] (hS : ∀ x y, Continuous fun t => S t x y) (hσ : ∀ x y, Continuous fun t => σ t x y) (hA : ∀ x y, ContDiff ℝ 1 fun t => A t x y)
    (hAS : ∀ t, A t * S t = σ t) (hM : ∀ ω, Continuous fun t => M t ω) (hψ : ∀ ω, Continuous fun t => ψ t ω) (hψm : ∀ t, Measurable (ψ t)) (hle : ∀ t, 𝓖 t ≤ 𝓕 t)
    {K : ℝ} (hK : ∀ t, 0 < t → ∀ y, MemLp (fun ω => ψ t ω y) 2 P ∧ ∫ ω, ψ t ω y ^ 2 ∂P ≤ K) (hcond : ∀ t, 0 < t → ∀ y, P[fun ω => ψ t ω y | 𝓖 t] =ᵐ[P] 0)
    (hN : ∀ t, 0 ≤ t → Measurable[𝓖 t] fun ω x => M t ω x + ∫ u in (0 : ℝ)..t, (S u *ᵥ ψ u ω) x) {T : ℝ} (hT : 0 ≤ T)
    (hadd : IsAdditiveNoise 𝓕 (fun _ => 1) T (fun t ω => pathIntegral A (fun t => M t ω) t) P) :
    IsAdditiveNoise 𝓖 (fun _ => 1) T (fun t ω => pathIntegral A (fun t x => M t ω x + ∫ u in (0 : ℝ)..t, (S u *ᵥ ψ u ω) x) t) P := by
  have hform : (fun t ω => pathIntegral A (fun t x => M t ω x + ∫ u in (0 : ℝ)..t, (S u *ᵥ ψ u ω) x) t) =
      fun t ω => pathIntegral A (fun t => M t ω) t + fun x => ∫ u in (0 : ℝ)..t, drift σ (fun t => ψ t ω) u x := by
    funext t ω x
    exact pathIntegral_shift hS hA hAS (hM ω) (hψ ω) t x
  have hmeas (t : ℝ) (ht : t ∈ Icc 0 T) :
      Measurable[𝓖 t] fun ω => pathIntegral A (fun t => M t ω) t + fun x => ∫ u in (0 : ℝ)..t, drift σ (fun t => ψ t ω) u x := by
    have h1 := @measurable_pathIntegral X _ Ω (𝓖 t) (fun t ω x => M t ω x + ∫ u in (0 : ℝ)..t, (S u *ᵥ ψ u ω) x) A hA t ht.1
      (fun ω => continuous_shift hS (hM ω) (hψ ω)) fun r hr => (hN r hr.1).mono (𝓖.mono hr.2) le_rfl
    exact (congrFun hform t) ▸ h1
  rw [hform]
  refine gaussianInnovation X Ω P 𝓕 𝓖 T (fun _ => 1) (fun t ω => pathIntegral A (fun t => M t ω) t) (fun t ω => drift σ (fun t => ψ t ω) t) hT (fun _ _ => continuousOn_const)
    hadd hle (measurable_drift hσ hψ hψm) (drift_moment hσ hK T) (fun ω x => ?_) (fun t ht x => ?_) hmeas
  · exact ((continuous_mulVec_apply hσ (hψ ω) x).intervalIntegrable 0 T).congr_ae (ae_restrict_of_ae (drift_ae _ x))
  · rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [drift_zero]
      exact (condExp_zero (E := ℝ)).eventuallyEq
    · simp only [drift_of_ne h0.ne']
      exact condExp_linear (fun y => (hK t h0 y).1.integrable one_le_two) (hcond t h0)

end Phi44Eps.Proofs.ChainEquation
