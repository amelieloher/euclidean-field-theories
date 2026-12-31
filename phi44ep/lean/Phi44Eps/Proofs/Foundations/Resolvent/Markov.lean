module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Markov operators are contractions of every `L^m`

A bounded operator `T` of `L²(μ)`, `μ` a probability measure, which preserves positivity, the constants and the mean satisfies `‖T f‖_{L^m} ≤ ‖f‖_{L^m}` for `1 ≤ m ≤ ∞` (paper, line 6195). The function `|x|^m`
is a countable supremum of affine functions, and `T` applied to a finite maximum of functions is at least the maximum of the images. No integrability is needed besides `f ∈ L²`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.ResolventForm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- An operator of `L²` which preserves positivity, the constants and the mean. -/
structure IsMarkov (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop where
  nonneg : ∀ f, 0 ≤ f → 0 ≤ T f
  const : ∀ c : ℝ, T (Lp.const 2 μ c) = Lp.const 2 μ c
  mean : ∀ f, ∫ a, T f a ∂μ = ∫ a, f a ∂μ

/-- The maximum of `0` and of the first `n` functions `a_i g + c_i`. -/
private noncomputable def env (a c : ℕ → ℝ) (g : Lp ℝ 2 μ) : ℕ → Lp ℝ 2 μ
  | 0 => 0
  | n + 1 => env a c g n ⊔ (a n • g + Lp.const 2 μ (c n))

private theorem env_mono (a c : ℕ → ℝ) (g : Lp ℝ 2 μ) : Monotone (env a c g) := monotone_nat_of_le_succ fun _ => le_sup_left

private theorem env_nonneg (a c : ℕ → ℝ) (g : Lp ℝ 2 μ) (n : ℕ) : 0 ≤ env a c g n := env_mono a c g n.zero_le

private theorem coeFn_affine (a c : ℝ) (g : Lp ℝ 2 μ) : ∀ᵐ x ∂μ, (a • g + Lp.const 2 μ c : Lp ℝ 2 μ) x = a * g x + c := by
  filter_upwards [Lp.coeFn_add (a • g) (Lp.const 2 μ c), Lp.coeFn_smul a g, Lp.coeFn_const (p := 2) (μ := μ) c] with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃]
  rfl

private theorem env_le {a c : ℕ → ℝ} {ψ : ℝ → ℝ} (h₀ : ∀ x, 0 ≤ ψ x) (h : ∀ i x, a i * x + c i ≤ ψ x) (g : Lp ℝ 2 μ) (n : ℕ) : ∀ᵐ x ∂μ, env a c g n x ≤ ψ (g x) := by
  induction n with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [env, hx]
    exact h₀ _
  | succ n ih =>
    filter_upwards [ih, Lp.coeFn_sup (env a c g n) (a n • g + Lp.const 2 μ (c n)), coeFn_affine (a n) (c n) g] with x h₁ h₂ h₃
    rw [env, h₂, Pi.sup_apply, h₃]
    exact sup_le h₁ (h n _)

private theorem le_env (a c : ℕ → ℝ) (g : Lp ℝ 2 μ) (n : ℕ) : ∀ᵐ x ∂μ, a n * g x + c n ≤ env a c g (n + 1) x := by
  filter_upwards [Lp.coeFn_sup (env a c g n) (a n • g + Lp.const 2 μ (c n)), coeFn_affine (a n) (c n) g] with x h₂ h₃
  rw [env, h₂, Pi.sup_apply, h₃]
  exact le_sup_right

namespace IsMarkov

variable {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : IsMarkov T)

include hT

theorem mono {f g : Lp ℝ 2 μ} (h : f ≤ g) : T f ≤ T g := by
  have h₁ := hT.nonneg _ (sub_nonneg.2 h)
  rwa [map_sub, sub_nonneg] at h₁

private theorem env_apply_le (a c : ℕ → ℝ) (f : Lp ℝ 2 μ) (n : ℕ) : env a c (T f) n ≤ T (env a c f n) := by
  induction n with
  | zero => exact (map_zero T).ge
  | succ n ih =>
    refine sup_le (ih.trans (hT.mono le_sup_left)) ?_
    have h := hT.mono (le_sup_right : a n • f + Lp.const 2 μ (c n) ≤ env a c f (n + 1))
    rwa [map_add, map_smul, hT.const] at h

omit hT [IsProbabilityMeasure μ] in
private theorem lintegral_ofReal [IsFiniteMeasure μ] {g : Lp ℝ 2 μ} (hg : 0 ≤ g) : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ENNReal.ofReal (∫ x, g x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal ((Lp.memLp g).integrable one_le_two) ((Lp.coeFn_nonneg g).2 hg)).symm

/-- Jensen's inequality for a nonnegative convex function. -/
theorem lintegral_convex_le {ψ : ℝ → ℝ} (h₀ : ∀ x, 0 ≤ ψ x) (hψ : ConvexOn ℝ univ ψ) (hc : Continuous ψ) (f : Lp ℝ 2 μ) :
    ∫⁻ x, ENNReal.ofReal (ψ (T f x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (ψ (f x)) ∂μ := by
  obtain ⟨l, c, hle, hsup⟩ := hψ.real_univ_sSup_of_nat_affine_eq hc.lowerSemicontinuous
  let a : ℕ → ℝ := fun i => l i 1
  have hl (i : ℕ) (x : ℝ) : l i x = a i * x := by
    have := (l i).map_smul x 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [this, mul_comm]
  have hle' (i : ℕ) (x : ℝ) : a i * x + c i ≤ ψ x := (hl i x) ▸ hle i x
  have hsup' (x : ℝ) : ψ x = ⨆ i, (a i * x + c i) := by
    rw [← congrFun hsup x, iSup_apply]
    exact iSup_congr fun i => congrArg (· + c i) (hl i x)
  calc ∫⁻ x, ENNReal.ofReal (ψ (T f x)) ∂μ ≤ ∫⁻ x, ⨆ n, ENNReal.ofReal (env a c (T f) n x) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_all_iff.2 (le_env a c (T f))] with x hx
        by_cases ht : (⨆ n, ENNReal.ofReal (env a c (T f) n x)) = ∞
        · rw [ht]
          exact le_top
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [hsup']
        refine ciSup_le fun i => (hx i).trans ?_
        exact (ENNReal.ofReal_le_iff_le_toReal ht).1 (le_iSup (fun n => ENNReal.ofReal (env a c (T f) n x)) (i + 1))
    _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (env a c (T f) n x) ∂μ := by
        refine lintegral_iSup' (fun n => (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal) ?_
        have h (n : ℕ) : ∀ᵐ x ∂μ, env a c (T f) n x ≤ env a c (T f) (n + 1) x := (Lp.coeFn_le _ _).2 (env_mono _ _ _ n.le_succ)
        filter_upwards [ae_all_iff.2 h] with x hx
        exact monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (hx n)
    _ ≤ ∫⁻ x, ENNReal.ofReal (ψ (f x)) ∂μ := by
        refine iSup_le fun n => ?_
        calc _ ≤ ∫⁻ x, ENNReal.ofReal (T (env a c f n) x) ∂μ :=
              lintegral_mono_ae (((Lp.coeFn_le _ _).2 (hT.env_apply_le a c f n)).mono fun x hx => ENNReal.ofReal_le_ofReal hx)
          _ = ∫⁻ x, ENNReal.ofReal (env a c f n x) ∂μ := by
              rw [lintegral_ofReal (hT.nonneg _ (env_nonneg a c f n)), hT.mean, lintegral_ofReal (env_nonneg a c f n)]
          _ ≤ _ := lintegral_mono_ae ((env_le h₀ hle' f n).mono fun x hx => ENNReal.ofReal_le_ofReal hx)

private theorem essSup_le (f : Lp ℝ 2 μ) : eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ := by
  rcases eq_or_ne (eLpNorm f ∞ μ) ∞ with h | h
  · rw [h]
    exact le_top
  let M := (eLpNorm f ∞ μ).toReal
  have hM : ∀ᵐ x ∂μ, |f x| ≤ M := by
    have h₁ := ae_le_eLpNormEssSup (f := f) (μ := μ)
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at h₁
    filter_upwards [h₁] with x hx
    have := ENNReal.toReal_mono h hx
    rwa [toReal_enorm] at this
  have h₁ : f ≤ Lp.const 2 μ M := (Lp.coeFn_le _ _).1 (by
    filter_upwards [hM, Lp.coeFn_const (p := 2) (μ := μ) M] with x hx h₂
    rw [h₂]
    exact (abs_le.1 hx).2)
  have h₂ : Lp.const 2 μ (-M) ≤ f := (Lp.coeFn_le _ _).1 (by
    filter_upwards [hM, Lp.coeFn_const (p := 2) (μ := μ) (-M)] with x hx h₂
    rw [h₂]
    exact (abs_le.1 hx).1)
  have h₃ := (Lp.coeFn_le _ _).2 (hT.mono h₁)
  have h₄ := (Lp.coeFn_le _ _).2 (hT.mono h₂)
  rw [hT.const] at h₃ h₄
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine (eLpNormEssSup_le_of_ae_bound (C := M) ?_).trans_eq (ENNReal.ofReal_toReal h)
  filter_upwards [h₃, h₄, Lp.coeFn_const (p := 2) (μ := μ) M, Lp.coeFn_const (p := 2) (μ := μ) (-M)] with x h₅ h₆ h₇ h₈
  rw [h₇] at h₅
  rw [h₈] at h₆
  exact abs_le.2 ⟨h₆, h₅⟩

theorem eLpNorm_le {m : ℝ≥0∞} (hm : 1 ≤ m) (f : Lp ℝ 2 μ) : eLpNorm (T f) m μ ≤ eLpNorm f m μ := by
  rcases eq_or_ne m ∞ with rfl | h
  · exact hT.essSup_le f
  have hm₀ : m ≠ 0 := (one_pos.trans_le hm).ne'
  have hp : 1 ≤ m.toReal := by simpa using ENNReal.toReal_mono h hm
  have hψ : ConvexOn ℝ univ fun x : ℝ => |x| ^ m.toReal := by
    have hi : (fun x : ℝ => |x|) '' univ ⊆ Ici 0 := by
      rintro _ ⟨x, -, rfl⟩
      exact abs_nonneg x
    have hci : Convex ℝ ((fun x : ℝ => |x|) '' univ) := by
      have : (fun x : ℝ => |x|) '' univ = Ici 0 := hi.antisymm fun x hx => ⟨x, trivial, abs_of_nonneg hx⟩
      rw [this]
      exact convex_Ici 0
    exact ConvexOn.comp ((convexOn_rpow hp).subset hi hci) (convexOn_norm convex_univ)
      ((Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hp)).mono hi)
  have key := hT.lintegral_convex_le (ψ := fun x => |x| ^ m.toReal) (fun x => by positivity) hψ (continuous_abs.rpow_const fun _ => Or.inr (zero_le_one.trans hp)) f
  have e (g : Lp ℝ 2 μ) : ∫⁻ x, ‖g x‖ₑ ^ m.toReal ∂μ = ∫⁻ x, ENNReal.ofReal (|g x| ^ m.toReal) ∂μ :=
    lintegral_congr fun x => by rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans hp)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hm₀ h (Lp.aestronglyMeasurable _), eLpNorm_eq_lintegral_rpow_enorm_toReal hm₀ h (Lp.aestronglyMeasurable _), e, e]
  exact ENNReal.rpow_le_rpow key (by positivity)

end IsMarkov

end Phi44Eps.Proofs.ResolventForm
