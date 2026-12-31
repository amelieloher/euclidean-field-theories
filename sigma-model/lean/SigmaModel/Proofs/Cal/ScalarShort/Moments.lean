module

public import SigmaModel.Proofs.Stiff.Interpolation.Moments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Moment doubling for CalScalarShort, P2:L5025–5029

A variance estimate for the powers of a centered real observable gives bounds
at every finite moment order.
-/

public section

namespace SigmaModel.CalScalarShort

open MeasureTheory
open scoped ENNReal NNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem power_absorb {x a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    a^2 * |x|^(2*m-2) ≤ a^(2*m) + |x|^(2*m) := by
  have hpow : 2*m-2+2 = 2*m := by omega
  by_cases h : |x| ≤ a
  · have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) h (2*m-2))
      (sq_nonneg a)
    rw [← pow_add, add_comm 2, hpow] at h₁
    exact h₁.trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
  · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (le_of_not_ge h) 2)
      (pow_nonneg (abs_nonneg x) (2*m-2))
    rw [← pow_add, add_comm 2, hpow] at h₁
    exact h₁.trans (le_add_of_nonneg_left (pow_nonneg ha _))

private theorem moment_step {f : Ω → ℝ} (hf : ∀ m : ℕ, Integrable (fun x => |f x|^m) μ)
    {σ C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) {m : ℕ} (hm : 1 ≤ m)
    (hvar : (∫ x, |f x|^(2*m) ∂μ) ≤
      (∫ x, |f x|^m ∂μ)^2 + σ^2 * (m : ℝ)^2 * (∫ x, |f x|^(2*m-2) ∂μ))
    (hprev : (∫ x, |f x|^m ∂μ) ≤ (C*σ)^m) :
    (∫ x, |f x|^(2*m) ∂μ) ≤ ((2*C+4*m)*σ)^(2*m) := by
  let a := 2*(m : ℝ)*σ
  have ha : 0 ≤ a := by positivity
  have hmom := integral_mono ((hf (2*m-2)).const_mul (a^2))
    ((integrable_const (a^(2*m))).add (hf (2*m))) (fun x => power_absorb ha hm (x := f x))
  simp only [Pi.add_apply] at hmom
  rw [integral_const_mul, integral_add (integrable_const _) (hf (2*m)), integral_const] at hmom
  simp only [probReal_univ, one_smul] at hmom
  have hp := pow_le_pow_left₀ (integral_nonneg fun x => pow_nonneg (abs_nonneg _) _)
    hprev 2
  rw [← pow_mul, mul_comm m 2] at hp
  have hlarge0 : 0 ≤ C*σ+a := by positivity
  have hn : 2*m ≠ 0 := by omega
  have hadd : (C*σ)^(2*m) + a^(2*m) ≤ (C*σ+a)^(2*m) :=
    pow_add_pow_le (mul_nonneg hC hσ) ha hn
  have hsmall : (C*σ)^(2*m) ≤ (C*σ+a)^(2*m) :=
    (le_add_of_nonneg_right (pow_nonneg ha _)).trans hadd
  have hmul : a^2 = 4 * (σ^2 * (m : ℝ)^2) := by dsimp [a]; ring
  rw [hmul, mul_assoc] at hmom
  have hbound : (∫ x, |f x|^(2*m) ∂μ) ≤ 2*(C*σ+a)^(2*m) := by
    linarith only [hvar, hmom, hp, hadd, hsmall, pow_nonneg hlarge0 (2*m)]
  refine hbound.trans ?_
  rw [show (2*C+4*m)*σ = 2*(C*σ+a) by dsimp [a]; ring, mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn) (pow_nonneg hlarge0 _)

/-- The moment constants can be chosen uniformly over the measure, observable and scale. -/
theorem lp_of_power_variance (p : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → ℝ) (_hfm : AEStronglyMeasurable f μ) (σ : ℝ), 0 ≤ σ →
      (∀ m : ℕ, Integrable (fun x => |f x|^m) μ) → (∫ x, |f x|^2 ∂μ) ≤ σ^2 →
      (∀ m : ℕ, 2 ≤ m → (∫ x, |f x|^(2*m) ∂μ) ≤
        (∫ x, |f x|^m ∂μ)^2 + σ^2 * (m : ℝ)^2 * (∫ x, |f x|^(2*m-2) ∂μ)) →
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ C*σ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (p : ℝ)
  have hm : n ≤ 2^(n+1) := (Nat.le_succ n).trans Nat.lt_two_pow_self.le
  have hn' : p ≤ (n : ℝ≥0) := by exact_mod_cast hn
  have hp : (p : ℝ≥0∞) ≤ (2^(n+1) : ℕ) := by
    exact (ENNReal.coe_le_coe.mpr hn').trans (Nat.cast_le.mpr hm)
  have hk : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Ω → ℝ) (σ : ℝ), 0 ≤ σ →
        (∀ m : ℕ, Integrable (fun x => |f x|^m) μ) → (∫ x, |f x|^2 ∂μ) ≤ σ^2 →
        (∀ m : ℕ, 2 ≤ m → (∫ x, |f x|^(2*m) ∂μ) ≤
          (∫ x, |f x|^m ∂μ)^2 + σ^2 * (m : ℝ)^2 * (∫ x, |f x|^(2*m-2) ∂μ)) →
        (∫ x, |f x|^(2^(k+1)) ∂μ) ≤ (C*σ)^(2^(k+1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, one_pos, ?_⟩
      intro Ω _ μ _ f σ hσ hf hb hvar
      simpa using hb
    | succ k ih =>
      obtain ⟨C, hC, ih⟩ := ih
      let m := 2^(k+1)
      have hm : 2 ≤ m := le_self_pow₀ (by decide) (by omega)
      refine ⟨2*C+4*m, by positivity, ?_⟩
      intro Ω _ μ _ f σ hσ hf hb hvar
      rw [show 2^(k+1+1) = 2*m by simp [m, pow_succ, mul_comm]]
      exact moment_step hf hσ hC.le (by omega) (hvar m hm) (ih μ f σ hσ hf hb hvar)
  obtain ⟨C, hC, h⟩ := hk n
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ f hfm σ hσ hf hb hvar
  have hCn : 0 ≤ C*σ := mul_nonneg hC.le hσ
  obtain ⟨hMem, hLp⟩ := ConditionalInterpolation.lp_of_moment
    (f := fun x => |f x|) (by simpa only [Real.norm_eq_abs] using hfm.norm)
    (fun x => abs_nonneg _) (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (hf _)
    hCn (h μ f σ hσ hf hb hvar) hp
  have he : eLpNorm (fun x => |f x|) (p : ℝ≥0∞) μ = eLpNorm f (p : ℝ≥0∞) μ := by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm f hfm
  rw [he] at hLp
  have hMem' := (memLp_norm_iff hfm).mp (by simpa only [Real.norm_eq_abs] using hMem)
  exact ⟨hMem', by
    unfold euclidLp
    simpa only [ENNReal.toReal_ofReal hCn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hLp⟩

end SigmaModel.CalScalarShort
