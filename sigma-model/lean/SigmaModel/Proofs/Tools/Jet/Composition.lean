module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
These pointwise jet estimates give uniform constants for composition on a compact set,
including scalar functions and radial normalization (L3883–L3900).
Use `LiftFlatScore.JetAt.comp` for a single outer jet and
`LiftFlatScore.JetAt.compact` when only the outer function needs a uniform bound.
-/

public section

namespace SigmaModel.Tools

open Set LiftFlatScore

universe u v

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- One composition constant for all inner functions whose value lies in the compact set. -/
theorem jetAt_comp_compact (r : ℕ) {g : F → G} {K : Set F} (hK : IsCompact K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ r g y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {f : D → F} {x : D} {A : ℝ}, JetAt r f x A → f x ∈ K →
      JetAt r (g ∘ f) x (C * (max 1 A) ^ r) := by
  obtain ⟨B, hB, h⟩ := JetAt.compact hK hg
  refine ⟨r.factorial * B, ?_, fun hf hx => hf.comp (h _ hx)⟩
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  exact one_le_mul_of_one_le_of_one_le hfac hB

/-- Exponentiation with its value at the evaluation point as the prefactor. -/
theorem jetAt_exp {r : ℕ} {f : E → ℝ} {x : E} {A : ℝ} (hf : JetAt r f x A) :
    JetAt r (fun y => Real.exp (f y)) x
      (r.factorial * Real.exp (f x) * (max 1 A) ^ r) := by
  change JetAt r (Real.exp ∘ f) x _
  apply hf.comp
  refine ⟨Real.contDiff_exp.contDiffAt, fun j _ => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Logarithm of a function with value in a fixed compact positive set. -/
theorem jetAt_log (r : ℕ) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ y ∈ K, 0 < y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {f : D → ℝ} {x : D} {A : ℝ}, JetAt r f x A → f x ∈ K →
      JetAt r (fun y => Real.log (f y)) x (C * (max 1 A) ^ r) :=
  jetAt_comp_compact r hK fun y hy => Real.contDiffAt_log.mpr (hpos y hy).ne'

/-- Reciprocal of a function with value in a fixed compact positive set. -/
theorem jetAt_inv (r : ℕ) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ y ∈ K, 0 < y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {f : D → ℝ} {x : D} {A : ℝ}, JetAt r f x A → f x ∈ K →
      JetAt r (fun y => (f y)⁻¹) x (C * (max 1 A) ^ r) :=
  jetAt_comp_compact r hK fun y hy => contDiffAt_id.inv (hpos y hy).ne'

/-- Square root of a function with value in a fixed compact positive set. -/
theorem jetAt_sqrt (r : ℕ) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ y ∈ K, 0 < y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {f : D → ℝ} {x : D} {A : ℝ}, JetAt r f x A → f x ∈ K →
      JetAt r (fun y => Real.sqrt (f y)) x (C * (max 1 A) ^ r) :=
  jetAt_comp_compact r hK fun y hy => contDiffAt_id.sqrt (hpos y hy).ne'

/-- Radial normalization in a real inner product space on a compact nonzero set. -/
theorem jetAt_normalize (r : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} (hK : IsCompact K) (hne : ∀ y ∈ K, y ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {f : D → V} {x : D} {A : ℝ}, JetAt r f x A → f x ∈ K →
      JetAt r (fun y => ‖f y‖⁻¹ • f y) x (C * (max 1 A) ^ r) :=
  jetAt_comp_compact (g := fun y : V => ‖y‖⁻¹ • y) r hK fun y hy =>
    ((contDiffAt_norm ℝ (hne y hy)).inv (norm_ne_zero_iff.mpr (hne y hy))).smul contDiffAt_id

/-- Normalization on a norm annulus, with a constant independent of both space dimensions. -/
theorem jetAt_normalize_annulus (r : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {D : Type u} {V : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        {f : D → V} {x : D} {A : ℝ}, JetAt r f x A →
        a ≤ ‖f x‖ → ‖f x‖ ≤ b →
        JetAt r (fun y => ‖f y‖⁻¹ • f y) x (C * (max 1 A) ^ (2 * r + 1)) := by
  obtain ⟨C, hC, hcomp⟩ := jetAt_comp_compact (g := fun t : ℝ => (Real.sqrt t)⁻¹)
    r (isCompact_Icc (a := a ^ 2) (b := b ^ 2)) fun t ht => by
      have hp : 0 < t := (sq_pos_of_pos ha).trans_le ht.1
      exact (contDiffAt_id.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  refine ⟨2 ^ r * C * (2 ^ r) ^ r, ?_, ?_⟩
  · have htwo : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le htwo hC)
      (one_le_pow₀ htwo)
  intro D V _ _ _ _ f x A hf hax hxb
  let B := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  have hfb := hf.mono (le_max_right 1 A)
  have hs : JetAt r (fun y => ‖f y‖ ^ 2) x (2 ^ r * B * B) := by
    simpa only [real_inner_self_eq_norm_sq] using hfb.inner hfb
  have hx : ‖f x‖ ^ 2 ∈ Icc (a ^ 2) (b ^ 2) :=
    ⟨pow_le_pow_left₀ ha.le hax _, pow_le_pow_left₀ (norm_nonneg _) hxb _⟩
  have hφ := hcomp hs hx
  have hm : 1 ≤ (2 : ℝ) ^ r * B * B :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB) hB
  rw [max_eq_right hm] at hφ
  have hn := hφ.smul_fun hfb
  simp only [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_norm] at hn
  refine hn.mono ?_
  change 2 ^ r * (C * (2 ^ r * B * B) ^ r) * B ≤ 2 ^ r * C * (2 ^ r) ^ r * B ^ (2 * r + 1)
  apply le_of_eq
  rw [pow_add, pow_mul, mul_pow, mul_pow, pow_one, pow_two]
  ring

end SigmaModel.Tools
