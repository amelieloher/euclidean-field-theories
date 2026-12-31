module

public import Phi44.Proofs.S7.Levels.AliasWeights
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.BigOperators.Field
import Phi44.Proofs.S7.Levels.Dispersion
import Phi44.Proofs.S7.Levels.FormFactor

/-!
# Termwise real-axis comparison of reference symbols

We use the continuum expressions of paper line 751 to compare two finite aliases.
The comparison of the reciprocals in line 767 controls the constant mode as well.
-/

public section

open Finset

namespace Phi44.Proofs

@[expose] noncomputable def levelsLimitShape (q : Fin 4 → ℝ) (k : Site) : ℝ :=
  ∏ i, Real.sinc (levelsUnscaledAlias q k i / 2)

@[expose] noncomputable def levelsLimitDenom (ν t : ℝ) (q : Fin 4 → ℝ) (k : Site) : ℝ :=
  ν * (∑ i, levelsUnscaledAlias q k i ^ 2) + t

private theorem abs_sinc_alias_le {q : Fin 4 → ℝ} (hq : ∀ i, |q i| ≤ Real.pi) (k : Site) (i : Fin 4) :
    |Real.sinc (levelsUnscaledAlias q k i / 2)| ≤ (max 1 |(k i : ℝ)|)⁻¹ := by
  by_cases hk : k i = 0
  · simpa only [hk, Int.cast_zero, abs_zero, max_eq_left zero_le_one, inv_one] using
      Real.abs_sinc_le_one (levelsUnscaledAlias q k i / 2)
  have h₁ : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hangle : |(k i : ℝ)| ≤ |levelsUnscaledAlias q k i / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg (k i : ℝ))
    linarith only [h, levels_unscaledAlias_large hq i hk]
  have hangle₀ : 0 < |levelsUnscaledAlias q k i / 2| :=
    zero_lt_one.trans_le (h₁.trans hangle)
  rw [max_eq_right h₁, Real.sinc_of_ne_zero (abs_pos.mp hangle₀), abs_div]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hangle₀.le).trans
    (by simpa only [one_div] using inv_anti₀ (zero_lt_one.trans_le h₁) hangle)

private theorem prod_sub_one_le {ι : Type} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 1 ≤ f i ∧ f i ≤ 2) :
    ∏ i ∈ S, f i - 1 ≤ (2 : ℝ) ^ S.card * ∑ i ∈ S, (f i - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hfj := hf j (mem_insert_self ..)
    have hfs : ∀ i ∈ S, 1 ≤ f i ∧ f i ≤ 2 :=
      fun i hi => hf i (mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ S, (f i - 1) :=
      sum_nonneg fun i hi => sub_nonneg.mpr (hfs i hi).1
    have hp : (1 : ℝ) ≤ 2 ^ S.card := one_le_pow₀ (by norm_num)
    rw [prod_insert hj, sum_insert hj, card_insert_of_notMem hj, pow_succ]
    calc
      _ = (f j - 1) + f j * ((∏ i ∈ S, f i) - 1) := by ring
      _ ≤ (f j - 1) + f j * (2 ^ S.card * ∑ i ∈ S, (f i - 1)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ih hfs) (zero_le_one.trans hfj.1)) _
      _ ≤ (2 ^ S.card * 2) * (f j - 1) + 2 * (2 ^ S.card * ∑ i ∈ S, (f i - 1)) := by
        apply add_le_add
        · exact le_mul_of_one_le_left (sub_nonneg.mpr hfj.1)
            (hp.trans (le_mul_of_one_le_right (by positivity) (by norm_num)))
        · exact mul_le_mul_of_nonneg_right hfj.2 (by positivity)
      _ = _ := by ring

/-- The factor difference carries a quadratic small-momentum gain and retains
the product of the one-dimensional decay factors. -/
theorem levels_aliasShape_estimates {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {k : Site} (hk : k ∈ levelsCenteredAliases s) :
    let R := ∑ i, levelsUnscaledAlias q k i ^ 2
    let B := levelsAliasWeight k
    |levelsLimitShape q k| ≤ B ∧
    |levelsAliasShape s q k| ≤ 16 * B ∧
    |levelsAliasShape s q k - levelsLimitShape q k| ≤ 2 * B * R / (s : ℝ) ^ 2 := by
  let R := ∑ i, levelsUnscaledAlias q k i ^ 2
  let B := levelsAliasWeight k
  let u (i : Fin 4) := (Real.sinc (levelsAliasAngle s q k i / 2))⁻¹
  have hu (i : Fin 4) := levels_sinc_reciprocal (x := levelsAliasAngle s q k i / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (levels_centeredAlias_angle hs hq hk i) (by norm_num))
  have hfact : levelsAliasShape s q k = levelsLimitShape q k * ∏ i, u i := by
    rw [levelsAliasShape, levelsLimitShape, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact levels_aliasFactor_sinc (levelsUnscaledAlias q k i) (levels_centeredAlias_angle hs hq hk i)
  have hF : |levelsLimitShape q k| ≤ B := by
    rw [levelsLimitShape, Finset.abs_prod]
    change _ ≤ ∏ i : Fin 4, (max 1 |(k i : ℝ)|)⁻¹
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_sinc_alias_le hq k i)
  have hB := (abs_nonneg _).trans hF
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hlow : 1 ≤ ∏ i, u i := Finset.one_le_prod₀ (fun i _ => (hu i).1)
  have hhigh : ∏ i, u i ≤ 16 := by
    calc
      _ ≤ ∏ _ : Fin 4, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (hu i).1) (fun i _ => (hu i).2.1)
      _ = _ := by norm_num
  have herr : (∏ i, u i) - 1 ≤ 2 * R / (s : ℝ) ^ 2 := by
    have h := prod_sub_one_le Finset.univ u (fun i _ => ⟨(hu i).1, (hu i).2.1⟩)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hsum : ∑ i, (u i - 1) ≤ R / (12 * (s : ℝ) ^ 2) := by
      dsimp [R]
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      refine (le_abs_self _).trans ((hu i).2.2.trans_eq ?_)
      rw [levelsAliasAngle]
      ring
    refine h.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
    calc
      _ = (4 / 3) * (R / (s : ℝ) ^ 2) := by norm_num; ring
      _ ≤ 2 * (R / (s : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  change |levelsLimitShape q k| ≤ B ∧ _ ∧ _
  refine ⟨hF, ?_, ?_⟩
  · rw [hfact, abs_mul, abs_of_nonneg (zero_le_one.trans hlow)]
    simpa only [mul_comm B] using mul_le_mul hF hhigh (zero_le_one.trans hlow) hB
  · rw [hfact, ← mul_sub_one, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlow)]
    refine (mul_le_mul hF herr (sub_nonneg.mpr hlow) hB).trans_eq ?_
    ring

private theorem levels_term_error {X Y A Ainf H E R s : ℝ}
    (hA : 0 < A) (hR : R ≤ 8 * A)
    (hY : |Y| ≤ H) (hX : |X - Y| ≤ E * R / s ^ 2)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hrec : |A⁻¹ - Ainf⁻¹| ≤ 4 / s ^ 2) :
    |X / A - Y / Ainf| ≤ (8 * E + 4 * H) / s ^ 2 := by
  rw [show X / A - Y / Ainf = (X - Y) / A + Y * (A⁻¹ - Ainf⁻¹) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_of_pos hA, abs_mul]
  have hFirst : |X - Y| / A ≤ 8 * E / s ^ 2 := by
    apply (div_le_iff₀ hA).mpr
    refine hX.trans ?_
    calc
      _ = (E / s ^ 2) * R := by ring
      _ ≤ (E / s ^ 2) * (8 * A) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  exact (add_le_add hFirst (mul_le_mul hY hrec (abs_nonneg _) hH)).trans_eq (by ring)

/-- Real termwise errors for both the covariance and the numerator of the profile symbol. -/
theorem levels_aliasTerm_errors {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {k : Site} (hk : k ∈ levelsCenteredAliases s)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) :
    let f := levelsAliasShape s q k
    let f₀ := levelsLimitShape q k
    let A := levelsAliasDenom s ν t q k
    let Ainf := levelsLimitDenom ν t q k
    let B := levelsAliasWeight k
    0 < A ∧ |f / A - f₀ / Ainf| ≤ 20 * B / (s : ℝ) ^ 2 ∧
      |f ^ 2 / A - f₀ ^ 2 / Ainf| ≤ 276 * B ^ 2 / (s : ℝ) ^ 2 := by
  let R := ∑ i, levelsUnscaledAlias q k i ^ 2
  let B := levelsAliasWeight k
  let f := levelsAliasShape s q k
  let f₀ := levelsLimitShape q k
  let A := levelsAliasDenom s ν t q k
  let Ainf := levelsLimitDenom ν t q k
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs.pos
  have hB : 0 ≤ B := by dsimp [B, levelsAliasWeight]; positivity
  obtain ⟨hAl, _, hrec⟩ := levels_reciprocal_dispersion s hs₀ (levelsUnscaledAlias q k)
    (levels_centeredAlias_angle hs hq hk) hν ht
  change R / 8 + t ≤ A at hAl
  have hA : 0 < A := (by positivity : 0 < R / 8 + t).trans_le hAl
  have hAR : R ≤ 8 * A := by linarith only [hAl, ht]
  obtain ⟨hf₀, hf, hdiff⟩ := levels_aliasShape_estimates hs hq hk
  change |f₀| ≤ B at hf₀
  change |f| ≤ 16 * B at hf
  change |f - f₀| ≤ 2 * B * R / (s : ℝ) ^ 2 at hdiff
  refine ⟨hA, ?_, ?_⟩
  · exact (levels_term_error hA hAR hf₀ hdiff (by positivity) hB hrec).trans_eq (by ring)
  have hsq₀ : |f₀ ^ 2| ≤ B ^ 2 := by
    rw [abs_sq, ← sq_abs f₀]
    exact pow_le_pow_left₀ (abs_nonneg _) hf₀ 2
  have hsq : |f ^ 2 - f₀ ^ 2| ≤ (34 * B ^ 2) * R / (s : ℝ) ^ 2 := by
    rw [show f ^ 2 - f₀ ^ 2 = (f - f₀) * (f + f₀) by ring, abs_mul]
    have hsum : |f + f₀| ≤ 17 * B := (abs_add_le ..).trans (by linarith only [hf, hf₀])
    calc
      _ ≤ (2 * B * R / (s : ℝ) ^ 2) * (17 * B) := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact (levels_term_error hA hAR hsq₀ hsq (by positivity) (by positivity) hrec).trans_eq (by ring)

end Phi44.Proofs
