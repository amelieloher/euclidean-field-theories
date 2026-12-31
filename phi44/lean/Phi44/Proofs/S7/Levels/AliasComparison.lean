module

public import Phi44.Proofs.S7.Levels.AliasIndex
import Phi44.Proofs.S7.Levels.AliasTerms
import Phi44.Proofs.S7.Levels.Dispersion
import Phi44.Proofs.S7.Levels.FormFactor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Field

/-!
# Real Fourier symbols across consecutive meshes

The covariance comparison uses the approximation at real momenta from paper
lines 765–769. The comparison for the conditional mean uses the symbol in
line 605 and summability of the alias bounds from line 671.
-/

public section

open Finset

namespace Phi44.Proofs

@[expose] noncomputable def levelsCovSymbol (b m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  tau b m + ∑ k ∈ levelsCenteredAliases (b ^ m),
    levelsAliasShape (b ^ m) q k ^ 2 / levelsAliasDenom (b ^ m) ν t q k

@[expose] noncomputable def levelsPaddedShape (s : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Site) : ℝ :=
  if k ∈ levelsCenteredAliases s then levelsAliasShape s q k / levelsAliasDenom s ν t q k else 0

@[expose] noncomputable def levelsMeanSymbol (b m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Site) : ℝ :=
  levelsPaddedShape (b ^ m) ν t q k / levelsCovSymbol b m ν t q

private theorem centeredAlias_subset {s l : ℕ} (h : l ≤ s) :
    levelsCenteredAliases l ⊆ levelsCenteredAliases s := by
  intro k hk
  simp only [levelsCenteredAliases, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  intro i
  have hc : (l : ℤ) ≤ s := by exact_mod_cast h
  have hh := hk i
  omega

private theorem centeredAlias_zero (s : ℕ) [NeZero s] : (0 : Site) ∈ levelsCenteredAliases s := by
  simp only [levelsCenteredAliases, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
  intro _
  have hs : (0 : ℤ) < s := by exact_mod_cast NeZero.pos s
  omega

private theorem levels_alias_bounds_nonzero {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {k : Site} (hk : k ∈ levelsCenteredAliases s) (hk₀ : k ≠ 0)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) :
    let f := levelsAliasShape s q k
    let A := levelsAliasDenom s ν t q k
    let W := levelsAliasMajorant k
    let U := levelsAliasRadius k
    |f / A| ≤ 128 * W / U ∧ |f ^ 2 / A| ≤ 2048 * W / U ^ 2 := by
  let f := levelsAliasShape s q k
  let A := levelsAliasDenom s ν t q k
  let W := levelsAliasMajorant k
  let U := levelsAliasRadius k
  let B := levelsAliasWeight k
  have hU : 0 < U := zero_lt_one.trans_le (levels_one_le_aliasRadius k)
  have hB : 0 ≤ B := by dsimp [B, levelsAliasWeight]; positivity
  have hW : 0 ≤ W := by dsimp [W, levelsAliasMajorant]; positivity
  have hR := levels_aliasRadius_sq_le hq hk₀
  obtain ⟨hl, _, _⟩ := levels_reciprocal_dispersion s (Nat.cast_pos.mpr hs.pos)
    (levelsUnscaledAlias q k) (levels_centeredAlias_angle hs hq hk) hν ht
  change _ ≤ A at hl
  have hla : U ^ 2 / 8 ≤ A := by linarith only [hR, hl, ht]
  have hA : 0 < A := (by positivity : 0 < U ^ 2 / 8).trans_le hla
  obtain ⟨_, hf, _⟩ := levels_aliasShape_estimates hs hq hk
  change |f| ≤ 16 * B at hf
  change |f / A| ≤ 128 * W / U ∧ |f ^ 2 / A| ≤ 2048 * W / U ^ 2
  rw [abs_div, abs_div, abs_of_pos hA, abs_sq]
  constructor
  · calc
      _ ≤ (16 * B) / (U ^ 2 / 8) :=
        (div_le_div_of_nonneg_right hf hA.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hla)
      _ ≤ (16 * (U * W)) / (U ^ 2 / 8) := by
        gcongr
        exact levels_aliasWeight_le k
      _ = _ := by field_simp [hU.ne']; ring
  · calc
      _ = |f| ^ 2 / A := by rw [sq_abs]
      _ ≤ (16 * B) ^ 2 / (U ^ 2 / 8) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hf 2) hA.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hla)
      _ = 2048 * B ^ 2 / U ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        exact levels_aliasWeight_sq_le k

private noncomputable def paddedCovTerm (s : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Site) : ℝ :=
  if k ∈ levelsCenteredAliases s then levelsAliasShape s q k ^ 2 / levelsAliasDenom s ν t q k else 0

private theorem levels_padded_term_comparison {s l : ℕ} [NeZero s] [NeZero l]
    (hs : Odd s) (hl : Odd l) (hls : l ≤ s) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {k : Site} (hk : k ∈ levelsCenteredAliases s)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) :
    |levelsPaddedShape s ν t q k - levelsPaddedShape l ν t q k| ≤
        256 * levelsAliasMajorant k / l ∧
    |paddedCovTerm s ν t q k - paddedCovTerm l ν t q k| ≤
        8192 * levelsAliasMajorant k / (l : ℝ) ^ 2 := by
  let B := levelsAliasWeight k
  let W := levelsAliasMajorant k
  let U := levelsAliasRadius k
  have hU : 0 < U := zero_lt_one.trans_le (levels_one_le_aliasRadius k)
  have hB : 0 ≤ B := by dsimp [B, levelsAliasWeight]; positivity
  have hW : 0 ≤ W := by dsimp [W, levelsAliasMajorant]; positivity
  have hl₀ : (0 : ℝ) < l := Nat.cast_pos.mpr hl.pos
  have hl₁ : (l : ℝ) ≤ s := Nat.cast_le.mpr hls
  by_cases hk' : k ∈ levelsCenteredAliases l
  · obtain ⟨_, hsJ, hsC⟩ := levels_aliasTerm_errors hs hq hk hν ht
    obtain ⟨_, hlJ, hlC⟩ := levels_aliasTerm_errors hl hq hk' hν ht
    have hu := levels_aliasRadius_le_width hl hk'
    have hBW : B ≤ (l : ℝ) * W := (levels_aliasWeight_le k).trans (mul_le_mul_of_nonneg_right hu hW)
    have hsum (C : ℝ) (hC : 0 ≤ C) :
        C / (s : ℝ) ^ 2 + C / (l : ℝ) ^ 2 ≤ 2 * C / (l : ℝ) ^ 2 := by
      have hh := div_le_div_of_nonneg_left hC (sq_pos_of_pos hl₀) (pow_le_pow_left₀ hl₀.le hl₁ 2)
      linarith only [hh, show 2 * C / (l : ℝ) ^ 2 = 2 * (C / (l : ℝ) ^ 2) by ring]
    simp only [levelsPaddedShape, paddedCovTerm, ite_eq_left hk, ite_eq_left hk']
    constructor
    · refine (abs_sub_le _ (levelsLimitShape q k / levelsLimitDenom ν t q k) _).trans ?_
      rw [abs_sub_comm (_ / _) (levelsAliasShape l q k / _)]
      refine (add_le_add hsJ hlJ).trans ((hsum (20 * B) (by positivity)).trans ?_)
      calc
        _ ≤ 2 * (20 * ((l : ℝ) * W)) / (l : ℝ) ^ 2 := by gcongr
        _ = 40 * W / l := by field_simp [hl₀.ne']; ring
        _ ≤ _ := by gcongr; norm_num
    · refine (abs_sub_le _ (levelsLimitShape q k ^ 2 / levelsLimitDenom ν t q k) _).trans ?_
      rw [abs_sub_comm (_ / _) (levelsAliasShape l q k ^ 2 / _)]
      refine (add_le_add hsC hlC).trans ((hsum (276 * B ^ 2) (by positivity)).trans ?_)
      have h := levels_aliasWeight_sq_le k
      change 2 * (276 * B ^ 2) / (l : ℝ) ^ 2 ≤ 8192 * W / (l : ℝ) ^ 2
      apply div_le_div_of_nonneg_right _ (by positivity)
      change B ^ 2 ≤ W at h
      linarith only [h, hW]
  · have hk₀ : k ≠ 0 := fun h => hk' (h ▸ centeredAlias_zero l)
    have hu : (l : ℝ) / 2 ≤ U := levels_width_le_aliasRadius hl hk'
    obtain ⟨hJ, hC⟩ := levels_alias_bounds_nonzero hs hq hk hk₀ hν ht
    simp only [levelsPaddedShape, paddedCovTerm, ite_eq_left hk, ite_eq_right hk', sub_zero]
    constructor
    · refine hJ.trans ?_
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hu).trans_eq (by ring)
    · refine hC.trans ?_
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hu 2)).trans_eq (by ring)

private theorem levels_center_shape_lower {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) : (1 / 16 : ℝ) ≤ levelsAliasShape s q 0 := by
  have h0 := centeredAlias_zero s
  calc
    _ = ∏ _ : Fin 4, (1 / 2 : ℝ) := by norm_num
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
      intro i _
      have hr : levelsUnscaledAlias q 0 i = q i := by
        simp [levelsUnscaledAlias]
      have hq' : |q i / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (hq i) (by norm_num)
      obtain ⟨h₁, h₂, _⟩ := levels_sinc_reciprocal hq'
      have hpos : 0 < Real.sinc (q i / 2) := inv_pos.mp (zero_lt_one.trans_le h₁)
      have hl : 1 / 2 ≤ Real.sinc (q i / 2) := by
        simpa only [one_div] using (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)).mp h₂
      have hangle := levels_centeredAlias_angle hs hq h0 i
      rw [show levelsAliasAngle s q 0 i = levelsUnscaledAlias q 0 i / s from rfl,
        levels_aliasFactor_sinc _ hangle, hr]
      refine hl.trans (le_mul_of_one_le_right hpos.le ?_)
      have hm : |q i / (s : ℝ) / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (by simpa only [levelsAliasAngle, hr] using hangle) (by norm_num)
      exact (levels_sinc_reciprocal hm).1

private theorem levels_covSymbol_lower {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (1 / 65536 : ℝ) ≤ levelsCovSymbol b m ν t q := by
  let s := b ^ m
  have hs : Odd s := hb.pow
  have h0 := centeredAlias_zero s
  have hshape := levels_center_shape_lower hs hq
  obtain ⟨_, hA, _⟩ := levels_reciprocal_dispersion s (Nat.cast_pos.mpr hs.pos)
    (levelsUnscaledAlias q 0) (levels_centeredAlias_angle hs hq h0) hν ht.1
  change levelsAliasDenom s ν t q 0 ≤ _ at hA
  have hqSq : ∑ i, levelsUnscaledAlias q 0 i ^ 2 ≤ 64 := by
    calc
      _ ≤ ∑ _ : Fin 4, (16 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : |q i| ≤ 4 := (hq i).trans Real.pi_lt_four.le
        simpa [levelsUnscaledAlias] using (show (q i) ^ 2 ≤ 16 by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num))
      _ = _ := by norm_num
  have hA₂ : levelsAliasDenom s ν t q 0 ≤ 256 := by
    linarith only [hA, hqSq, ht.2]
  have hA₁ := (levels_aliasTerm_errors hs hq h0 hν ht.1).1
  calc
    _ = (1 / 16 : ℝ) ^ 2 / 256 := by norm_num
    _ ≤ levelsAliasShape s q 0 ^ 2 / levelsAliasDenom s ν t q 0 :=
      (div_le_div_of_nonneg_left (by norm_num) hA₁ hA₂).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hshape 2) hA₁.le)
    _ ≤ ∑ k ∈ levelsCenteredAliases s, levelsAliasShape s q k ^ 2 / levelsAliasDenom s ν t q k :=
      Finset.single_le_sum (fun k hk =>
        div_nonneg (sq_nonneg _) (levels_aliasTerm_errors hs hq hk hν ht.1).1.le) h0
    _ ≤ levelsCovSymbol b m ν t q := by
      unfold levelsCovSymbol
      apply le_add_of_nonneg_left
      unfold tau
      positivity

private theorem levels_sum_pad {s l : ℕ} (h : l ≤ s) (f : Site → ℝ) :
    ∑ k ∈ levelsCenteredAliases s, (if k ∈ levelsCenteredAliases l then f k else 0) =
      ∑ k ∈ levelsCenteredAliases l, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  exact Finset.mem_filter.trans ⟨And.right, fun hk => ⟨centeredAlias_subset h hk, hk⟩⟩

private theorem levels_sum_aliasMajorant (S : Finset Site) :
    ∑ k ∈ S, levelsAliasMajorant k ≤ ∑' k, levelsAliasMajorant k :=
  levels_aliasMajorant_summable.sum_le_tsum S
    (fun k _ => by unfold levelsAliasMajorant; positivity)

private theorem levels_covSymbol_diff {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : 0 < t) (hm : 1 ≤ m) :
    |levelsCovSymbol b m ν t q - levelsCovSymbol b (m - 1) ν t q| ≤
      (1 + 8192 * ∑' k, levelsAliasMajorant k) / ((b : ℝ) ^ (m - 1)) ^ 2 := by
  let l := b ^ (m - 1)
  let s := b ^ m
  have hls : l ≤ s := Nat.pow_le_pow_right (NeZero.pos b) (Nat.sub_le _ _)
  have he : |tau b m - tau b (m - 1)| = ((l : ℝ) ^ 2)⁻¹ := by
    have hτ : tau b m - tau b (m - 1) = (((b : ℝ) ^ 2)⁻¹) ^ (m - 1) := by
      conv_lhs =>
        lhs
        rw [← Nat.sub_add_cancel hm, tau, Finset.sum_range_succ, ← tau]
      exact add_sub_cancel_left _ _
    rw [hτ, abs_of_nonneg (by positivity)]
    simp only [l, Nat.cast_pow, ← inv_pow, ← pow_mul, mul_comm 2 (m - 1)]
  have hsum : ∑ k ∈ levelsCenteredAliases s, paddedCovTerm s ν t q k =
      ∑ k ∈ levelsCenteredAliases s, levelsAliasShape s q k ^ 2 / levelsAliasDenom s ν t q k := by
    exact levels_sum_pad le_rfl _
  have hsum' : ∑ k ∈ levelsCenteredAliases s, paddedCovTerm l ν t q k =
      ∑ k ∈ levelsCenteredAliases l, levelsAliasShape l q k ^ 2 / levelsAliasDenom l ν t q k :=
    levels_sum_pad hls _
  unfold levelsCovSymbol
  change |(tau b m + _) - (tau b (m - 1) + _)| ≤ _
  rw [← hsum, ← hsum', add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le ..).trans ?_
  rw [he, ← Nat.cast_pow b (m - 1)]
  have hpoint k (hk : k ∈ levelsCenteredAliases s) :=
    (levels_padded_term_comparison hb.pow hb.pow hls hq hk hν ht).2
  calc
    _ ≤ ((l : ℝ) ^ 2)⁻¹ + ∑ k ∈ levelsCenteredAliases s, 8192 * levelsAliasMajorant k / (l : ℝ) ^ 2 :=
      add_le_add_right ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum hpoint)) _
    _ = ((l : ℝ) ^ 2)⁻¹ + 8192 * (∑ k ∈ levelsCenteredAliases s, levelsAliasMajorant k) / (l : ℝ) ^ 2 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ ((l : ℝ) ^ 2)⁻¹ + 8192 * (∑' k, levelsAliasMajorant k) / (l : ℝ) ^ 2 := by
      gcongr
      exact levels_sum_aliasMajorant _
    _ = _ := by ring

private theorem levels_normalized_shape_sum {b : ℕ} [NeZero b] (hb : Odd b)
    (j : ℕ) {q : Fin 4 → ℝ} (hq : ∀ i, |q i| ≤ Real.pi) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (S : Finset Site) :
    ∑ k ∈ S, |levelsMeanSymbol b j ν t q k| ≤ 16 + (128 * 65536) * ∑' k, levelsAliasMajorant k := by
  classical
  let s := b ^ j
  let C := levelsCovSymbol b j ν t q
  have hC := levels_covSymbol_lower hb j hq hν ht
  change (1 / 65536 : ℝ) ≤ C at hC
  have hC₀ : 0 < C := (by norm_num : (0 : ℝ) < 1 / 65536).trans_le hC
  have hs : Odd s := hb.pow
  have h0 := centeredAlias_zero s
  have hdiag : levelsAliasShape s q 0 ^ 2 / levelsAliasDenom s ν t q 0 ≤ C := by
    have hg : ∀ k ∈ levelsCenteredAliases s, 0 ≤ levelsAliasShape s q k ^ 2 / levelsAliasDenom s ν t q k :=
      fun k hk => div_nonneg (sq_nonneg _) (levels_aliasTerm_errors hs hq hk hν ht.1).1.le
    refine (Finset.single_le_sum hg h0).trans ?_
    apply le_add_of_nonneg_left
    unfold tau
    positivity
  have hterm (k : Site) :
      |levelsMeanSymbol b j ν t q k| ≤ (if k = 0 then 16 else 0) +
        (128 * 65536) * levelsAliasMajorant k := by
    by_cases hk : k ∈ levelsCenteredAliases s
    · change |(if k ∈ levelsCenteredAliases s then _ else 0) / C| ≤ _
      rw [ite_eq_left hk, abs_div, abs_of_pos hC₀]
      by_cases hk₀ : k = 0
      · subst k
        have hf := levels_center_shape_lower hs hq
        have hf₀ : 0 < levelsAliasShape s q 0 := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hf
        have hA := (levels_aliasTerm_errors hs hq h0 hν ht.1).1
        refine le_trans ?_ (le_add_of_nonneg_right (by unfold levelsAliasMajorant; positivity))
        rw [abs_of_nonneg (div_nonneg hf₀.le hA.le)]
        apply (div_le_iff₀ hC₀).mpr
        have h1 : (1 : ℝ) ≤ 16 * levelsAliasShape s q 0 := by linarith only [hf]
        calc
          _ ≤ (16 * levelsAliasShape s q 0) * (levelsAliasShape s q 0 / levelsAliasDenom s ν t q 0) :=
            le_mul_of_one_le_left (div_nonneg hf₀.le hA.le) h1
          _ = 16 * (levelsAliasShape s q 0 ^ 2 / levelsAliasDenom s ν t q 0) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (by norm_num)
      · simp only [ite_eq_right hk₀, zero_add]
        have hW : 0 ≤ levelsAliasMajorant k := by unfold levelsAliasMajorant; positivity
        have hJ := (levels_alias_bounds_nonzero hs hq hk hk₀ hν ht.1).1
        have hJ' := hJ.trans (div_le_self (by positivity) (levels_one_le_aliasRadius k))
        exact ((div_le_div_of_nonneg_right hJ' hC₀.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hC)).trans_eq (by ring)
    · change |(if k ∈ levelsCenteredAliases s then _ else 0) / C| ≤ _
      rw [ite_eq_right hk, zero_div, abs_zero]
      exact add_nonneg (by split_ifs <;> norm_num) (by unfold levelsAliasMajorant; positivity)
  have hsingle : ∑ k ∈ S, (if k = 0 then (16 : ℝ) else 0) ≤ 16 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  calc
    _ ≤ ∑ k ∈ S, ((if k = 0 then 16 else 0) + (128 * 65536) * levelsAliasMajorant k) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k ∈ S, (if k = 0 then 16 else 0)) + (128 * 65536) * ∑ k ∈ S, levelsAliasMajorant k := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add hsingle (mul_le_mul_of_nonneg_left (levels_sum_aliasMajorant S) (by norm_num))

private theorem levels_division_diff {C C' L D x y : ℝ} (hL : 0 < L)
    (hC : L⁻¹ ≤ C) (hC' : L⁻¹ ≤ C') (hflat : |C - C'| ≤ D) :
    |x / C - y / C'| ≤ L * (|x - y| + D * |y / C'|) := by
  have hC₀ : 0 < C := (inv_pos.mpr hL).trans_le hC
  have hC'₀ : 0 < C' := (inv_pos.mpr hL).trans_le hC'
  have hD : 0 ≤ D := (abs_nonneg _).trans hflat
  rw [show x / C - y / C' = ((x - y) + (C' - C) * (y / C')) / C by field_simp [hC₀.ne', hC'₀.ne']; ring,
    abs_div, abs_of_pos hC₀]
  have h := abs_add_le (x - y) ((C' - C) * (y / C'))
  rw [abs_mul, abs_sub_comm C' C] at h
  calc
    _ ≤ (|x - y| + D * |y / C'|) / C :=
      div_le_div_of_nonneg_right (h.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right hflat (abs_nonneg _)) _)) hC₀.le
    _ ≤ (|x - y| + D * |y / C'|) / L⁻¹ := div_le_div_of_nonneg_left (by positivity) (by positivity) hC
    _ = _ := by rw [div_inv_eq_mul, mul_comm]

private theorem levels_inverse_diff {C C' L D : ℝ} (hL : 0 < L) (hC : L⁻¹ ≤ C) (hC' : L⁻¹ ≤ C')
    (hflat : |C - C'| ≤ D) : |C⁻¹ - C'⁻¹| ≤ L ^ 2 * D := by
  have hC₀ : 0 < C := (inv_pos.mpr hL).trans_le hC
  have hC'₀ : 0 < C' := (inv_pos.mpr hL).trans_le hC'
  have hi : C⁻¹ ≤ L := (inv_le_comm₀ hC₀ hL).mpr hC
  have hi' : C'⁻¹ ≤ L := (inv_le_comm₀ hC'₀ hL).mpr hC'
  rw [show C⁻¹ - C'⁻¹ = (C' - C) * (C⁻¹ * C'⁻¹) by field_simp [hC₀.ne', hC'₀.ne'],
    abs_mul, abs_sub_comm C' C, abs_of_nonneg (by positivity : 0 ≤ C⁻¹ * C'⁻¹)]
  exact (mul_le_mul hflat (mul_le_mul hi hi' (by positivity) hL.le) (by positivity)
    ((abs_nonneg _).trans hflat)).trans_eq (by ring)

private theorem levels_meanSymbol_diff_sum {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hm : 1 ≤ m) :
    let H := ∑' k, levelsAliasMajorant k
    let D := 1 + 8192 * H
    let E := 16 + (128 * 65536) * H
    ∑ k ∈ levelsCenteredAliases (b ^ m),
      |levelsMeanSymbol b m ν t q k - levelsMeanSymbol b (m - 1) ν t q k| ≤
        65536 * (256 * H + D * E) / (b : ℝ) ^ (m - 1) := by
  let H := ∑' k, levelsAliasMajorant k
  have hH : 0 ≤ H := tsum_nonneg fun k => by unfold levelsAliasMajorant; positivity
  let D := 1 + 8192 * H
  let E := 16 + (128 * 65536) * H
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let l := b ^ (m - 1)
  let s := b ^ m
  have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hl₀ : (0 : ℝ) < l := zero_lt_one.trans_le hl₁
  have hls : l ≤ s := Nat.pow_le_pow_right (NeZero.pos b) (Nat.sub_le _ _)
  have hflat : |levelsCovSymbol b m ν t q - levelsCovSymbol b (m - 1) ν t q| ≤ D / (l : ℝ) ^ 2 := by
    simpa only [l, Nat.cast_pow] using levels_covSymbol_diff hb m hq hν ht.1 hm
  have hraw : ∑ k ∈ levelsCenteredAliases s,
      |levelsPaddedShape s ν t q k - levelsPaddedShape l ν t q k| ≤ 256 * H / l := by
    calc
      _ ≤ ∑ k ∈ levelsCenteredAliases s, 256 * levelsAliasMajorant k / l :=
        Finset.sum_le_sum fun k hk => (levels_padded_term_comparison hb.pow hb.pow hls hq hk hν ht.1).1
      _ = 256 * (∑ k ∈ levelsCenteredAliases s, levelsAliasMajorant k) / l := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := by gcongr; exact levels_sum_aliasMajorant _
  have hnormalized : ∑ k ∈ levelsCenteredAliases s, |levelsMeanSymbol b (m - 1) ν t q k| ≤ E :=
    levels_normalized_shape_sum hb (m - 1) hq hν ht _
  have hpoint (k : Site) :
      |levelsMeanSymbol b m ν t q k - levelsMeanSymbol b (m - 1) ν t q k| ≤
        65536 * (|levelsPaddedShape s ν t q k - levelsPaddedShape l ν t q k| +
          (D / (l : ℝ) ^ 2) * |levelsMeanSymbol b (m - 1) ν t q k|) :=
    levels_division_diff (by norm_num)
      (by simpa only [one_div] using levels_covSymbol_lower hb m hq hν ht)
      (by simpa only [one_div] using levels_covSymbol_lower hb (m - 1) hq hν ht) hflat
  simp only [← Nat.cast_pow b (m - 1)]
  calc
    _ ≤ ∑ k ∈ levelsCenteredAliases s, _ := Finset.sum_le_sum fun k _ => hpoint k
    _ ≤ 65536 * (256 * H / l + D / (l : ℝ) ^ 2 * E) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hraw (mul_le_mul_of_nonneg_left hnormalized (by positivity))) (by norm_num)
    _ ≤ 65536 * (256 * H / l + D / l * E) := by
      gcongr
      exact le_self_pow₀ hl₁ (by norm_num)
    _ = _ := by ring

/-- Uniform real-axis comparison of the covariance and inverse covariance symbols, and
an alias-summed comparison of the normalized symbol for the conditional mean. -/
theorem levels_symbol_comparison :
    ∃ K > (0 : ℝ), ∀ (b : ℕ) [NeZero b], Odd b → ∀ m : ℕ, 1 ≤ m →
      ∀ (q : Fin 4 → ℝ), (∀ i, |q i| ≤ Real.pi) →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |levelsCovSymbol b m ν t q - levelsCovSymbol b (m - 1) ν t q| ≤
        K / ((b : ℝ) ^ (m - 1)) ^ 2 ∧
      |(levelsCovSymbol b m ν t q)⁻¹ - (levelsCovSymbol b (m - 1) ν t q)⁻¹| ≤
        K / ((b : ℝ) ^ (m - 1)) ^ 2 ∧
      ∑ k ∈ levelsCenteredAliases (b ^ m),
        |levelsMeanSymbol b m ν t q k - levelsMeanSymbol b (m - 1) ν t q k| ≤
          K / (b : ℝ) ^ (m - 1) := by
  let H := ∑' k, levelsAliasMajorant k
  have hH : 0 ≤ H := tsum_nonneg fun k => by unfold levelsAliasMajorant; positivity
  let D := 1 + 8192 * H
  let E := 16 + (128 * 65536) * H
  let L : ℝ := 65536
  let K := D + L ^ 2 * D + L * (256 * H + D * E)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hL : 0 < L := by norm_num [L]
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK₁ : D ≤ K := by
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
  have hK₂ : L ^ 2 * D ≤ K :=
    (le_add_of_nonneg_left hD.le).trans (le_add_of_nonneg_right (by positivity))
  have hK₃ : L * (256 * H + D * E) ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K, hK, ?_⟩
  intro b _ hb m hm q hq ν hν t ht
  have hl : (0 : ℝ) < (b : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hflat := levels_covSymbol_diff hb m hq hν ht.1 hm
  refine ⟨hflat.trans (div_le_div_of_nonneg_right hK₁ (by positivity)), ?_, ?_⟩
  · have h := levels_inverse_diff hL
      (by simpa only [one_div] using levels_covSymbol_lower hb m hq hν ht)
      (by simpa only [one_div] using levels_covSymbol_lower hb (m - 1) hq hν ht) hflat
    exact h.trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hK₂ (by positivity))
  · exact (levels_meanSymbol_diff_sum hb m hq hν ht hm).trans (div_le_div_of_nonneg_right hK₃ hl.le)

theorem levels_covSymbol_pos {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ) {q : Fin 4 → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 < levelsCovSymbol b m ν t q :=
  (by norm_num : (0 : ℝ) < 1 / 65536).trans_le (levels_covSymbol_lower hb m hq hν ht)

end Phi44.Proofs
