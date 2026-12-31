module

public import KPZ.Statements.Weak.TwoPointsSteps
public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit

/-!
# Paper 1, Remark 6.7: coefficients are limits

The coefficients of order zero and one of an expansion (paper-1 Definition 6.2,
`paper-weak/sections/06-expansion.tex:59-67`) are determined by the quantity: if
`u⁻¹ (ν - F) → T` in total variation along a filter on which `u → 0⁺`, then the coefficient of
order zero is `F` and that of order one is `T` (`06-expansion.tex:79-83`, "the coefficients are
determined successively by `𝒳_j = lim_{u → 0} u^{-j} (𝒳 - ∑_{i<j} u^i 𝒳_i)`").
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak.TwoPoints

open Expansion

variable {n : ℕ}

/-- Total variation as a real number. -/
noncomputable def tv (ν : PositionMeasures n) : ℝ := (weightedVariation 1 ν).toReal

theorem weightedVariation_ne_top (ν : PositionMeasures n) : weightedVariation 1 ν ≠ ⊤ := by
  rw [ordinaryVariation_mass]
  exact measure_ne_top _ _

theorem tv_nonneg (ν : PositionMeasures n) : 0 ≤ tv ν := ENNReal.toReal_nonneg

theorem tv_add (ν ρ : PositionMeasures n) : tv (ν + ρ) ≤ tv ν + tv ρ := by
  unfold tv
  rw [← ENNReal.toReal_add (weightedVariation_ne_top ν) (weightedVariation_ne_top ρ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨weightedVariation_ne_top ν,
    weightedVariation_ne_top ρ⟩) (weightedVariation_add 1 ν ρ)

theorem tv_sub (ν ρ : PositionMeasures n) : tv (ν - ρ) ≤ tv ν + tv ρ := by
  unfold tv
  rw [← ENNReal.toReal_add (weightedVariation_ne_top ν) (weightedVariation_ne_top ρ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨weightedVariation_ne_top ν,
    weightedVariation_ne_top ρ⟩) (weightedVariation_sub 1 ν ρ)

theorem tv_smul (c : ℝ) (ν : PositionMeasures n) : tv (c • ν) = |c| * tv ν := by
  unfold tv
  rw [weightedVariation_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]

theorem tv_sum {ι : Type*} (S : Finset ι) (M : ι → PositionMeasures n) :
    tv (∑ i ∈ S, M i) ≤ ∑ i ∈ S, tv (M i) := by
  unfold tv
  rw [← ENNReal.toReal_sum fun i _ => weightedVariation_ne_top (M i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => weightedVariation_ne_top (M i))
    (weightedVariation_sum 1 S M)

theorem eq_of_tv_sub_eq_zero {ν ρ : PositionMeasures n} (h : tv (ν - ρ) = 0) : ν = ρ := by
  have h0 : (ν - ρ).totalVariation Set.univ = 0 := by
    rw [← ordinaryVariation_mass]
    exact (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (weightedVariation_ne_top _)
  rw [← sub_eq_zero]
  ext S hS
  have h1 := SignedMeasure.norm_le_totalVariation (ν - ρ) S
  have h2 : (ν - ρ).totalVariation S = 0 :=
    le_antisymm (h0 ▸ measure_mono (Set.subset_univ S)) zero_le
  rw [measureReal_def, h2, ENNReal.toReal_zero] at h1
  simpa only [FunLike.coe_zero, Pi.zero_apply, norm_le_zero_iff] using h1

/-- `tv (u^j • A) ≤ u^m * C` for `0 < u ≤ 1`, `m ≤ j`, `tv A ≤ C`. -/
private theorem tv_pow_smul_le {u C : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {m j : ℕ} (hj : m ≤ j)
    {A : PositionMeasures n} (hA : tv A ≤ C) : tv (u ^ j • A) ≤ u ^ m * C := by
  rw [tv_smul, abs_of_pos (pow_pos hu j)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu.le hu1 hj) (tv_nonneg A)).trans
    (mul_le_mul_of_nonneg_left hA (pow_pos hu m).le)

private theorem tv_sum_Ico_le {u C : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {m a b : ℕ} (ha : m ≤ a)
    {A : ℕ → PositionMeasures n} (hA : ∀ j < b, tv (A j) ≤ C) :
    tv (∑ j ∈ Finset.Ico a b, u ^ j • A j) ≤ b * (u ^ m * C) := by
  refine (tv_sum _ _).trans ?_
  calc ∑ j ∈ Finset.Ico a b, tv (u ^ j • A j) ≤ ∑ _j ∈ Finset.Ico a b, u ^ m * C :=
        Finset.sum_le_sum fun j hj => tv_pow_smul_le hu hu1 (ha.trans (Finset.mem_Ico.1 hj).1)
          (hA j (Finset.mem_Ico.1 hj).2)
    _ = (b - a : ℕ) * (u ^ m * C) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ b * (u ^ m * C) := by
        rcases Nat.eq_zero_or_pos b with hb | hb
        · subst hb
          simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, le_refl]
        · have hC : 0 ≤ u ^ m * C := mul_nonneg (pow_pos hu m).le ((tv_nonneg _).trans (hA 0 hb))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le b a) hC

private theorem smul_inv_smul_sub {u : ℝ} (hu : u ≠ 0) (X T : PositionMeasures n) :
    u • (u⁻¹ • X - T) = X - u • T := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hu, one_smul]

/-- **Coefficients are limits.** If `ν` has an expansion of order `k ≥ 1` with coefficients `A`
(bounded by `C`) along a filter on which `u → 0⁺`, and `u⁻¹ (ν - F) → T` in total variation,
then `A 0 = F` and `A 1 = T` (`paper-weak/sections/06-expansion.tex:79-83`). -/
theorem coefficients_of_tendsto {α : Type*} {L : Filter α} [L.NeBot] {k : ℕ} (hk : 1 ≤ k)
    {C : ℝ} {A : ℕ → PositionMeasures n} (hA : ∀ j ≤ k, tv (A j) ≤ C)
    {F T : PositionMeasures n} {u : α → ℝ} {ν : α → PositionMeasures n}
    (hu : Tendsto u L (𝓝[>] 0))
    (herr : ∀ᶠ a in L, tv (ν a - expansionPolynomial k (u a) A) ≤ C * u a ^ (k + 1))
    (hT : Tendsto (fun a => tv ((u a)⁻¹ • (ν a - F) - T)) L (𝓝 0)) :
    A 0 = F ∧ A 1 = T := by
  have hu0 : Tendsto u L (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hu
  have hpos : ∀ᶠ a in L, 0 < u a := (tendsto_nhdsWithin_iff.1 hu).2
  have hle : ∀ᶠ a in L, u a ≤ 1 := hu0.eventually (eventually_le_nhds one_pos)
  have hC : 0 ≤ C := (tv_nonneg _).trans (hA 0 (Nat.zero_le k))
  have hA' : ∀ j < k + 1, tv (A j) ≤ C := fun j hj => hA j (Nat.lt_succ_iff.1 hj)
  have hsplit (x : ℝ) : expansionPolynomial k x A =
      A 0 + (x • A 1 + ∑ j ∈ Finset.Ico 2 (k + 1), x ^ j • A j) := by
    unfold expansionPolynomial
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), pow_zero, one_smul,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), pow_one]
  -- order zero
  have h0 : A 0 = F := by
    let g := fun a => u a * tv ((u a)⁻¹ • (ν a - F) - T) + u a * tv T + C * u a +
      (k + 1 : ℕ) * (u a * C)
    have hg : Tendsto g L (𝓝 0) := by
      have h := (((hu0.mul hT).add (hu0.mul_const (tv T))).add (hu0.const_mul C)).add
        ((hu0.mul_const C).const_mul ((k + 1 : ℕ) : ℝ))
      simpa only [g, zero_mul, mul_zero, add_zero] using h
    apply eq_of_tv_sub_eq_zero
    refine le_antisymm (ge_of_tendsto hg ?_) (tv_nonneg _)
    filter_upwards [hpos, hle, herr] with a ha ha1 he
    have hid : A 0 - F = u a • ((u a)⁻¹ • (ν a - F) - T) + u a • T -
        (ν a - expansionPolynomial k (u a) A) -
        ∑ j ∈ Finset.Ico 1 (k + 1), u a ^ j • A j := by
      rw [smul_inv_smul_sub ha.ne', expansionPolynomial,
        Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), pow_zero, one_smul]
      abel
    rw [hid]
    have hR := tv_sum_Ico_le (m := 1) ha ha1 le_rfl hA'
    rw [pow_one] at hR
    have hpk : u a ^ (k + 1) ≤ u a ^ 1 := pow_le_pow_of_le_one ha.le ha1 (by omega)
    rw [pow_one] at hpk
    have hpow : C * u a ^ (k + 1) ≤ C * u a := mul_le_mul_of_nonneg_left hpk hC
    have h1 := tv_sub (u a • ((u a)⁻¹ • (ν a - F) - T) + u a • T -
        (ν a - expansionPolynomial k (u a) A)) (∑ j ∈ Finset.Ico 1 (k + 1), u a ^ j • A j)
    have h2 := tv_sub (u a • ((u a)⁻¹ • (ν a - F) - T) + u a • T)
      (ν a - expansionPolynomial k (u a) A)
    have h3 := tv_add (u a • ((u a)⁻¹ • (ν a - F) - T)) (u a • T)
    rw [tv_smul, tv_smul, abs_of_pos ha] at h3
    simp only [g]
    linarith
  refine ⟨h0, ?_⟩
  -- order one
  let g := fun a => tv ((u a)⁻¹ • (ν a - F) - T) + C * u a + (k + 1 : ℕ) * (u a * C)
  have hg : Tendsto g L (𝓝 0) := by
    have h := (hT.add (hu0.const_mul C)).add ((hu0.mul_const C).const_mul ((k + 1 : ℕ) : ℝ))
    simpa only [g, zero_mul, mul_zero, add_zero] using h
  apply eq_of_tv_sub_eq_zero
  refine le_antisymm (ge_of_tendsto hg ?_) (tv_nonneg _)
  filter_upwards [hpos, hle, herr] with a ha ha1 he
  have hid : u a • (A 1 - T) = u a • ((u a)⁻¹ • (ν a - F) - T) -
      (ν a - expansionPolynomial k (u a) A) -
      ∑ j ∈ Finset.Ico 2 (k + 1), u a ^ j • A j := by
    rw [smul_inv_smul_sub ha.ne', hsplit, h0, smul_sub]
    abel
  have hR := tv_sum_Ico_le (m := 2) ha ha1 le_rfl hA'
  have hpow : C * u a ^ (k + 1) ≤ u a * (C * u a) := by
    have : u a ^ (k + 1) ≤ u a ^ 2 := pow_le_pow_of_le_one ha.le ha1 (by omega)
    nlinarith
  have h1 := tv_sub (u a • ((u a)⁻¹ • (ν a - F) - T) -
      (ν a - expansionPolynomial k (u a) A)) (∑ j ∈ Finset.Ico 2 (k + 1), u a ^ j • A j)
  have h2 := tv_sub (u a • ((u a)⁻¹ • (ν a - F) - T)) (ν a - expansionPolynomial k (u a) A)
  have hl := congrArg tv hid
  rw [tv_smul, abs_of_pos ha] at hl
  have h4 := tv_smul (u a) ((u a)⁻¹ • (ν a - F) - T)
  rw [abs_of_pos ha] at h4
  have key : u a * tv (A 1 - T) ≤ u a * g a := by
    simp only [g]
    have : u a ^ 2 * C = u a * (u a * C) := by ring
    rw [this] at hR
    nlinarith
  exact le_of_mul_le_mul_left key ha

end KPZ.Weak.TwoPoints
