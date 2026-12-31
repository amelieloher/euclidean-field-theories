module

public import KPZ.Statements.Strong.TheoremB
import KPZ.Proofs.Strong.Measurements.LargeRadii
import KPZ.Proofs.Strong.Measurements.RadiiOfOrderOne
import KPZ.Proofs.Strong.TheoremA
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Sanity

/-!
# Paper 2, Theorem B, in units of `R_*`

The proof of Theorem B (`paper-strong/sections/07-measurements.tex:672–686`): for `T = R² ≥ T_1`
Proposition 7.10 (`largeRadii`); for `1 ≤ T ≤ T_1` Lemma 7.11 (`radiiOfOrderOne`, with
`V' = max(V, 1)` and `T_0 = T_1`), together with `1 ≤ A(T) ≤ C` from Theorem A (`theoremA`, with
`A(1) = 1`); the condition `L ≥ C` of Lemma 7.11 follows from `L ≥ C 𝓇(T)` since `𝓇(T) ≥ 1`.
Finally `g_R = (Q_R/A³)/(N_R/A)³`. This is the copy of `measurements_at_strong_radii`
(`Proofs/Sec10/TheoremAiii.lean`) at the cutoff `e^{-2π/v}`, for the single-time measurements.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

/-- `x ∈ [c, C']` and `1 ≤ A ≤ M` give `x / A ∈ [c / M, C']`. -/
public theorem div_mem_Icc_of {x c C' A M : ℝ} (hc : 0 ≤ c) (hA : 1 ≤ A) (hAM : A ≤ M)
    (hx : x ∈ Icc c C') : x / A ∈ Icc (c / M) C' := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hx0 : 0 ≤ x := hc.trans hx.1
  exact ⟨div_le_div₀ hx0 hx.1 hA0 hAM, (div_le_self hx0 hA).trans hx.2⟩

/-- The coupling band: `n, q ∈ [B⁻¹, B]` give `q / n³ ∈ [(B⁴)⁻¹, B⁴]`. -/
public theorem coupling_mem_Icc {B n q : ℝ} (hB : 1 ≤ B) (hn : n ∈ Icc B⁻¹ B) (hq : q ∈ Icc B⁻¹ B) :
    q / n ^ 3 ∈ Icc (B ^ 4)⁻¹ (B ^ 4) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hn0 : 0 < n := (inv_pos.mpr hB0).trans_le hn.1
  have hq0 : 0 ≤ q := (inv_pos.mpr hB0).le.trans hq.1
  constructor
  · calc
      (B ^ 4)⁻¹ = B⁻¹ / B ^ 3 := by field_simp
      _ ≤ q / n ^ 3 := div_le_div₀ hq0 hq.1 (by positivity) (by gcongr; exact hn.2)
  · calc
      q / n ^ 3 ≤ B / (B⁻¹) ^ 3 := div_le_div₀ hB0.le hq.2 (by positivity) (by gcongr; exact hn.1)
      _ = B ^ 4 := by field_simp

/-- **Theorem B of paper 2**, in units of `R_*`, for the single-time measurements of
Definition 1.2 and every `0 < v ≤ V`. -/
public theorem TheoremB.proof : TheoremB.Stmt := by
  intro η V hV
  obtain ⟨C₁, T₁, hC₁, hT₁, large⟩ := largeRadii η V hV
  obtain ⟨C₂, c₂, hC₂, hc₂, short⟩ :=
    radiiOfOrderOne η (max V 1) T₁ (le_max_right _ _) (by linarith only [hT₁])
  obtain ⟨δ, Ca, hδ, hδ4, hCa, growth⟩ := TheoremA.proof η V hV
  let M := Ca * T₁
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hCa (by linarith only [hT₁])
  let c := min c₂ 1
  have hc : 0 < c := lt_min hc₂ one_pos
  let B := max C₁ (max C₂ (M ^ 3 / c))
  have hB : 1 ≤ B := hC₁.trans (le_max_left _ _)
  have hB₁ : C₁ ≤ B := le_max_left _ _
  have hB₂ : C₂ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₃ : M ^ 3 / c ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBB : B ≤ B ^ 4 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  refine ⟨B ^ 4, hB.trans hBB, ?_⟩
  intro Ω _ P _ ξ hξ l Ωl _ Pl _ ξl hξl v R L hv hvV hR hl A d hper μ hμ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hAone : 1 ≤ A := by
    change 1 ≤ size η v P ξ (R ^ 2)
    rw [size_eq_twoEndedGrowthSize hξ]
    exact one_le_twoEndedGrowthSize η v P _ ξ _
  have hA0 : 0 < A := zero_lt_one.trans_le hAone
  have hRA : R ≤ Real.sqrt (R ^ 2 * A) :=
    calc
      R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR0.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_mul_of_one_le_right (sq_nonneg R) hAone)
  have hwid {x : ℝ} {B' : ℝ} (hB' : 1 ≤ B') (hB'B : B' ≤ B ^ 4) (hx : x ∈ Icc B'⁻¹ B') :
      x ∈ Icc (B ^ 4)⁻¹ (B ^ 4) :=
    ⟨(inv_anti₀ (zero_lt_one.trans_le hB') hB'B).trans hx.1, hx.2.trans hB'B⟩
  have hwidB {x : ℝ} (hx : x ∈ Icc C₁⁻¹ C₁) : x ∈ Icc B⁻¹ B :=
    ⟨(inv_anti₀ (zero_lt_one.trans_le hC₁) hB₁).trans hx.1, hx.2.trans hB₁⟩
  have hbands : spread μ / A ∈ Icc B⁻¹ B ∧
      Weak.pointVariance η d v μ Pl ξl / A ^ 2 ∈ Icc B⁻¹ B ∧
      Weak.measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Icc B⁻¹ B := by
    by_cases hlarge : T₁ ≤ R ^ 2
    · have hp : C₁ * Real.sqrt (R ^ 2 * A) ≤ L :=
        (mul_le_mul_of_nonneg_right (hB₁.trans hBB) (Real.sqrt_nonneg _)).trans hper
      obtain ⟨hN, hV', hQ⟩ := large Ω P ξ hξ l Ωl Pl ξl hξl v R L hv hvV hR hlarge hl hp μ hμ
      exact ⟨hwidB hN, hwidB hV', hwidB hQ⟩
    · have hT₁' : R ^ 2 ≤ T₁ := (lt_of_not_ge hlarge).le
      have hRT : R ≤ Real.sqrt T₁ := by
        rw [← Real.sqrt_sq hR0.le]
        exact Real.sqrt_le_sqrt hT₁'
      have hCL : C₂ ≤ L := by
        calc
          C₂ ≤ B ^ 4 * Real.sqrt (R ^ 2 * A) :=
            (hB₂.trans hBB).trans
              (le_mul_of_one_le_right (by positivity) (hR.trans hRA))
          _ ≤ L := hper
      have hw := starCutoff_twoSidedWindow hv (hvV.trans (le_max_left V 1))
      obtain ⟨hN, hV', hQ⟩ := short l Ωl Pl ξl hξl _ v hw R L hR hRT hl hCL μ hμ
      have hAM : A ≤ M := by
        have hg := (growth Ω P ξ hξ v hv hvV 1 (R ^ 2) le_rfl (one_le_pow₀ hR)).2
        have hA1 : size η v P ξ 1 = 1 := by unfold size; norm_num
        rw [hA1, div_one, div_one] at hg
        have hpow : (R ^ 2) ^ (1 / 2 - δ) ≤ T₁ := by
          calc
            (R ^ 2) ^ (1 / 2 - δ) ≤ (R ^ 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hR) (by linarith only [hδ])
            _ ≤ T₁ := by rw [Real.rpow_one]; exact hT₁'
        exact hg.trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hCa))
      have hM2 : A ^ 2 ≤ M ^ 3 :=
        (pow_le_pow_left₀ hA0.le hAM 2).trans (pow_le_pow_right₀ hM (by norm_num))
      have hM1 : A ≤ M ^ 3 := hAM.trans (le_self_pow₀ hM (by norm_num))
      have hM3 : A ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hA0.le hAM 3
      have hband {x a₀ : ℝ} {k : ℕ} (ha₀ : c ≤ a₀) (hk : A ^ k ≤ M ^ 3)
          (hx : x ∈ Icc a₀ C₂) : x / A ^ k ∈ Icc B⁻¹ B := by
        have h := div_mem_Icc_of hc.le (one_le_pow₀ hAone) hk ⟨ha₀.trans hx.1, hx.2⟩
        refine ⟨?_, h.2.trans hB₂⟩
        refine le_trans ?_ h.1
        rw [inv_le_comm₀ (zero_lt_one.trans_le hB) (div_pos hc (by positivity)), inv_div]
        exact hB₃
      refine ⟨?_, hband (min_le_left _ _) hM2 hV', hband (min_le_left _ _) hM3 hQ⟩
      simpa only [pow_one] using hband (k := 1) (min_le_right _ _) (by simpa using hM1) hN
  obtain ⟨hN, hV', hQ⟩ := hbands
  have hg : Weak.measuredCoupling η d v μ Pl ξl =
      (Weak.measuredNoise η d v μ Pl ξl / A ^ 3) / (spread μ / A) ^ 3 := by
    unfold Weak.measuredCoupling
    rw [div_pow, div_div_div_cancel_right₀ (by positivity)]
  refine ⟨hwid hB hBB hN, hwid hB hBB hV', hwid hB hBB hQ, ?_⟩
  rw [hg]
  exact coupling_mem_Icc hB hN hQ

end KPZ.Strong
