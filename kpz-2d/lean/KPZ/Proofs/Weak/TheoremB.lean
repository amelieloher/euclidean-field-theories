module

public import KPZ.Statements.Weak.TheoremB
import KPZ.Statements.Weak.Measurements
import KPZ.Proofs.Weak.Dynamic.Measurements
import KPZ.Proofs.Weak.Measurements
import KPZ.Proofs.Weak.TheoremA
import KPZ.Proofs.Sec06.TheoremAi.WeakRadius
import KPZ.Proofs.Sec05.Interval.Constants

/-!
# Theorem B of paper 1

From Lemma 7.4 (`KPZ.Weak.skewAtOneTime`: the time τ and the bounds on s), Proposition 7.5
(`KPZ.Weak.dynamicMeasurements` at this τ), Proposition 6.17 (`KPZ.Weak.summationOverScales`)
and the bridge `KPZ.Weak.weakCoupling_of_runningCoupling` from 0 < u_R ≤ u⋆ to the weak range,
as Theorem A is proved from Proposition 6.16 (`KPZ.Proofs.Weak.TheoremA`). The proof of
Theorem B in the paper (`paper-weak/sections/07-dynamics.tex`, after Prop 7.5) is this argument.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak

/-- (ε/(ε 2^k))^θ = 2^(−kθ) (copied from `KPZ.Proofs.Weak.TheoremA`, where it is private). -/
private theorem cutoff_rpow' {ε θ : ℝ} (hε : 0 < ε) (k : ℕ) :
    (ε / (ε * 2 ^ k)) ^ θ = (2 : ℝ) ^ (-(k : ℝ) * θ) := by
  have h : ε / (ε * 2 ^ k) = ((2 : ℝ) ^ k)⁻¹ := by field_simp
  rw [h, ← Real.rpow_natCast 2 k, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]

/-- u_R is positive and increasing below a radius where it is positive (copied from
`KPZ.Proofs.Weak.TheoremA`, where it is private). -/
private theorem runningCoupling_mono' {η : Mollifier} {v ε R R' : ℝ} (hε : 0 < ε)
    (hεR : ε ≤ R) (hRR' : R ≤ R') (hpos : 0 < runningCoupling η v ε R') :
    0 < runningCoupling η v ε R ∧ runningCoupling η v ε R ≤ runningCoupling η v ε R' := by
  unfold runningCoupling at *
  have hX' := inv_pos.mp hpos
  have hlog : Real.log (R / ε) ≤ Real.log (R' / ε) :=
    Real.log_le_log (div_pos (hε.trans_le hεR) hε) (div_le_div_of_nonneg_right hRR' hε.le)
  have hπ : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hle : 1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R' / ε) ≤
      1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R / ε) := by
    have := mul_le_mul_of_nonneg_left hlog hπ
    linarith
  exact ⟨inv_pos.mpr (hX'.trans_le hle), inv_anti₀ hX' hle⟩

/-- **Theorem B of paper 1** (`paper-weak/sections/03-results.tex:84-90`). -/
public theorem TheoremB.proof : TheoremB.Stmt := by
  intro η
  obtain ⟨-, τ, hτ, c', C', hc', hcC', s, hs⟩ := skewAtOneTime η
  obtain ⟨u₁, θ₁, C₁, c₀, c₁, hu₁, hθ₁, hC₁, hDM⟩ :=
    dynamicMeasurements η τ c' C' s hτ.1 hτ.2 hc' hcC' hs
  let θ := min θ₁ (1 / 2)
  have hθ : 0 < θ := lt_min hθ₁ (by norm_num)
  have hθ1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hθθ₁ : θ ≤ θ₁ := min_le_left _ _
  obtain ⟨u₂, C₂, hu₂, hC₂, hsum⟩ := summationOverScales θ C₁ c₀ c₁ hθ hC₁
  obtain ⟨v₁, Cd, hv₁, hCd, hbr⟩ := weakCoupling_of_runningCoupling η
  let uStar := min (min u₁ u₂) (min v₁ (1 / 2))
  have huS : 0 < uStar := lt_min (lt_min hu₁ hu₂) (lt_min hv₁ (by norm_num))
  have huS₁ : uStar ≤ u₁ := (min_le_left _ _).trans (min_le_left _ _)
  have huS₂ : uStar ≤ u₂ := (min_le_left _ _).trans (min_le_right _ _)
  have huSv : uStar ≤ v₁ := (min_le_right _ _).trans (min_le_left _ _)
  have huSh : uStar ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let C := C₁ + C₂
  have hCC₁ : C₁ ≤ C := le_add_of_nonneg_right hC₂
  have hCC₂ : C₂ ≤ C := le_add_of_nonneg_left hC₁
  refine ⟨τ, hτ.1, hτ.2, s, c', C', hc', hcC', hs, uStar, θ, C, huS,
    huSh.trans_lt (by norm_num), hθ, hθ1, by positivity, ?_⟩
  intro Ω _ P _ v ε R L hv hε hεR hRL hpos hle
  have hL : 0 < L := (hε.trans_le hεR).trans_le hRL
  -- every radius R' with ε ≤ R' ≤ R is in the weak range
  have hrad (R' : ℝ) (h₁ : ε ≤ R') (h₂ : R' ≤ R) :
      WeakCoupling η u₁ (ε / R') v ∧
      referenceCoupling η (ε / R') v = runningCoupling η v ε R' ∧
      0 < runningCoupling η v ε R' ∧ runningCoupling η v ε R' ≤ uStar := by
    obtain ⟨hp', hle'⟩ := runningCoupling_mono' hε h₁ h₂ hpos
    have hle'' := hle'.trans hle
    obtain ⟨hw, href, -⟩ := hbr uStar v ε R' huSv hv hε h₁ hp' hle''
    exact ⟨Interval.weakCoupling_mono hw huS₁, href, hp', hle''⟩
  -- Proposition 7.5 at every such radius
  have hmeas (R' : ℝ) (h₁ : ε ≤ R') (h₂ : R' ≤ R) (μ : Measure Height)
      (hμ : IsStationaryLaw η (ε / R') v (ENNReal.ofReal (L / R')) μ)
      (ξ : NoiseSpace (ENNReal.ofReal (L / R')) → Ω → ℝ)
      (hξ : IsRegularWhiteNoise (ENNReal.ofReal (L / R')) ξ P) :
      (∃! N, IsDynamicRate η (ε / R') v τ μ P ξ N) ∧
      ∀ N, IsDynamicRate η (ε / R') v τ μ P ξ N →
        0 < dynamicCoupling η (ε / R') v τ μ P ξ (s (ε / R') (ENNReal.ofReal (L / R'))) N ∧
        |dynamicNoise η (ε / R') v τ μ P ξ - runningCoupling η v ε R'| ≤
          C₁ * runningCoupling η v ε R' ^ 2 ∧
        |N - 1| + |dynamicNonlinearity η (ε / R') v τ μ P ξ
          (s (ε / R') (ENNReal.ofReal (L / R'))) - 1| ≤ C₁ * runningCoupling η v ε R' ∧
        |(dynamicCoupling η (ε / R') v τ μ P ξ (s (ε / R') (ENNReal.ofReal (L / R'))) N)⁻¹ -
            (runningCoupling η v ε R')⁻¹ - c₀ - c₁ * runningCoupling η v ε R'| ≤
          C₁ * (runningCoupling η v ε R' ^ 2 + (ε / R') ^ θ₁ + (R' / L) ^ θ₁) := by
    obtain ⟨hw, href, -, -⟩ := hrad R' h₁ h₂
    obtain ⟨hl, hlt, hlr⟩ := periodAtRadius hε h₁ (h₂.trans hRL)
    obtain ⟨-, hex, hall⟩ := hDM Ω P _ ξ hξ hl hlt (ε / R') v hw μ hμ
    refine ⟨hex, fun N hN => ?_⟩
    obtain ⟨hg, hQ, hNL, hc⟩ := hall N hN
    rw [href] at hQ hNL hc
    rw [hlr, periodRatioRpow (hε.trans_le h₁) hL] at hc
    exact ⟨hg, hQ, hNL, hc⟩
  refine ⟨fun μ hμ ξ hξ => ?_, ?_⟩
  · -- the measurements at radius R
    obtain ⟨hex, hall⟩ := hmeas R hεR le_rfl μ hμ ξ hξ
    obtain ⟨-, -, hu0, -⟩ := hrad R hεR le_rfl
    intro u
    refine ⟨hex, fun N hN => ?_⟩
    obtain ⟨hg, hQ, hNL, -⟩ := hall N hN
    have hN1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hNL
    have hL1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hNL
    exact ⟨hg, hQ.trans (mul_le_mul_of_nonneg_right hCC₁ (sq_nonneg _)),
      hN1.trans (mul_le_mul_of_nonneg_right hCC₁ hu0.le),
      hL1.trans (mul_le_mul_of_nonneg_right hCC₁ hu0.le)⟩
  · -- the flow
    intro i j hij Rk hRj μ hμ ξ hξ N hN g
    have hRk (k : ℕ) (hk : k ∈ Finset.Icc i j) : ε ≤ Rk k ∧ Rk k ≤ R := by
      refine ⟨le_mul_of_one_le_right hε.le (one_le_pow₀ one_le_two), ?_⟩
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hk).2)
        hε.le).trans hRj
    have hj : j ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
    obtain ⟨-, -, hpj, hlej⟩ := hrad (Rk j) (hRk j hj).1 (hRk j hj).2
    have hstep (k : ℕ) (hk : k ∈ Finset.Icc i j) : 0 < g k ∧
        |(g k)⁻¹ - (runningCoupling η v ε (Rk k))⁻¹ - c₀ - c₁ * runningCoupling η v ε (Rk k)| ≤
          C₁ * (runningCoupling η v ε (Rk k) ^ 2 + (2 : ℝ) ^ (-(k : ℝ) * θ) +
            (Rk k / L) ^ θ) := by
      obtain ⟨h₁, h₂⟩ := hRk k hk
      have hRkp : 0 < Rk k := hε.trans_le h₁
      obtain ⟨-, hall⟩ := hmeas (Rk k) h₁ h₂ (μ k) (hμ k hk) (ξ k) (hξ k hk)
      obtain ⟨hg, -, -, hc⟩ := hall (N k) (hN k hk)
      refine ⟨hg, hc.trans (mul_le_mul_of_nonneg_left ?_ hC₁)⟩
      have e₁ : (ε / Rk k) ^ θ₁ ≤ (2 : ℝ) ^ (-(k : ℝ) * θ) := by
        rw [← cutoff_rpow' hε k]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hε hRkp) ((div_le_one hRkp).mpr h₁) hθθ₁
      have e₂ : (Rk k / L) ^ θ₁ ≤ (Rk k / L) ^ θ :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hRkp hL) ((div_le_one hL).mpr (h₂.trans hRL))
          hθθ₁
      linarith
    have key := hsum η ε L v hε (hεR.trans hRL) hv g i j hij hpj (hlej.trans huS₂)
      ((hRk j hj).2.trans hRL) hstep
    rw [← cutoff_rpow' hε i] at key
    refine key.trans (mul_le_mul_of_nonneg_right hCC₂ ?_)
    have hgj := (hstep j hj).1
    positivity

end KPZ.Weak
