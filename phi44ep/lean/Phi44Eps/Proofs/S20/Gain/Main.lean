module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Gain.Energy

/-!
# Lemma 20.8: the gain

Paper lines 9178–9187. The square and mixed response have the same leading
coefficient. Polarization combines them into the energy of the original
coefficient and the squared truncation error (line 9181).
-/

open MeasureTheory Filter Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerGainProof

private theorem gamma_nonneg : 0 ≤ gammaTwo := by
  unfold gammaTwo
  exact mul_nonneg (by positivity) (div_nonneg (integral_nonneg fun q => by unfold gammaTwoIntegrand; positivity) (by positivity))

private theorem small_gain {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1)
    (hsmall : B.ε ≤ (2 * (1 + gammaTwo))⁻¹) : gammaTwo * B.ε ^ 2 * B.K ≤ 1 := by
  have hK : (B.K : ℝ) ≤ B.ε⁻¹ + 1 := by
    have hceil : (B.K : ℝ) < B.ε ^ (-(1 / 2) : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hε.le _)
    refine hceil.le.trans (add_le_add ?_ le_rfl)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
  have hT : B.ε ^ 2 * (B.K : ℝ) ≤ 2 * B.ε := by
    calc
      _ ≤ B.ε ^ 2 * (B.ε⁻¹ + 1) := mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ = B.ε + B.ε ^ 2 := by field_simp [hε.ne']
      _ ≤ _ := by nlinarith
  have h : B.ε * (2 * (1 + gammaTwo)) ≤ 1 := (le_div_iff₀ (by linarith [gamma_nonneg] : 0 < 2 * (1 + gammaTwo))).1 (by rwa [one_div])
  calc
    gammaTwo * B.ε ^ 2 * B.K = gammaTwo * (B.ε ^ 2 * B.K) := by ring
    _ ≤ gammaTwo * (2 * B.ε) := mul_le_mul_of_nonneg_left hT gamma_nonneg
    _ ≤ 1 := by nlinarith [gamma_nonneg]

private theorem inner_energy {B : LowerBlock} {F : B.Fld → ℝ} {𝒩 : ℝ}
    (hw : Integrable (fun k => sqNorm (B.w F k)) (B.obsLaw 0))
    (hb : Integrable (fun k => sqNorm (B.wbar F k)) (B.obsLaw 0))
    (hz : Integrable (fun k => B.w F k ⬝ᵥ B.wbar F k) (B.obsLaw 0))
    (hwN : ∫ k, sqNorm (B.w F k) ∂B.obsLaw 0 ≤ 𝒩)
    (hbN : ∫ k, sqNorm (B.wbar F k) ∂B.obsLaw 0 ≤ 𝒩) :
    |∫ k, B.w F k ⬝ᵥ B.wbar F k ∂B.obsLaw 0| ≤ 𝒩 := by
  have hp (k : B.Fld) : 2 * (B.w F k ⬝ᵥ B.wbar F k) ≤ sqNorm (B.w F k) + sqNorm (B.wbar F k) := by
    simp only [dotProduct, sqNorm, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (B.w F k x - B.wbar F k x)]
  have hn (k : B.Fld) : -(2 * (B.w F k ⬝ᵥ B.wbar F k)) ≤ sqNorm (B.w F k) + sqNorm (B.wbar F k) := by
    simp only [dotProduct, sqNorm, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (B.w F k x + B.wbar F k x)]
  have h1 : (∫ k, 2 * (B.w F k ⬝ᵥ B.wbar F k) ∂B.obsLaw 0) ≤ ∫ k, sqNorm (B.w F k) + sqNorm (B.wbar F k) ∂B.obsLaw 0 :=
    integral_mono (hz.const_mul 2) (hw.add hb) hp
  have h2 : (∫ k, -(2 * (B.w F k ⬝ᵥ B.wbar F k)) ∂B.obsLaw 0) ≤ ∫ k, sqNorm (B.w F k) + sqNorm (B.wbar F k) ∂B.obsLaw 0 :=
    integral_mono (hz.const_mul 2).neg (hw.add hb) hn
  rw [integral_const_mul, integral_add hw hb] at h1
  rw [integral_neg, integral_const_mul, integral_add hw hb] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem polarization {B : LowerBlock} {F : B.Fld → ℝ}
    (hw : Integrable (fun k => sqNorm (B.w F k)) (B.obsLaw 0))
    (hb : Integrable (fun k => sqNorm (B.wbar F k)) (B.obsLaw 0))
    (hz : Integrable (fun k => B.w F k ⬝ᵥ B.wbar F k) (B.obsLaw 0)) :
    ∫ k, ∑ x, (B.w F k x - B.wbar F k x) ^ 2 ∂B.obsLaw 0 =
      (∫ k, sqNorm (B.w F k) ∂B.obsLaw 0) - 2 * (∫ k, B.w F k ⬝ᵥ B.wbar F k ∂B.obsLaw 0) +
      (∫ k, sqNorm (B.wbar F k) ∂B.obsLaw 0) := by
  have he (k : B.Fld) : ∑ x, (B.w F k x - B.wbar F k x) ^ 2 =
      sqNorm (B.w F k) - 2 * (B.w F k ⬝ᵥ B.wbar F k) + sqNorm (B.wbar F k) := by
    simp only [sqNorm, dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  simp_rw [he]
  have hsub : Integrable (fun k => sqNorm (B.w F k) - 2 * (B.w F k ⬝ᵥ B.wbar F k)) (B.obsLaw 0) := hw.sub (hz.const_mul 2)
  rw [integral_add hsub hb, integral_sub hw (hz.const_mul 2), integral_const_mul]

/-- Collect the numerical errors from Lemmas 20.10–20.12 and (9181). -/
private theorem collect {Ξ ε k n C₁ D₁ D₂ D₃ D₄ W V Z D M Y I₁ I₂ : ℝ}
    (hx : 2 ≤ Ξ) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hD₃ : 0 < D₃) (hD₄ : 0 < D₄)
    (hsmall : gammaTwo * ε ^ 2 * k ≤ 1)
    (hw : W ≤ n) (hv : V ≤ n) (hv0 : 0 ≤ V) (hz : |Z| ≤ n)
    (hd : D ≤ Ξ⁻¹ * (C₁ * n)) (hpol : D = W - 2 * Z + V)
    (hi₁ : |I₁ - gammaTwo * ε ^ 2 * k| ≤ D₁ * Ξ ^ (-D₁⁻¹) * ε ^ 2 * k + Ξ ^ D₁ * ε ^ 2)
    (hi₂ : |I₂ - gammaTwo * ε ^ 2 * k| ≤ D₂ * Ξ ^ (-D₂⁻¹) * ε ^ 2 * k + Ξ ^ D₂ * ε ^ 2)
    (hm : |M - I₁ * Z| ≤ Ξ ^ D₄ * ε ^ 2 * n)
    (hy : |Y - I₂ * V| ≤ Ξ ^ D₃ * ε ^ 2 * n) :
    let A := D₁ + D₂ + D₃ + D₄
    let C := A + 3 + 2 * D₁ + D₂ + |gammaTwo * C₁|
    W - 2 * M + Y ≤ (1 - gammaTwo * ε ^ 2 * k + C * Ξ ^ (-C⁻¹) * ε ^ 2 * k + Ξ ^ C * ε ^ 2) * n := by
  dsimp only
  let A := D₁ + D₂ + D₃ + D₄
  let C := A + 3 + 2 * D₁ + D₂ + |gammaTwo * C₁|
  change W - 2 * M + Y ≤ (1 - gammaTwo * ε ^ 2 * k + C * Ξ ^ (-C⁻¹) * ε ^ 2 * k + Ξ ^ C * ε ^ 2) * n
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg (gammaTwo * C₁)]
  have hx1 : 1 ≤ Ξ := by linarith
  have hdec {d : ℝ} (hd0 : 0 < d) (hdC : d ≤ C) : Ξ ^ (-d⁻¹) ≤ Ξ ^ (-C⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (inv_anti₀ hd0 hdC))
  have h1 : |I₁ - gammaTwo * ε ^ 2 * k| ≤ D₁ * Ξ ^ (-C⁻¹) * ε ^ 2 * k + Ξ ^ A * ε ^ 2 := by
    refine hi₁.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdec hD₁ (by dsimp [C,A]; linarith [abs_nonneg (gammaTwo * C₁)])) hD₁.le) (sq_nonneg _)) hk
    · gcongr; dsimp [A]; linarith
  have h2 : |I₂ - gammaTwo * ε ^ 2 * k| ≤ D₂ * Ξ ^ (-C⁻¹) * ε ^ 2 * k + Ξ ^ A * ε ^ 2 := by
    refine hi₂.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdec hD₂ (by dsimp [C,A]; linarith [abs_nonneg (gammaTwo * C₁)])) hD₂.le) (sq_nonneg _)) hk
    · gcongr; dsimp [A]; linarith
  have h3 : |M - I₁ * Z| ≤ Ξ ^ A * ε ^ 2 * n := by
    refine hm.trans ?_
    gcongr
    dsimp [A]
    linarith
  have h4 : |Y - I₂ * V| ≤ Ξ ^ A * ε ^ 2 * n := by
    refine hy.trans ?_
    gcongr
    dsimp [A]
    linarith
  have hM : |M - gammaTwo * ε ^ 2 * k * Z| ≤ (D₁ * Ξ ^ (-C⁻¹) * ε ^ 2 * k + 2 * Ξ ^ A * ε ^ 2) * n := by
    calc
      _ = |(M - I₁ * Z) + (I₁ - gammaTwo * ε ^ 2 * k) * Z| := by ring_nf
      _ ≤ |M - I₁ * Z| + |(I₁ - gammaTwo * ε ^ 2 * k) * Z| := abs_add_le _ _
      _ ≤ Ξ ^ A * ε ^ 2 * n + (D₁ * Ξ ^ (-C⁻¹) * ε ^ 2 * k + Ξ ^ A * ε ^ 2) * n :=
        add_le_add h3 (by rw [abs_mul]; exact mul_le_mul h1 hz (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hY : |Y - gammaTwo * ε ^ 2 * k * V| ≤ (D₂ * Ξ ^ (-C⁻¹) * ε ^ 2 * k + 2 * Ξ ^ A * ε ^ 2) * n := by
    calc
      _ = |(Y - I₂ * V) + (I₂ - gammaTwo * ε ^ 2 * k) * V| := by ring_nf
      _ ≤ |Y - I₂ * V| + |(I₂ - gammaTwo * ε ^ 2 * k) * V| := abs_add_le _ _
      _ ≤ Ξ ^ A * ε ^ 2 * n + (D₂ * Ξ ^ (-C⁻¹) * ε ^ 2 * k + Ξ ^ A * ε ^ 2) * n :=
        add_le_add h4 (by rw [abs_mul, abs_of_nonneg hv0]; exact mul_le_mul h2 hv hv0 (by positivity))
      _ = _ := by ring
  have hW := mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hsmall)
  have hD : gammaTwo * ε ^ 2 * k * D ≤ |gammaTwo * C₁| * Ξ ^ (-C⁻¹) * ε ^ 2 * k * n := by
    calc
      _ ≤ gammaTwo * ε ^ 2 * k * (Ξ⁻¹ * (C₁ * n)) := mul_le_mul_of_nonneg_left hd (by positivity [gamma_nonneg])
      _ = (gammaTwo * C₁) * Ξ⁻¹ * ε ^ 2 * k * n := by ring
      _ ≤ _ := by
        have hInv : Ξ⁻¹ ≤ Ξ ^ (-C⁻¹) := by
          rw [← Real.rpow_neg_one]
          simpa only [inv_one] using hdec one_pos hC
        gcongr
        exact le_abs_self _
  have herr : (2 * D₁ + D₂ + |gammaTwo * C₁|) * Ξ ^ (-C⁻¹) * ε ^ 2 * k * n ≤ C * Ξ ^ (-C⁻¹) * ε ^ 2 * k * n := by
    gcongr
    dsimp [C]
    linarith
  have hexp : 6 * Ξ ^ A ≤ Ξ ^ C := by
    calc
      _ ≤ Ξ ^ (3 : ℝ) * Ξ ^ A := by
        have h : (8 : ℝ) ≤ Ξ ^ (3 : ℝ) := by
          have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hx (by norm_num : (0 : ℝ) ≤ 3)
          norm_num at h ⊢
          exact h
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      _ = Ξ ^ (3 + A) := (Real.rpow_add (by linarith : 0 < Ξ) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [C]; linarith [abs_nonneg (gammaTwo * C₁)])
  have hexp' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (sq_nonneg ε)) hn
  have hidentity : W - 2 * (gammaTwo * ε ^ 2 * k * Z) + gammaTwo * ε ^ 2 * k * V =
      (1 - gammaTwo * ε ^ 2 * k) * W + gammaTwo * ε ^ 2 * k * D := by rw [hpol]; ring
  linarith only [(abs_le.1 hM).1, (abs_le.1 hY).2, hW, hD, herr, hexp', hidentity]

end LowerGainProof

open LowerGainProof MovingWeights

/-- Lemma 20.8, paper line 8946. -/
public theorem lowerGain_of (h1 : Phi44Eps.LowerConstants.partFirst.Stmt)
    (h2 : Phi44Eps.LowerConstants.partSecond.Stmt) (h3 : Phi44Eps.LowerSquare.Stmt)
    (h4 : Phi44Eps.LowerMixed.Stmt) : Phi44Eps.LowerGain.Stmt := by
  unfold LowerGain.Stmt ForLowerConstants
  unfold LowerSquare.Stmt ForLowerConstants at h3
  unfold LowerMixed.Stmt ForLowerConstants at h4
  filter_upwards [eventually_facts, h3, h4] with Cw hf hs hm G
  have hconst : ForStaticConstants Cw fun S =>
      (ForLargeLowerLengths S.Rstar fun C B => |B.I₁ - gammaTwo * B.ε ^ 2 * B.K| ≤ C * B.Ξ ^ (-C⁻¹) * B.ε ^ 2 * B.K + B.Ξ ^ C * B.ε ^ 2) ∧
      (ForLargeLowerLengths S.Rstar fun C B => |B.I₂ - gammaTwo * B.ε ^ 2 * B.K| ≤ C * B.Ξ ^ (-C⁻¹) * B.ε ^ 2 * B.K + B.Ξ ^ C * B.ε ^ 2) :=
    .of_forall fun _ => .of_forall fun _ => h1.and h2
  refine (((hf G).and ((hs G).and (hm G))).and hconst).mono ?_
  rintro S - ⟨⟨⟨-, c, C₀, e₀, hc, -, he₀, hfacts⟩, hs, hm⟩, hfirst, hsecond⟩ C₁ C₂
  obtain ⟨D₁, hD₁, hfirst⟩ := hfirst
  obtain ⟨D₂, hD₂, hsecond⟩ := hsecond
  obtain ⟨D₃, hD₃, hs⟩ := hs C₁
  obtain ⟨D₄, hD₄, hm⟩ := hm C₁ C₂
  refine ⟨D₁ + D₂ + D₃ + D₄ + 3 + 2 * D₁ + D₂ + |gammaTwo * C₁|, by positivity, ?_⟩
  intro cΞ hcΞ
  obtain ⟨e₁, he₁, hfirst⟩ := hfirst cΞ hcΞ
  obtain ⟨e₂, he₂, hsecond⟩ := hsecond cΞ hcΞ
  obtain ⟨e₃, he₃, hs⟩ := hs cΞ hcΞ
  obtain ⟨e₄, he₄, hm⟩ := hm cΞ hcΞ
  let e := min e₀ (min e₁ (min e₂ (min e₃ (min e₄ (min ((2 : ℝ) ^ (-cΞ⁻¹)) ((2 * (1 + gammaTwo))⁻¹))))))
  have he : 0 < e := by dsimp [e]; exact lt_min he₀ (lt_min he₁ (lt_min he₂ (lt_min he₃ (lt_min he₄ (lt_min (by positivity) (by positivity [gamma_nonneg]))))))
  refine ⟨e, he, ?_⟩
  intro ε g R
  by_cases hparam : 0 < ε ∧ ε < e ∧ 0 < g
  · have hε := hparam.2.1
    dsimp [e] at hε
    simp only [lt_min_iff] at hε
    obtain ⟨n₁, hfirst⟩ := hfirst ε g R hparam.1 hε.2.1 hparam.2.2
    obtain ⟨n₂, hsecond⟩ := hsecond ε g R hparam.1 hε.2.2.1 hparam.2.2
    refine ⟨max n₁ n₂, ?_⟩
    intro B hBε hBg hBc hn hB hinput F 𝒩 hF Ω _ P φ H hch
    subst ε
    subst g
    have facts := hfacts B R (hB.mono (min_le_left _ _))
    have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hB.ε_pos (hBc ▸ hε.2.2.2.2.2.1.le)
    have hI₁ := hfirst B rfl rfl hBc ((le_max_left _ _).trans hn) hB.late hB.le_R
    have hI₂ := hsecond B rfl rfl hBc ((le_max_right _ _).trans hn) hB.late hB.le_R
    have hB3 : B.Setting S G e₃ R := ⟨hB.ε_pos, hε.2.2.2.1, hB.g_lt_top, hB.good, hB.late, hB.le_R⟩
    have hB4 : B.Setting S G e₄ R := ⟨hB.ε_pos, hε.2.2.2.2.1, hB.g_lt_top, hB.good, hB.late, hB.le_R⟩
    obtain ⟨hY, hb, hy⟩ := hs B R hBc hB3 F 𝒩 ⟨C₂, hinput, hF⟩ Ω P φ H hch
    obtain ⟨hM, hz, hm⟩ := hm B R hBc hB4 hinput F 𝒩 hF
    obtain ⟨hw, hwN, hbN, -, hd⟩ := energies hc facts hΞ hch hF
    have hp := polarization hw hb hz
    refine ⟨hw, hM, hY, ?_⟩
    exact collect hΞ (Nat.cast_nonneg _) hF.pos.le hD₁ hD₂ hD₃ hD₄
      (small_gain hB.ε_pos (facts.ε_le.trans (by norm_num)) hε.2.2.2.2.2.2.le)
      hwN hbN (integral_nonneg fun k => sum_nonneg fun x _ => sq_nonneg _) (inner_energy hw hb hz hwN hbN)
      hd hp hI₁ hI₂ hm hy
  · refine ⟨0, ?_⟩
    intro B hBε hBg _ _ hB
    exact (hparam ⟨hBε ▸ hB.ε_pos, hBε ▸ hB.ε_lt, hBg ▸ hB.good.ferroParam.1⟩).elim

end Phi44Eps.Proofs
