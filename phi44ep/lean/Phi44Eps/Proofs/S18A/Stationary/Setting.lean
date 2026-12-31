module

public import Phi44Eps.Proofs.S18A.Stationary.Converge
public import Phi44Eps.Defs.S16.Setting
public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S16.Start.Main
import Phi44Eps.Proofs.S18A.Sizes.Main
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# Good tori along `crit ε`

Paper `paper/phi44eps.tex`, lines 5519–5526 and 7618–7625. Along `crit ε` the tori are good up to every multiple of the length `r`, and `g_s ≤ ḡ` above a start length `s₀` with `4 s₀ ≤ r` (`exists_setting`). On these tori the row sums of the
correlations at the lengths `r` and `rℓ` are at most `C r^α` (`exists_corr`), and `r^{3-α} 𝔼[f(h_r)²]` is bounded below (`exists_lower`). All constants are independent of the coupling.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix

namespace Phi44Eps.Proofs.FrozenLimit

/-- The model of Sections 16 to 18 that belongs to the data `i`. -/
@[expose] noncomputable def model (ε s₀ : ℝ) (i : Data) : ObsModel := ObsModel.mk ε i.1 i.2.2.1 i.2.2.2 s₀

/-- **The setting along `crit ε`**. -/
theorem exists_setting : ∃ K₀ : GoodTorusConstants, ∀ gb : ℝ, 0 < gb → gb ≤ 1 → ∀ᶠ Rs in atTop, ∀ e : ℝ, 0 < e → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ D : ℝ, 1 ≤ D →
    ∃ s₀ : ℝ, ∀ᶠ i in crit ε, 4 * s₀ ≤ i.2.1 ∧ ObsSetting K₀ Rs e gb (D * i.2.1) (model ε s₀ i) := by
  obtain ⟨Cw, K₀, hgood⟩ := goodToriExist.exists
  obtain ⟨δ, hgood⟩ := Eventually.exists hgood
  obtain ⟨gw, hgood⟩ := hgood.exists
  obtain ⟨C, hC, hstart⟩ := obsStartLength
  refine ⟨K₀, fun gb hgb hgb1 => ?_⟩
  filter_upwards [hgood, hstart, eventually_ge_atTop 1] with Rs ⟨ε₁, hε₁, hgood⟩ ⟨ε₂, hε₂, hstart⟩ hRs e he
  refine ⟨min (min ε₁ ε₂) (min e (gb / C)), by positivity, fun ε hε hεle D hD => ?_⟩
  simp only [lt_min_iff] at hεle
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hεle
  have hRs0 : 0 < Rs := one_pos.trans_le hRs
  have hs : Rs ≤ Rs * Real.exp (C / gb) := le_mul_of_one_le_right hRs0.le (Real.one_le_exp (by positivity))
  refine ⟨Rs * Real.exp (C / gb), eventually_crit.2 fun g hg => ?_⟩
  filter_upwards [eventually_ge_atTop (4 * (Rs * Real.exp (C / gb)) + 1)] with r hr
  have hr0 : 0 < r := by linarith only [hr, hs, hRs0]
  have hDr : r ≤ D * r := le_mul_of_one_le_left hr0.le hD
  exact (hgood ε hε h1 g hg (D * r) (by linarith only [hr, hs, hRs0, hDr])).mono fun lam n hn =>
    ⟨by linarith only [hr], hε, h3.le, hn, hs, hgb, hstart ε g gb hε h2.le hg hgb hgb1 h4.le, by change 4 * (Rs * Real.exp (C / gb)) < D * r; linarith only [hr, hDr]⟩

private theorem pair_eq {n : ℕ} [NeZero n] {ε lam r : ℝ} {g : ℝ≥0∞} (hr : 0 < r) (x y : TorusSite n) : pairMoment (torusCutLaw n ε g lam r 0) x y = twoPoint (torusCutLaw n ε g lam r 0) (y - x) := by
  rw [← ObsLaws.cutLawTop_ofReal hr]
  exact FiniteSet.torus_pairMoment_eq x y

/-- **The row sums of the correlations** on a good torus. -/
theorem exists_corr (K₀ : GoodTorusConstants) : ∃ Cc : ℝ → ℝ → ℝ, (∀ ε ℓ, 0 ≤ ℓ → 0 ≤ Cc ε ℓ) ∧ ∀ᶠ Rs in atTop, ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ (ℓ D : ℝ) (i : Data), 1 ≤ ℓ → ℓ ≤ D → 0 < i.1 → max 1 Rs ≤ i.2.1 →
    IsGoodUpTo K₀ Rs ε i.1 i.2.2.1 i.2.2.2 (D * i.2.1) → Corr ε ℓ (Cc ε ℓ) i := by
  obtain ⟨Cw, h⟩ := goodTorusBounds.exists
  obtain ⟨c, C, hc, hC, h⟩ := h K₀
  obtain ⟨δ, h⟩ := Eventually.exists h
  obtain ⟨gw, h⟩ := h.exists
  refine ⟨fun ε ℓ => (1 + c⁻¹) * C + C * ℓ ^ alphaExp ε, fun ε ℓ hℓ => by positivity, ?_⟩
  filter_upwards [h] with Rs ⟨ε₀, hε₀, H⟩
  refine ⟨min ε₀ (1 / 5), by positivity, fun ε hε hεle ℓ D i hℓ hD hg hr hgood => ?_⟩
  have hεI : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.le, (hεle.trans_le (min_le_right _ _)).le⟩
  have hr1 : 1 ≤ i.2.1 := (le_max_left _ _).trans hr
  have hr0 : 0 < i.2.1 := one_pos.trans_le hr1
  have hrℓ : i.2.1 ≤ i.2.1 * ℓ := le_mul_of_one_le_right hr0.le hℓ
  have hℓD : i.2.1 * ℓ ≤ D * i.2.1 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hD hr0.le
  have hRs : Rs ≤ i.2.1 := (le_max_right _ _).trans hr
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr0 _
  have H1 := (H ε hε (hεle.trans_le (min_le_left _ _)) i.1 hg i.2.2.1 i.2.2.2 (D * i.2.1) hgood).1
  -- the weighted sum over the torus at the length `s`
  have key (s : ℝ) (hs : 0 < s) (hs1 : Rs ≤ s) (hs2 : s ≤ D * i.2.1) (x : TorusSite i.2.2.2) :
      ∑ z, pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 s 0) x z * Real.exp (c * torusNorm (z - x) / s) ≤ C * s ^ alphaExp ε := by
    refine le_trans (le_of_eq ?_) (H1 s ⟨hs1, hs2⟩).2.2.1
    refine Eq.trans (sum_congr rfl fun z _ => ?_) (Equiv.sum_comp (Equiv.subRight x) _)
    rw [Equiv.subRight_apply, pair_eq hs, mul_comm]
  have hle1 : (1 + c⁻¹) * C ≤ (1 + c⁻¹) * C + C * ℓ ^ alphaExp ε := le_add_of_nonneg_right (by positivity)
  have hle2 : C * ℓ ^ alphaExp ε ≤ (1 + c⁻¹) * C + C * ℓ ^ alphaExp ε := le_add_of_nonneg_left (by positivity)
  refine ⟨⟨hgood.ferroParam, hr1, fun x => ?_⟩, fun x => ?_⟩
  · have h1 := key (i.2.1 * ℓ) (hr0.trans_le hrℓ) (hRs.trans hrℓ) hℓD x
    rw [Real.mul_rpow hr0.le (zero_le_one.trans hℓ)] at h1
    refine le_trans (sum_le_sum fun z _ => ?_) (h1.trans ?_)
    · exact le_mul_of_one_le_right (torus_pair_nonneg hεI hgood.ferroParam (hr0.trans_le hrℓ) x z) (Real.one_le_exp (div_nonneg (mul_nonneg hc.le (FiniteSet.torusNorm_nonneg _)) (hr0.trans_le hrℓ).le))
    · rw [mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right hle2 ha.le
  · have h1 := mul_le_mul_of_nonneg_left (key i.2.1 hr0 hRs (hrℓ.trans hℓD) x) (show 0 ≤ 1 + c⁻¹ by positivity)
    refine le_trans ?_ (h1.trans ?_)
    · rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      have h2 := torus_pair_nonneg hεI hgood.ferroParam hr0 x z
      have h3 : 0 ≤ torusNorm (z - x) / i.2.1 := div_nonneg (FiniteSet.torusNorm_nonneg _) hr0.le
      have h4 := Real.add_one_le_exp (c * torusNorm (z - x) / i.2.1)
      have h5 : 1 + torusNorm (z - x) / i.2.1 ≤ (1 + c⁻¹) * Real.exp (c * torusNorm (z - x) / i.2.1) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + c⁻¹ by positivity))
        have e : (1 + c⁻¹) * (c * torusNorm (z - x) / i.2.1 + 1) = 1 + torusNorm (z - x) / i.2.1 + (c⁻¹ + c * (torusNorm (z - x) / i.2.1)) := by
          field_simp
          ring
        rw [e]
        exact le_add_of_nonneg_right (by positivity)
      calc _ ≤ pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 0) x z * ((1 + c⁻¹) * Real.exp (c * torusNorm (z - x) / i.2.1)) := mul_le_mul_of_nonneg_left h5 h2
        _ = _ := by ring
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle1 ha.le

/-- **The lower bound for the variance** of the observable. -/
theorem exists_lower (K₀ : GoodTorusConstants) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ gb₀ : ℝ, 0 < gb₀ ∧ ∀ᶠ Rs in atTop, ∃ e : ℝ, 0 < e ∧ ∀ (ε s₀ gb D K : ℝ) (i : Data), 2 * C₁ ≤ K → C₁ * Real.exp K ≤ D → gb ≤ gb₀ → 0 < i.2.1 → 4 * s₀ ≤ i.2.1 →
    ObsSetting K₀ Rs e gb (D * i.2.1) (model ε s₀ i) →
      (2 * C₁)⁻¹ * Real.exp K ^ (alphaExp ε - 3) ≤ i.2.1 ^ (3 - alphaExp ε) * ∫ h, farPrediction i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) h ^ 2 ∂blockObsLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) := by
  obtain ⟨c₁, C₁, hC₁, g₁, hg₁, hs⟩ := (blockSizes K₀).exists
  refine ⟨C₁, hC₁, g₁, hg₁, ?_⟩
  filter_upwards [hs] with Rs ⟨ε₁, hε₁, H₁⟩
  refine ⟨ε₁, hε₁, fun ε s₀ gb D K i hK hD hgb hr hr4 hM => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hrR : i.2.1 ≤ i.2.1 * Real.exp K := le_mul_of_one_le_right hr.le (Real.one_le_exp hK0.le)
  have hDr : C₁ * (i.2.1 * Real.exp K) ≤ D * i.2.1 := by
    have := mul_le_mul_of_nonneg_right hD hr.le
    linarith only [this]
  have hα : 1 ≤ alphaExp ε := by
    have h0 : 0 < ε := hM.ε_pos
    rw [alphaExp]
    linarith only [h0]
  obtain ⟨-, -, -, -, hV, -, -, hE⟩ := H₁ (model ε s₀ i) gb (D * i.2.1) hgb hM i.2.1 (i.2.1 * Real.exp K) hr4 hrR hDr
  change C₁⁻¹ * (i.2.1 * Real.exp K) ^ (alphaExp ε - 3) ≤ _ at hV
  change _ - (∫ h, farPrediction i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) h ^ 2 ∂blockObsLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K)) ≤ C₁ * (i.2.1 / (i.2.1 * Real.exp K)) ^ alphaExp ε * _ at hE
  generalize (∫ h, farPrediction i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) h ^ 2 ∂blockObsLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K)) = F₀ at hE ⊢
  have hratio : C₁ * (i.2.1 / (i.2.1 * Real.exp K)) ^ alphaExp ε ≤ 1 / 2 := by
    have e : i.2.1 / (i.2.1 * Real.exp K) = Real.exp (-K) := by
      rw [Real.exp_neg]
      field_simp
    have h1 : Real.exp (-K) ^ alphaExp ε ≤ Real.exp (-K) := by
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.2 ?_
      nlinarith only [hα, hK0]
    have h3 : 2 * C₁ * Real.exp (-K) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos K)]
      linarith only [hK, Real.add_one_le_exp K]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left h1 hC₁.le, h3]
  have h0 : 0 ≤ C₁⁻¹ * (i.2.1 * Real.exp K) ^ (alphaExp ε - 3) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hratio (h0.trans hV)
  have hF : (2 * C₁)⁻¹ * (i.2.1 * Real.exp K) ^ (alphaExp ε - 3) ≤ F₀ := by
    have h2 : (2 * C₁)⁻¹ * (i.2.1 * Real.exp K) ^ (alphaExp ε - 3) = 1 / 2 * (C₁⁻¹ * (i.2.1 * Real.exp K) ^ (alphaExp ε - 3)) := by
      rw [mul_inv]
      ring
    rw [h2]
    linarith only [hE, h1, hV]
  have hp : 0 < i.2.1 ^ (3 - alphaExp ε) := Real.rpow_pos_of_pos hr _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hF hp.le)
  have e : i.2.1 ^ (3 - alphaExp ε) * i.2.1 ^ (alphaExp ε - 3) = 1 := by rw [← Real.rpow_add hr, show 3 - alphaExp ε + (alphaExp ε - 3) = 0 by ring, Real.rpow_zero]
  rw [Real.mul_rpow hr.le (Real.exp_pos K).le]
  calc _ = (2 * C₁)⁻¹ * (i.2.1 ^ (3 - alphaExp ε) * i.2.1 ^ (alphaExp ε - 3)) * Real.exp K ^ (alphaExp ε - 3) := by rw [e, mul_one]
    _ = _ := by ring

end Phi44Eps.Proofs.FrozenLimit
