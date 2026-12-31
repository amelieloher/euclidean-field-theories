module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S1112.Fourth.Comparison
import Phi44Eps.Proofs.S1112.Fourth.Limits
import Phi44Eps.Proofs.S1112.Covariance.Correlation
import Phi44Eps.Proofs.S1112.Limit.Cutoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Proposition 11.7: the fourth cumulant of the limit

Paper `paper/phi44eps.tex`, lines 4212–4258. For a fixed ratio `ℓ`, as `ε ↓ 0`:

1. the cumulant of `Φ` is `d⁴W_*(0)` at the functions `qᵢ^{1/ℓ}`, up to `C ε/ℓ` (`exists_fourth_removal`);
2. minus this derivative is `6 g_* ℓ^{-ε}` times the integral of four averages against `𝒫_ℓ`, up to `o(ε)` (`eventually_leading`);
3. that integral is the integral of four potentials, up to an error that is small for large `ℓ`, uniformly in `ε` (`exists_ratio`);
4. `g_*/ε → 2π²/9`, `ℓ^{-ε} → 1`, `𝒜(ε) → 1`, and the integral of the four potentials converges to its value at `ε = 0`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ScalingFour

variable {q : Fin 4 → Space → ℝ}

private theorem eventually_small {ε₀ : ℝ} (h : 0 < ε₀) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < ε₀ := Ioo_mem_nhdsGT h

/-- One bound for the four potentials. -/
private theorem exists_common_bound (hq : ∀ i, IsCc (q i)) : ∃ K ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 5 ∧ ∀ ε ∈ Set.Icc 0 ε₁, ∀ i x,
    Integrable (fun y => rieszKernel ε (x - y) * q i y) ∧ |potential ε (q i) x| ≤ K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ) := by
  choose K e hK he he' H using fun i => exists_potential_le (hq i)
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image (univ : Finset (Fin 4)) e univ_nonempty
  refine ⟨∑ i, K i, e i₀, he i₀, he' i₀, fun ε hε i x => ?_⟩
  obtain ⟨h1, h2⟩ := H i ε ⟨hε.1, hε.2.trans (hi₀ i (mem_univ i))⟩ x
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (single_le_sum (f := K) (fun j _ => hK j) (mem_univ i)) (by positivity))⟩

private theorem abs_prod_le {u : Fin 4 → ℝ} {B : ℝ} (h : ∀ i, |u i| ≤ B) : ‖∏ i, u i‖ ≤ B ^ 4 := by
  rw [Real.norm_eq_abs, abs_prod]
  refine (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h i).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin]

private theorem integrable_potential_prod (hq : ∀ i, IsCc (q i)) : Integrable fun x => ∏ i, potential 0 (q i) x := by
  obtain ⟨K, ε₁, hε₁, -, H⟩ := exists_common_bound hq
  exact (integrable_weight K).mono' (continuous_finsetProd _ fun i _ => continuous_potential ⟨le_rfl, by norm_num⟩ (hq i)).aestronglyMeasurable
    (ae_of_all _ fun x => abs_prod_le fun i => (H 0 ⟨le_rfl, hε₁.le⟩ i x).2)

/-- The integral of the product of the potentials converges as `ε ↓ 0` (lines 4254–4256). -/
private theorem tendsto_potential_prod (hq : ∀ i, IsCc (q i)) : Tendsto (fun ε => ∫ x, ∏ i, potential ε (q i) x) (𝓝[>] 0) (𝓝 (∫ x, ∏ i, potential 0 (q i) x)) := by
  obtain ⟨K, ε₁, hε₁, hε₁', H⟩ := exists_common_bound hq
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrable_weight K) (ae_of_all _ fun x => tendsto_finsetProd _ fun i _ => tendsto_potential (hq i) x)
  · filter_upwards [eventually_small hε₁] with ε hε
    exact (continuous_finsetProd _ fun i _ => continuous_potential ⟨hε.1.le, hε.2.le.trans hε₁'⟩ (hq i)).aestronglyMeasurable
  · filter_upwards [eventually_small hε₁] with ε hε
    exact ae_of_all _ fun x => abs_prod_le fun i => (H ε ⟨hε.1.le, hε.2.le⟩ i x).2

/-! ### The data of the fixed point -/

/-- What is used of the fixed point at one small `ε`. The bound `X` for `χ̄_*` does not depend on `ε`. -/
private structure Data (X C : ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1 / 5
  prob : IsProbabilityMeasure (fixedProfile ε)
  chi_pos : 0 < fixedScaledChi ε
  chi_le : fixedScaledChi ε ≤ X
  shape : fixedShape ε 1 = ENNReal.ofReal (fixedScaledChi ε)⁻¹ • (fixedProfile ε).map displacementConfig
  mass : fixedShape ε 2 Set.univ = ENNReal.ofReal (6 * fixedCoupling ε)
  coupling_pos : 0 < fixedCoupling ε
  coupling_le : fixedCoupling ε ≤ 3 * ε
  coupling : |fixedCoupling ε / ε - 2 * Real.pi ^ 2 / 9| ≤ C * ε

private theorem exists_data (h5 : FixedPointData.Stmt) : ∃ X C : ℝ, 0 < X ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, Data X C ε := by
  obtain ⟨ε₀, C, hε₀, H⟩ := h5
  have hG : ContinuousAt (fun ε : ℝ => Real.Gamma (1 - alphaExp ε / 2)) 0 := by
    have h1 : ContinuousAt Real.Gamma (1 - alphaExp 0 / 2) := (Real.differentiableAt_Gamma fun m h => by
      have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      unfold alphaExp at h
      linarith).continuousAt
    exact ContinuousAt.comp (f := fun ε : ℝ => 1 - alphaExp ε / 2) h1 (by unfold alphaExp; fun_prop)
  set G := Real.Gamma (1 - alphaExp 0 / 2)
  have hG' : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.Gamma (1 - alphaExp ε / 2) ≤ |G| + 1 :=
    (hG.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds (by linarith [le_abs_self G]))
  refine ⟨2 * (|G| + 1), |C|, by positivity, ?_⟩
  filter_upwards [hG', eventually_small hε₀, eventually_small (show (0 : ℝ) < 1 / 5 by norm_num), eventually_small (show (0 : ℝ) < (2 * (|C| + 1))⁻¹ by positivity)] with ε e1 e2 e3 e4
  obtain ⟨⟨y1, y2⟩, g1, g2, hP, -, -, -, s1, s2⟩ := H ε e2.1 e2.2
  have h0 := e2.1
  have hΓ : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [e3.2])
  have hχ : fixedScaledChi ε = fixedMass ε * Real.Gamma (1 - alphaExp ε / 2) := by rw [fixedScaledChi, cutMass, Real.one_rpow, one_div, div_inv_eq_mul]
  have hC : |C| * ε ≤ 1 / 2 := by
    have h1 : |C| * ε ≤ (|C| + 1) * (2 * (|C| + 1))⁻¹ := mul_le_mul (by linarith) e4.2.le h0.le (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hC' : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) h0.le
  have hcoup : |fixedCoupling ε / ε - 2 * Real.pi ^ 2 / 9| ≤ |C| * ε := by
    have h1 : fixedCoupling ε / ε - 2 * Real.pi ^ 2 / 9 = (fixedCoupling ε - 2 * Real.pi ^ 2 / 9 * ε) / ε := by field_simp
    rw [h1, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    refine g1.trans ?_
    calc C * ε ^ 2 = C * ε * ε := by ring
      _ ≤ |C| * ε * ε := mul_le_mul_of_nonneg_right hC' h0.le
  refine ⟨h0, e3.2.le, hP, ?_, ?_, s1, s2, g2, ?_, hcoup⟩
  · rw [hχ]
    exact mul_pos (by linarith) hΓ
  · rw [hχ]
    exact mul_le_mul (by linarith) e1 hΓ.le (by norm_num)
  · rw [← div_le_iff₀ h0]
    have h1 := (abs_le.1 hcoup).2
    have h2 : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    norm_num at h2
    linarith

/-! ### The leading term at a fixed ratio -/

/-- Lines 4229–4243, for a fixed `ℓ`. -/
private theorem eventually_leading (h3 : FixedPointCumulants.Stmt) (h4 : FixedShapeLeading.Stmt) (h5 : FixedPointData.Stmt) (hq : ∀ i, IsCc (q i)) {ℓ η : ℝ} (hℓ : 1 ≤ ℓ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |-(fixedWDeriv ε 0 fun i => dilateTest ε ℓ⁻¹ (q i)) - 6 * fixedCoupling ε * (ℓ ^ (-ε) * ∫ x, ∏ i, average ε ℓ (q i) x)| ≤ η * ε := by
  obtain ⟨X, C, hX, H5⟩ := exists_data h5
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  obtain ⟨C₄, ε₄, hε₄, H4⟩ := h4
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  set G : ℝ := X ^ 4 * ℓ ^ (10 : ℝ) with hG
  have hG0 : 0 < G := by positivity
  obtain ⟨L, f, hL, hf, hfa⟩ := exists_lipschitz_approx hℓ0 hq (show 0 < η / (72 * G) by positivity)
  filter_upwards [H5, eventually_small hε₃, eventually_small hε₄, eventually_small (show 0 < η / (2 * (G * L * (|C₄| + 1))) by positivity)] with ε D e3 e4 e5
  have h0 := D.pos
  obtain ⟨f1, f2, f3⟩ := (H4 ε e4.1 e4.2).1 f hf
  refine (abs_fourth_sub_le D.prob D.chi_pos D.coupling_pos D.mass (fun q hq => (H3 ε e3.1 e3.2 2 one_le_two q hq).2) hq hℓ0 hL hfa f1 f2 f3).trans ?_
  have a1 : fixedScaledChi ε ^ 4 * ℓ ^ (2 * (3 + alphaExp ε)) ≤ G := by
    refine mul_le_mul (pow_le_pow_left₀ D.chi_pos.le D.chi_le 4) (Real.rpow_le_rpow_of_exponent_le hℓ ?_) (by positivity) (by positivity)
    unfold alphaExp
    linarith [D.small]
  have a2 : 12 * fixedCoupling ε * (η / (72 * G)) ≤ η * ε / (2 * G) := by
    calc 12 * fixedCoupling ε * (η / (72 * G)) ≤ 12 * (3 * ε) * (η / (72 * G)) := by
          have := D.coupling_le
          gcongr
      _ = _ := by field_simp; norm_num
  have a3 : L * (C₄ * ε ^ 2) ≤ η * ε / (2 * G) := by
    have a4 : L * (C₄ * ε ^ 2) ≤ L * ((|C₄| + 1) * ε ^ 2) := by
      have := le_abs_self C₄
      gcongr
      linarith
    refine a4.trans ?_
    calc L * ((|C₄| + 1) * ε ^ 2) = L * (|C₄| + 1) * ε * ε := by ring
      _ ≤ L * (|C₄| + 1) * ε * (η / (2 * (G * L * (|C₄| + 1)))) := mul_le_mul_of_nonneg_left e5.2.le (by positivity)
      _ = _ := by field_simp
  calc _ ≤ G * (12 * fixedCoupling ε * (η / (72 * G)) + L * (C₄ * ε ^ 2)) := by
        by_cases h : 0 ≤ 12 * fixedCoupling ε * (η / (72 * G)) + L * (C₄ * ε ^ 2)
        · exact mul_le_mul_of_nonneg_right a1 h
        · exfalso
          refine h (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.coupling_pos.le) (by positivity)) (mul_nonneg hL.le ((abs_nonneg _).trans f3)))
    _ ≤ G * (η * ε / (2 * G) + η * ε / (2 * G)) := mul_le_mul_of_nonneg_left (add_le_add a2 a3) hG0.le
    _ = η * ε := by field_simp; ring

/-! ### Large ratios -/

private theorem supported_mono {a b : ℝ} (h : a ≤ b) {f : Space → ℝ} (hf : SupportedInCube a f) : SupportedInCube b f := fun x hx => hf x (hx.imp fun _ hk => h.trans_lt hk)

/-- For large `ℓ` the integral of the four averages is close to that of the four potentials, for all small `ε`. -/
private theorem eventually_ratio (h1 : ScalingLimitExists.Stmt) (h3 : FixedPointCumulants.Stmt) (h5 : FixedPointData.Stmt) (h6 : LimitCovariance.Stmt) (hq : ∀ i, IsCc (q i)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, |(∫ x, ∏ i, average ε ℓ (q i) x) - amplitude ε ^ 4 * ∫ x, ∏ i, potential ε (q i) x| ≤ 5 * η := by
  set p : Space → ℝ := fun x => ∑ i, |q i x| with hpdef
  have hqp (i : Fin 4) (x : Space) : |q i x| ≤ p x := single_le_sum (f := fun i => |q i x|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hp0 (x : Space) : 0 ≤ p x := sum_nonneg fun _ _ => abs_nonneg _
  have hp : IsCc p := by
    choose A hA0 hA using fun i => LimitCov.exists_radius (hq i)
    refine LimitCov.isCc_of_radius (A := ∑ i, A i) (continuous_finsetSum _ fun i _ => (hq i).1.abs) fun x hx => sum_eq_zero fun i _ => ?_
    rw [hA i x ((single_le_sum (f := A) (fun j _ => hA0 j) (mem_univ i)).trans_lt hx), abs_zero]
  obtain ⟨K, ε₁, hK, hε₁, hε₁', HK⟩ := exists_potential_le hp
  obtain ⟨w, hw, hw0, hw1, hwη⟩ := exists_cutoff K hη
  obtain ⟨a₁, ha₁, hs₁, hb₁⟩ := ScalingLimit.test_bounds hp
  obtain ⟨a₂, ha₂, hs₂, hb₂⟩ := ScalingLimit.test_bounds hw
  obtain ⟨C, ε₂, hε₂, H2⟩ := exists_second_removal h1 h3 h6
  obtain ⟨X, C₅, -, H5⟩ := exists_data h5
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  obtain ⟨C₆, ε₆, hε₆, H6⟩ := h6
  set b := max a₁ a₂
  have hlim : Tendsto (fun ℓ : ℝ => 4 * K ^ 3 * (|C b| * ℓ ^ (-(7 / 10) : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 / 10 by norm_num)).const_mul |C b|).const_mul (4 * K ^ 3)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (eventually_le_nhds hη)] with ℓ hℓ hℓη
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  filter_upwards [H5, eventually_small hε₁, eventually_small hε₂, eventually_small hε₃, eventually_small hε₆, eventually_small (show 0 < (|C₆| + 1)⁻¹ by positivity)] with ε D e1 e2 e3 e6 e7
  have h0 := D.pos
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, D.small⟩
  have hA1 := (H6 ε e6.1 e6.2).2.2.1
  have hA0 : 0 ≤ amplitude ε := by
    have a1 := (H6 ε e6.1 e6.2).2.1
    have a2 : C₆ * ε ≤ (|C₆| + 1) * (|C₆| + 1)⁻¹ := mul_le_mul (by linarith [le_abs_self C₆]) e7.2.le h0.le (by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at a2
    linarith
  have hsecond {f g : Space → ℝ} (hf : IsCc f) (hg : IsCc g) := second_eq D.prob D.chi_pos D.shape (fun q hq => (H3 ε e3.1 e3.2 1 le_rfl q hq).2) hf hg hℓ0
  have hform {f g : Space → ℝ} (hf : IsCc f) (hg : IsCc g) := rieszForm_eq_potential h0.le (by linarith [D.small]) hf hg
  have hmain := abs_prod_average_sub_le (δ := |C b| * ℓ ^ (-(7 / 10) : ℝ)) D.prob D.chi_pos hε hℓ0 hA0 hA1 (fun f g hf hg hf0 hg0 => ?_)
    (fun g hg x => ?_) hq hp hqp hK (fun x => (HK ε ⟨h0.le, e1.2.le⟩ x).2) hw hw0 hw1 ?_ hwη
  · exact hmain.trans (by linarith)
  · obtain ⟨c₁, -, s₁, m₁⟩ := ScalingLimit.test_bounds hf
    obtain ⟨c₂, -, s₂, m₂⟩ := ScalingLimit.test_bounds hg
    rw [← hsecond hf hg, ← hform hf hg]
    exact (H2 ε e2.1 e2.2 (max c₁ c₂) f g hf hg (supported_mono (le_max_left _ _) s₁) (supported_mono (le_max_right _ _) s₂) hf0 hg0
      (fun x => (m₁ x).trans (le_max_left _ _)) (fun x => (m₂ x).trans (le_max_right _ _)) ℓ hℓ).1
  · exact integrable_potential hε hg x
  · rw [← hsecond hw hp, ← hform hw hp]
    refine (H2 ε e2.1 e2.2 b w p hw hp (supported_mono (le_max_right _ _) hs₂) (supported_mono (le_max_left _ _) hs₁) hw0 hp0
      (fun x => (hb₂ x).trans (le_max_right _ _)) (fun x => (hb₁ x).trans (le_max_left _ _)) ℓ hℓ).2.trans ?_
    refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hℓ ?_) (by positivity) (abs_nonneg _)
    unfold alphaExp
    linarith [D.small]

end ScalingFour

open ScalingFour

theorem scalingFourthCumulant_of (h1 : Phi44Eps.ScalingLimitExists.Stmt) (_h2 : Phi44Eps.RescaledSecondMoment.Stmt) (h3 : Phi44Eps.FixedPointCumulants.Stmt) (h4 : Phi44Eps.FixedShapeLeading.Stmt)
    (h5 : Phi44Eps.FixedPointData.Stmt) (h6 : Phi44Eps.LimitCovariance.Stmt) : Phi44Eps.ScalingFourthCumulant.Stmt := by
  intro q hq
  choose b hb1 hb2 hb3 using fun i => ScalingLimit.test_bounds (hq i)
  set a := ∑ i, b i
  have hba (i : Fin 4) : b i ≤ a := single_le_sum (f := b) (fun j _ => zero_le_one.trans (hb1 j)) (mem_univ i)
  have ha : 1 ≤ a := (hb1 0).trans (hba 0)
  obtain ⟨C₁, ε₁, hε₁, H1⟩ := exists_fourth_removal h1 h3
  have H1 (ε : ℝ) (h0 : 0 < ε) (hlt : ε < ε₁) := H1 ε h0 hlt a q ha hq (fun i x hx => hb2 i x (hx.imp fun _ hk => (hba i).trans_lt hk)) fun i x => (hb3 i x).trans (hba i)
  refine ⟨?_, fun i x => ?_, integrable_potential_prod hq, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    exact (H1 ε hε.1 hε.2).1
  · obtain ⟨_, e, -, he, -, H⟩ := exists_potential_le (hq i)
    exact (H 0 ⟨le_rfl, he.le⟩ x).1
  obtain ⟨X, C, -, H5⟩ := exists_data h5
  have h6' := h6
  obtain ⟨C₆, ε₆, hε₆, H6⟩ := h6'
  change Tendsto _ _ (𝓝 (4 * Real.pi ^ 2 / 3 * ∫ x, ∏ i, potential 0 (q i) x))
  set I : ℝ → ℝ := fun ε => ∫ x, ∏ i, potential ε (q i) x
  -- the limits of the factors
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hA : Tendsto amplitude (𝓝[>] 0) (𝓝 1) := by
    have t1 : Tendsto (fun ε : ℝ => 1 - C₆ * ε) (𝓝[>] 0) (𝓝 1) := by simpa using (hid.const_mul C₆).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hε₆] with ε hε
      exact (H6 ε hε.1 hε.2).2.1
    · filter_upwards [Ioo_mem_nhdsGT hε₆] with ε hε
      exact (H6 ε hε.1 hε.2).2.2.1
  have hg : Tendsto (fun ε => fixedCoupling ε / ε) (𝓝[>] 0) (𝓝 (2 * Real.pi ^ 2 / 9)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (H5.mono fun ε D => D.coupling) ?_)
    simpa using hid.const_mul C
  refine Metric.tendsto_nhds.2 fun e he => ?_
  set η := e / 100 with hη
  have hη0 : 0 < η := by positivity
  -- the ratio
  have hC1 : Tendsto (fun ℓ : ℝ => |C₁ a| / ℓ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨ℓ, r1, r2, r3, r4⟩ := ((eventually_ratio h1 h3 h5 h6 hq hη0).and ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (2 * a)).and (hC1.eventually (eventually_le_nhds hη0))))).exists
  have hℓ0 : 0 < ℓ := one_pos.trans_le r2
  have hT : Tendsto (fun ε => 6 * (fixedCoupling ε / ε) * ℓ ^ (-ε) * (amplitude ε ^ 4 * I ε)) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 2 / 3 * I 0)) := by
    have t1 : Tendsto (fun ε : ℝ => ℓ ^ (-ε)) (𝓝[>] 0) (𝓝 1) := by
      have h := (Real.continuousAt_const_rpow (b := -0) hℓ0.ne').tendsto.comp hid.neg
      rw [neg_zero, Real.rpow_zero] at h
      exact h
    have h := ((hg.const_mul 6).mul t1).mul ((hA.pow 4).mul (tendsto_potential_prod hq))
    convert h using 2
    ring
  filter_upwards [Metric.tendsto_nhds.1 hT η hη0, r1, eventually_leading h3 h4 h5 hq r2 hη0, H5, Ioo_mem_nhdsGT hε₁] with ε b1 b2 b3 D e1
  have h0 := D.pos
  have b4 := (H1 ε e1.1 e1.2).2 ℓ r3
  rw [Real.dist_eq] at b1 ⊢
  set J := ∫ x, ∏ i, average ε ℓ (q i) x
  set c := jointCumulant (scalingLaw ε q) fun i y => y i
  set d := fixedWDeriv ε 0 fun i => dilateTest ε ℓ⁻¹ (q i)
  set M := 4 * Real.pi ^ 2 / 3 * I 0
  have t1 : |1 / ε * (d - c)| ≤ η := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ε), abs_sub_comm]
    calc 1 / ε * |c - d| ≤ 1 / ε * (|C₁ a| * (ε / ℓ)) := mul_le_mul_of_nonneg_left (b4.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
      _ = |C₁ a| / ℓ := by field_simp
      _ ≤ η := r4
  have t2 : |1 / ε * (-d - 6 * fixedCoupling ε * (ℓ ^ (-ε) * J))| ≤ η := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ε)]
    calc _ ≤ 1 / ε * (η * ε) := mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = η := by field_simp
  have t3 : |6 * (fixedCoupling ε / ε) * ℓ ^ (-ε) * (J - amplitude ε ^ 4 * I ε)| ≤ 18 * (5 * η) := by
    have u1 : 0 ≤ fixedCoupling ε / ε := div_nonneg D.coupling_pos.le h0.le
    have u2 : fixedCoupling ε / ε ≤ 3 := (div_le_iff₀ h0).2 D.coupling_le
    have u3 : 0 ≤ ℓ ^ (-ε) := Real.rpow_nonneg hℓ0.le _
    have u4 : ℓ ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r2 (by linarith)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ b2 (abs_nonneg _) (by norm_num)
    calc 6 * (fixedCoupling ε / ε) * ℓ ^ (-ε) ≤ 6 * 3 * 1 := mul_le_mul (by linarith) u4 u3 (by norm_num)
      _ = 18 := by norm_num
  have e2 : -(1 / ε) * c - M = 1 / ε * (d - c) + 1 / ε * (-d - 6 * fixedCoupling ε * (ℓ ^ (-ε) * J)) + 6 * (fixedCoupling ε / ε) * ℓ ^ (-ε) * (J - amplitude ε ^ 4 * I ε) +
      (6 * (fixedCoupling ε / ε) * ℓ ^ (-ε) * (amplitude ε ^ 4 * I ε) - M) := by
    ring
  rw [e2]
  refine ((abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)).trans_lt ?_
  have : e = 100 * η := by rw [hη]; ring
  linarith

end Phi44Eps.Proofs
