module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import YMFlow.M2.Proofs.ThirdGauge.JKern
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03

/-!
# x.thirdgauge: facts about the Gaussian fields (10:273, 10:278)

The law of one coordinate of a centred Gaussian field, its tail (copied from M2
`Proofs/Localisation/Gauss.lean`), its first absolute moment `E|⟨t_a, Z_f⟩| ≤ 1 + Γ(f,a;f,a)`, and
"By the Borel–Cantelli lemma `X_k` has at most polynomial growth almost surely" (10:278): a bounded
field plus a Gaussian field with bounded variances has at most linear growth almost surely
(`ae_finite_setOf_mem`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Gaussian tails (copied from M2 `Proofs/Localisation/Gauss.lean`) -/

/-! ## One coordinate -/

theorem measurable_coord {Ω : Type} [MeasurableSpace Ω] {Y : Ω → Field ℤ (Lie N)}
    (hY : Measurable Y) (f : Link ℤ) (a : LieIdx N) :
    Measurable fun ω => inner ℝ (lieBasis N a) (Y ω f) :=
  (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply f).comp hY)

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
  {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

/-- `E|y| ≤ 1 + v` for `N(0, v)`. -/
theorem lintegral_abs_gaussianReal (v : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal |y| ∂(gaussianReal 0 v) ≤ ENNReal.ofReal (1 + v) := by
  have hint : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hvar : ∫ y, y ^ 2 ∂(gaussianReal 0 v) = v := by
    have h := variance_of_integral_eq_zero (X := fun y : ℝ => y) (μ := gaussianReal 0 v)
      measurable_id.aemeasurable (by simp [integral_id_gaussianReal])
    rw [← h, variance_fun_id_gaussianReal]
  calc ∫⁻ y, ENNReal.ofReal |y| ∂(gaussianReal 0 v) ≤ ∫⁻ y, ENNReal.ofReal (1 + y ^ 2) ∂(gaussianReal 0 v) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by
          nlinarith [abs_nonneg y, sq_abs y])
    _ = ENNReal.ofReal (∫ y, (1 + y ^ 2) ∂(gaussianReal 0 v)) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).add hint)
          (Filter.Eventually.of_forall fun y => (by positivity : (0 : ℝ) ≤ 1 + y ^ 2))).symm
    _ = ENNReal.ofReal (1 + v) := by
        rw [integral_add (integrable_const 1) hint, hvar]; simp

/-- `E‖Z_f‖ ≤ dim (1 + V)` if the variances are at most `V`. -/
theorem lintegral_enorm_le (hZ : IsCentredGaussianField P Z Γ) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ f a, Γ (f, a) (f, a) ≤ V) (f : Link ℤ) :
    ∫⁻ ω, ‖Z ω f‖ₑ ∂P ≤ Fintype.card (LieIdx N) * ENNReal.ofReal (1 + V) := by
  have h1 : ∀ ω, ‖Z ω f‖ₑ ≤ ∑ a, ENNReal.ofReal |inner ℝ (lieBasis N a) (Z ω f)| := fun ω => by
    rw [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg fun a _ => abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal (Lib.SUChart.norm_le_sum_inner _)
  calc ∫⁻ ω, ‖Z ω f‖ₑ ∂P ≤ ∫⁻ ω, ∑ a, ENNReal.ofReal |inner ℝ (lieBasis N a) (Z ω f)| ∂P :=
        lintegral_mono h1
    _ = ∑ a, ∫⁻ ω, ENNReal.ofReal |inner ℝ (lieBasis N a) (Z ω f)| ∂P :=
        lintegral_finsetSum _ fun a _ => (measurable_coord hZ.1 f a).abs.ennreal_ofReal
    _ ≤ ∑ _a : LieIdx N, ENNReal.ofReal (1 + V) := Finset.sum_le_sum fun a _ => by
        rw [← lintegral_map (f := fun y => ENNReal.ofReal |y|) (by fun_prop)
          (measurable_coord hZ.1 f a), Lib.Gaussian.map_coord hZ f a]
        refine (lintegral_abs_gaussianReal _).trans (ENNReal.ofReal_le_ofReal ?_)
        simp only [Real.coe_toNNReal']
        have := max_le_max (hV f a) (le_refl (0 : ℝ))
        rw [max_eq_left hV0] at this
        linarith
    _ = _ := by simp

/-! ## Polynomial growth almost surely (Borel–Cantelli) -/

theorem tsum_exp_ldist_ne_top {ρ : ℝ} (hρ : 0 < ρ) (e : Link ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(ρ * (ldist e f : ℝ)))) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Lib.Series.tsum_pt_exp_ne_top hρ))
    (le_trans (le_of_eq (tsum_congr fun f => ?_)) (Lib.Series.tsum_fine_le ρ e.1))
  rw [ldist, Lib.LatticeSym.pdist_comm']

/-- A bounded field plus a centred Gaussian field with bounded variances has at most linear growth,
almost surely. -/
theorem ae_hasPolyGrowth [IsProbabilityMeasure P] (hZ : IsCentredGaussianField P Z Γ) {V : ℝ}
    (hV : ∀ f a, Γ (f, a) (f, a) ≤ V) (A : Field ℤ (Lie N)) {M : ℝ} (hA : ∀ f, ‖A f‖ ≤ M) :
    ∀ᵐ ω ∂P, HasPolyGrowth (A + Z ω) := by
  set V' := max V 1
  have hV' : 0 < V' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e0 : Link ℤ := (0, 0)
  set s : Link ℤ × LieIdx N → Set Ω₀ := fun i =>
    {ω | (1 + (ldist e0 i.1 : ℝ)) < |inner ℝ (lieBasis N i.2) (Z ω i.1)|}
  have hs : ∀ i, P (s i) ≤ ENNReal.ofReal (2 * Real.exp (-((1 / (2 * V')) * (ldist e0 i.1 : ℝ)))) := by
    intro i
    have hd : (0 : ℝ) ≤ ldist e0 i.1 := Nat.cast_nonneg _
    rw [Lib.Gaussian.coord_tail_eq hZ i.1 i.2]
    refine (Lib.Gaussian.gauss_tail ((hV i.1 i.2).trans (le_max_left _ _)) hV' (by positivity)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    rw [neg_le_neg_iff, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hsum : ∑' i, P (s i) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [ENNReal.tsum_prod']
    simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (by simp) ?_
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) (tsum_exp_ldist_ne_top (by positivity) e0)
  filter_upwards [ae_finite_setOf_mem hsum] with ω hω
  set F := hω.toFinset
  set M' := M + Fintype.card (LieIdx N) + ∑ i ∈ F, ‖Z ω i.1‖
  refine ⟨1, e0, ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M')) (iSup_le fun f => ?_)⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : (0 : ℝ) ≤ ldist e0 f := Nat.cast_nonneg _
  have hu : 1 ≤ 1 + (ldist e0 f : ℝ) := by linarith
  rw [Real.rpow_one, div_le_iff₀ (by linarith)]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA f)
  have hF : 0 ≤ ∑ i ∈ F, ‖Z ω i.1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZf : ‖Z ω f‖ ≤ (Fintype.card (LieIdx N) + ∑ i ∈ F, ‖Z ω i.1‖) * (1 + (ldist e0 f : ℝ)) := by
    by_cases hb : ∃ a, (f, a) ∈ F
    · obtain ⟨a, ha⟩ := hb
      have := Finset.single_le_sum (f := fun i : Link ℤ × LieIdx N => ‖Z ω i.1‖)
        (fun _ _ => norm_nonneg _) ha
      simp only at this
      nlinarith
    · push Not at hb
      have hgood : ∀ a, |inner ℝ (lieBasis N a) (Z ω f)| ≤ 1 + (ldist e0 f : ℝ) := fun a => by
        have : (f, a) ∉ {i | ω ∈ s i} := fun h => hb a (by simpa [F] using h)
        simpa [s] using this
      calc ‖Z ω f‖ ≤ ∑ a, |inner ℝ (lieBasis N a) (Z ω f)| := Lib.SUChart.norm_le_sum_inner _
        _ ≤ ∑ _a : LieIdx N, (1 + (ldist e0 f : ℝ)) := Finset.sum_le_sum fun a _ => hgood a
        _ = Fintype.card (LieIdx N) * (1 + (ldist e0 f : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := by nlinarith
  calc ‖(A + Z ω) f‖ ≤ ‖A f‖ + ‖Z ω f‖ := norm_add_le _ _
    _ ≤ M * (1 + (ldist e0 f : ℝ)) + (Fintype.card (LieIdx N) + ∑ i ∈ F, ‖Z ω i.1‖) *
        (1 + (ldist e0 f : ℝ)) := by nlinarith [hA f]
    _ = M' * (1 + (ldist e0 f : ℝ)) := by simp only [M']; ring

end YMFlow.M2.Proofs.ThirdGauge
