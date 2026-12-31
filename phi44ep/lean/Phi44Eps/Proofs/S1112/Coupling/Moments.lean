module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Moments of random variables with values in `[0,∞]`

Paper `paper/phi44eps.tex`, line 3983: `‖u‖_b = sup_y E[|u(y)|^b]^{1/b}`. Here `nm P b X = E[X^b]^{1/b}` for `X ≥ 0`. The drifts of the two equations are integrals, so their moments are bounded by Minkowski's
inequality for integrals (`nm_lintegral_le`), which the paper uses in (e.scal.contract).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {μ : Measure T} {b : ℝ} {X Y : Ω → ℝ≥0∞}

/-- `E[X^b]^{1/b}`. -/
@[expose] noncomputable def nm (P : Measure Ω) (b : ℝ) (X : Ω → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ ω, X ω ^ b ∂P) ^ (1 / b)

theorem nm_mono_ae (hb : 0 < b) (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) : nm P b X ≤ nm P b Y :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hω => ENNReal.rpow_le_rpow hω hb.le)) (by positivity)

theorem nm_mono (hb : 0 < b) (h : ∀ ω, X ω ≤ Y ω) : nm P b X ≤ nm P b Y := nm_mono_ae hb (.of_forall h)

theorem nm_congr_ae (h : ∀ᵐ ω ∂P, X ω = Y ω) : nm P b X = nm P b Y := by
  have h1 : ∫⁻ ω, X ω ^ b ∂P = ∫⁻ ω, Y ω ^ b ∂P := lintegral_congr_ae (h.mono fun ω hω => congrArg (· ^ b) hω)
  rw [nm, nm, h1]

theorem nm_zero (hb : 0 < b) : nm P b (fun _ => 0) = 0 := by simp [nm, ENNReal.zero_rpow_of_pos, hb]

theorem nm_rpow (hb : 0 < b) (X : Ω → ℝ≥0∞) : nm P b X ^ b = ∫⁻ ω, X ω ^ b ∂P := by
  rw [nm, ← ENNReal.rpow_mul, one_div_mul_cancel hb.ne', ENNReal.rpow_one]

theorem lintegral_rpow_le (hb : 0 < b) {A : ℝ≥0∞} (h : nm P b X ≤ A) : ∫⁻ ω, X ω ^ b ∂P ≤ A ^ b := by
  rw [← nm_rpow hb]
  exact ENNReal.rpow_le_rpow h hb.le

theorem nm_le_of_lintegral (hb : 0 < b) {A : ℝ≥0∞} (h : ∫⁻ ω, X ω ^ b ∂P ≤ A ^ b) : nm P b X ≤ A := by
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hb.ne', ENNReal.rpow_one]

theorem nm_add_le (hb : 1 ≤ b) (hX : Measurable X) (hY : Measurable Y) : nm P b (fun ω => X ω + Y ω) ≤ nm P b X + nm P b Y :=
  ENNReal.lintegral_Lp_add_le hX.aemeasurable hY.aemeasurable hb

theorem nm_const_mul (hb : 0 < b) (c : ℝ≥0∞) (hX : Measurable X) : nm P b (fun ω => c * X ω) = c * nm P b X := by
  simp only [nm, ENNReal.mul_rpow_of_nonneg _ _ hb.le]
  rw [lintegral_const_mul _ (hX.pow_const b), ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hb.ne', ENNReal.rpow_one]

theorem nm_const [IsProbabilityMeasure P] (hb : 0 < b) (c : ℝ≥0∞) : nm P b (fun _ => c) = c := by
  rw [nm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hb.ne', ENNReal.rpow_one]

theorem measurable_nm [SFinite P] {F : T × Ω → ℝ≥0∞} (hF : Measurable F) : Measurable fun t => nm P b fun ω => F (t, ω) :=
  (Measurable.lintegral_prod_right' (hF.pow_const b)).pow_const _

/-- The moments increase with the order. -/
theorem nm_le_nm [IsProbabilityMeasure P] {b' : ℝ} (hb : 0 < b) (h : b ≤ b') (hX : Measurable X) : nm P b X ≤ nm P b' X := by
  have := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := P) hb h (f := X) hX.aestronglyMeasurable
  simpa only [eLpNorm', enorm_eq_self, nm] using this

/-- **Minkowski's inequality for integrals.** -/
theorem nm_lintegral_le [SFinite P] [SFinite μ] (hb : 1 ≤ b) {F : T × Ω → ℝ≥0∞} (hF : Measurable F) :
    nm P b (fun ω => ∫⁻ t, F (t, ω) ∂μ) ≤ ∫⁻ t, nm P b (fun ω => F (t, ω)) ∂μ := by
  have hb0 : 0 < b := one_pos.trans_le hb
  rcases hb.eq_or_lt with rfl | hb1
  · simp only [nm, ENNReal.rpow_one, div_one]
    rw [lintegral_lintegral_swap (f := fun ω t => F (t, ω)) (hF.comp measurable_swap).aemeasurable]
  set c : T → ℝ≥0∞ := fun t => nm P b fun ω => F (t, ω) with hc
  have hcm : Measurable c := measurable_nm hF
  set M := ∫⁻ t, c t ∂μ with hM
  rcases eq_or_ne M ⊤ with h | hMt
  · rw [h]; exact le_top
  have hc_top : ∀ᵐ t ∂μ, c t < ⊤ := ae_lt_top hcm hMt
  -- where `c` vanishes, so does `F`
  have h0 : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, c t = 0 → F (t, ω) = 0 := .of_forall fun t => by
    by_cases h : c t = 0
    · have h1 : ∫⁻ ω, F (t, ω) ^ b ∂P = 0 := by
        rw [← nm_rpow hb0 (fun ω => F (t, ω))]
        change c t ^ b = 0
        rw [h, ENNReal.zero_rpow_of_pos hb0]
      have h2 := (lintegral_eq_zero_iff ((hF.comp measurable_prodMk_left).pow_const b)).1 h1
      filter_upwards [h2] with ω hω _
      exact (ENNReal.rpow_eq_zero_iff_of_pos hb0).1 hω
    · exact .of_forall fun ω h' => absurd h' h
  have hms : MeasurableSet {p : T × Ω | c p.1 = 0 → F p = 0} := by
    have e : {p : T × Ω | c p.1 = 0 → F p = 0} = {p | c p.1 = 0}ᶜ ∪ {p | F p = 0} := by ext p; simp [imp_iff_not_or]
    rw [e]
    exact (measurableSet_eq_fun (hcm.comp measurable_fst) measurable_const).compl.union (measurableSet_eq_fun hF measurable_const)
  have h0' : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, c t = 0 → F (t, ω) = 0 := by
    exact (Measure.ae_ae_comm (p := fun t ω => c t = 0 → F (t, ω) = 0) hms).1 h0
  obtain ⟨q, hq⟩ : ∃ q, b.HolderConjugate q := ⟨_, Real.HolderConjugate.conjExponent hb1⟩
  have hq0 : 0 < q := hq.symm.pos
  have hbq : b / q = b - 1 := hq.div_conj_eq_sub_one
  refine nm_le_of_lintegral hb0 ?_
  -- the inequality of Hölder at one point
  have key : ∀ᵐ ω ∂P, (∫⁻ t, F (t, ω) ∂μ) ^ b ≤ M ^ (b - 1) * ∫⁻ t, F (t, ω) ^ b * c t ^ (1 - b) ∂μ := by
    filter_upwards [h0'] with ω hω
    have h1 : ∫⁻ t, F (t, ω) ∂μ ≤ ∫⁻ t, (F (t, ω) * c t ^ (-(1 / q))) * c t ^ (1 / q) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hω, hc_top] with t h2 h3
      by_cases h4 : c t = 0
      · rw [h2 h4]; exact zero_le
      · rw [mul_assoc, ← ENNReal.rpow_add _ _ h4 h3.ne, neg_add_cancel, ENNReal.rpow_zero, mul_one]
    have hm1 : Measurable fun t => F (t, ω) := hF.comp measurable_prodMk_right
    have h5 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq (hm1.mul (hcm.pow_const (-(1 / q)))).aemeasurable (hcm.pow_const (1 / q)).aemeasurable
    have h6 : (∫⁻ t, F (t, ω) ∂μ) ^ b ≤ ((∫⁻ t, (F (t, ω) * c t ^ (-(1 / q))) ^ b ∂μ) ^ (1 / b) * (∫⁻ t, (c t ^ (1 / q)) ^ q ∂μ) ^ (1 / q)) ^ b :=
      ENNReal.rpow_le_rpow (h1.trans h5) hb0.le
    refine h6.trans_eq ?_
    have e1 (t : T) : (c t ^ (1 / q)) ^ q = c t := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have e2 (t : T) : (F (t, ω) * c t ^ (-(1 / q))) ^ b = F (t, ω) ^ b * c t ^ (1 - b) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ← ENNReal.rpow_mul]
      congr 2
      have : 1 / q * b = b - 1 := by rw [← hbq]; ring
      linarith
    simp only [e1, e2]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hb0.ne', ENNReal.rpow_one, mul_comm]
    congr 2
    rw [← hbq]; ring
  have hm2 : Measurable fun p : T × Ω => F p ^ b * c p.1 ^ (1 - b) := (hF.pow_const b).mul ((hcm.comp measurable_fst).pow_const _)
  calc ∫⁻ ω, (∫⁻ t, F (t, ω) ∂μ) ^ b ∂P ≤ ∫⁻ ω, M ^ (b - 1) * ∫⁻ t, F (t, ω) ^ b * c t ^ (1 - b) ∂μ ∂P := lintegral_mono_ae key
    _ = M ^ (b - 1) * ∫⁻ t, (∫⁻ ω, F (t, ω) ^ b ∂P) * c t ^ (1 - b) ∂μ := by
        have hm3 : Measurable fun ω => ∫⁻ t, F (t, ω) ^ b * c t ^ (1 - b) ∂μ := hm2.lintegral_prod_left'
        rw [lintegral_const_mul _ hm3]
        congr 1
        rw [lintegral_lintegral_swap (f := fun ω t => F (t, ω) ^ b * c t ^ (1 - b)) (hm2.comp measurable_swap).aemeasurable]
        exact lintegral_congr fun t => lintegral_mul_const _ ((hF.comp measurable_prodMk_left).pow_const b)
    _ ≤ M ^ (b - 1) * M := by
        refine mul_le_mul_right ?_ _
        refine lintegral_mono_ae ?_
        filter_upwards [hc_top] with t ht
        rw [← nm_rpow hb0 fun ω => F (t, ω)]
        change c t ^ b * c t ^ (1 - b) ≤ c t
        by_cases h4 : c t = 0
        · rw [h4, ENNReal.zero_rpow_of_pos hb0, zero_mul]
        · rw [← ENNReal.rpow_add _ _ h4 ht.ne, add_sub_cancel, ENNReal.rpow_one]
    _ = M ^ b := by
        by_cases h4 : M = 0
        · rw [h4, mul_zero, ENNReal.zero_rpow_of_pos hb0]
        · nth_rewrite 2 [← ENNReal.rpow_one M]
          rw [← ENNReal.rpow_add _ _ h4 hMt, sub_add_cancel]

/-- Minkowski's inequality for series. -/
theorem nm_tsum_le [SFinite P] {ι : Type*} [Countable ι] (hb : 1 ≤ b) {F : ι → Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    nm P b (fun ω => ∑' i, F i ω) ≤ ∑' i, nm P b (F i) := by
  let _ : MeasurableSpace ι := ⊤
  have h := nm_lintegral_le (P := P) (μ := Measure.count (α := ι)) hb (F := fun p => F p.1 p.2) (measurable_from_prod_countable_right fun i => hF i)
  simpa only [lintegral_count] using h

/-- Fatou's lemma. -/
theorem nm_le_of_tendsto (hb : 0 < b) {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) (h : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (X ω))) {A : ℕ → ℝ≥0∞}
    {a : ℝ≥0∞} (hA : ∀ᶠ n in atTop, nm P b (F n) ≤ A n) (ha : Tendsto A atTop (𝓝 a)) : nm P b X ≤ a := by
  refine nm_le_of_lintegral hb ?_
  calc ∫⁻ ω, X ω ^ b ∂P ≤ ∫⁻ ω, liminf (fun n => F n ω ^ b) atTop ∂P := by
        refine lintegral_mono_ae (h.mono fun ω hω => ?_)
        exact (hω.ennrpow_const b).liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ^ b ∂P) atTop := lintegral_liminf_le fun n => (hF n).pow_const b
    _ ≤ liminf (fun n => A n ^ b) atTop := liminf_le_liminf (hA.mono fun n hn => lintegral_rpow_le hb hn)
    _ = a ^ b := (ha.ennrpow_const b).liminf_eq

/-- A variable with a finite moment is finite almost surely. -/
theorem ae_lt_top_of_nm (hb : 0 < b) (hX : Measurable X) (h : nm P b X ≠ ⊤) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  have h1 : ∫⁻ ω, X ω ^ b ∂P ≠ ⊤ := by
    rw [← nm_rpow hb]
    exact ENNReal.rpow_ne_top_of_nonneg hb.le h
  exact (ae_lt_top (hX.pow_const b) h1).mono fun ω hω => (ENNReal.rpow_lt_top_iff_of_pos hb).1 hω

end Phi44Eps.Proofs.ObsCoupling
