module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Integer moments under insertion balance, as used in P2:L2054–2059. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryMoments

private noncomputable def total {J W : Type*} [Fintype J] (w : W → ℝ≥0∞)
    (γ : J → Unit ⊕ W) : ℝ≥0∞ :=
  ∑ j, Sum.elim (fun _ => 0) w (γ j)

private theorem measurable_total {J W : Type*} [Fintype J] [MeasurableSpace W]
    {w : W → ℝ≥0∞} (hw : Measurable w) : Measurable (total (J := J) w) :=
  Finset.measurable_sum _ fun j _ => (measurable_const.sumElim hw).comp (measurable_pi_apply j)

private theorem total_erase_add {J W : Type*} [Fintype J] [DecidableEq J]
    (w : W → ℝ≥0∞) (γ : J → Unit ⊕ W) (j : J) :
    total w (Function.update γ j (Sum.inl ())) + Sum.elim (fun _ => 0) w (γ j) = total w γ := by
  unfold total
  have h :
      (∑ i, Sum.elim (fun _ => 0) w (Function.update γ j (Sum.inl ()) i)) =
        ∑ i ∈ Finset.univ.erase j, Sum.elim (fun _ => 0) w (γ i) := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, Sum.elim_inl, add_zero]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h, Finset.sum_erase_add _ _ (Finset.mem_univ j)]

private theorem add_pow_le_max_bound (a b : ℝ≥0∞) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ≥0∞) ^ k * (a ^ k + b ^ k) := by
  calc
    (a + b) ^ k ≤ (2 * max a b) ^ k := by
      apply pow_le_pow_left'
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
      rw [mul_pow]
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact le_add_left (le_refl _)
      · rw [max_eq_left h]
        exact le_add_right (le_refl _)

private theorem deletion_power_bound {J W : Type*} [Fintype J] [DecidableEq J]
    (w : W → ℝ≥0∞) (γ : J → Unit ⊕ W) (k : ℕ) :
    total w γ ^ (k + 1) ≤ (2 : ℝ≥0∞) ^ k * ∑ j,
      match γ j with
      | Sum.inl _ => 0
      | Sum.inr g => w g * (total w (Function.update γ j (Sum.inl ())) ^ k + w g ^ k) := by
  rw [pow_succ']
  have hsum :
      total w γ * total w γ ^ k = ∑ j, Sum.elim (fun _ => 0) w (γ j) * total w γ ^ k := by
    exact Finset.sum_mul _ _ _
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := total_erase_add w γ j
  cases hj : γ j with
  | inl u => simp
  | inr g =>
    rw [hj, Sum.elim_inr] at h
    simp only [Sum.elim_inr]
    rw [← h, mul_left_comm (2 ^ k)]
    gcongr
    exact add_pow_le_max_bound _ _ _

private theorem lintegral_power_step {J W : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace W] {μ : Measure (J → Unit ⊕ W)} {ν : Measure W}
    {w : W → ℝ≥0∞} {rate : (J → Unit ⊕ W) × W → ℝ≥0∞}
    (hw : Measurable w) (hrate : Measurable rate)
    (hbalance : ∀ F : (J → Unit ⊕ W) × W → ℝ≥0∞, Measurable F →
      (∫⁻ γ, ∑ j, match γ j with
        | Sum.inl _ => 0
        | Sum.inr g => F (Function.update γ j (Sum.inl ()), g) ∂μ) =
      ∫⁻ γ, ∫⁻ g, rate (γ, g) * F (γ, g) ∂ν ∂μ)
    (k : ℕ) {δ : ℝ≥0∞}
    (hfirst : ∀ γ, (∫⁻ g, rate (γ, g) * w g ∂ν) ≤ δ)
    (hpower : ∀ γ, (∫⁻ g, rate (γ, g) * w g ^ (k + 1) ∂ν) ≤ δ) :
    (∫⁻ γ, total w γ ^ (k + 1) ∂μ) ≤
      (2 : ℝ≥0∞) ^ k * ((∫⁻ γ, total w γ ^ k ∂μ) * δ + μ Set.univ * δ) := by
  let F : (J → Unit ⊕ W) × W → ℝ≥0∞ :=
    fun z => w z.2 * (total w z.1 ^ k + w z.2 ^ k)
  have ht := measurable_total (J := J) hw
  have hw' : Measurable (fun z : (J → Unit ⊕ W) × W => w z.2) := hw.comp measurable_snd
  have hF : Measurable F := hw'.mul (((ht.comp measurable_fst).pow_const k).add (hw'.pow_const k))
  calc
    (∫⁻ γ, total w γ ^ (k + 1) ∂μ) ≤
        ∫⁻ γ, (2 : ℝ≥0∞) ^ k * (∫⁻ g, rate (γ, g) * F (γ, g) ∂ν) ∂μ := by
      rw [lintegral_const_mul' (2 ^ k) (fun γ => ∫⁻ g, rate (γ, g) * F (γ, g) ∂ν)
        (by simp), ← hbalance F hF, ← lintegral_const_mul' (2 ^ k) _ (by simp)]
      exact lintegral_mono fun (γ : J → Unit ⊕ W) => deletion_power_bound w γ k
    _ ≤ ∫⁻ γ, (2 : ℝ≥0∞) ^ k * (total w γ ^ k * δ + δ) ∂μ := by
      apply lintegral_mono
      intro γ
      have hsection : Measurable (fun g => rate (γ, g) * w g) :=
        (hrate.comp (measurable_const.prodMk measurable_id)).mul hw
      have hsplit : ∀ g, rate (γ, g) * F (γ, g) =
          (rate (γ, g) * w g) * total w γ ^ k + rate (γ, g) * w g ^ (k + 1) := by
        intro g
        simp only [F, mul_add, pow_succ', mul_assoc]
      change 2 ^ k * (∫⁻ g, rate (γ, g) * F (γ, g) ∂ν) ≤
        2 ^ k * (total w γ ^ k * δ + δ)
      rw [lintegral_congr hsplit, lintegral_add_left (hsection.mul_const _),
        lintegral_mul_const _ hsection]
      exact mul_le_mul' (le_refl _) (add_le_add
        (by simpa only [mul_comm] using mul_le_mul' (hfirst γ) (le_refl (total w γ ^ k)))
        (hpower γ))
    _ = _ := by
      rw [lintegral_const_mul' (2 ^ k) (fun γ => total w γ ^ k * δ + δ) (by simp),
        lintegral_add_right (fun γ => total w γ ^ k * δ) (g := fun _ => δ) measurable_const,
        lintegral_mul_const _ (ht.pow_const k), lintegral_const, mul_comm δ (μ Set.univ)]

/-- A bound on the first through the `(q + 1)`st weighted birth integrals gives a bound
on the `(q + 1)`st moment of the total weight under insertion balance. The coefficient
depends only on the moment order and a ceiling for the common birth bound. -/
theorem exists_lintegral_sum_pow_succ_le_of_palm (A q : ℕ) :
    ∃ D : ℕ, 0 < D ∧
    ∀ {J W : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace W]
      {μ : Measure (J → Unit ⊕ W)} {ν : Measure W}
      {w : W → ℝ≥0∞} {rate : (J → Unit ⊕ W) × W → ℝ≥0∞} {δ : ℝ≥0∞},
    Measurable w → Measurable rate → μ Set.univ ≤ 1 → δ ≤ A →
    (∀ F : (J → Unit ⊕ W) × W → ℝ≥0∞, Measurable F →
      (∫⁻ γ, ∑ j, match γ j with
        | Sum.inl _ => 0
        | Sum.inr g => F (Function.update γ j (Sum.inl ()), g) ∂μ) =
      ∫⁻ γ, ∫⁻ g, rate (γ, g) * F (γ, g) ∂ν ∂μ) →
    (∀ i : ℕ, i ≤ q → ∀ γ, (∫⁻ g, rate (γ, g) * w g ^ (i + 1) ∂ν) ≤ δ) →
    (∫⁻ γ, (∑ j, Sum.elim (fun _ => 0) w (γ j)) ^ (q + 1) ∂μ) ≤ D * δ := by
  induction q with
  | zero =>
    refine ⟨2, by decide, ?_⟩
    intro J W _ _ _ μ ν w rate δ hw hrate hμ _ hbalance hbirth
    have hb : ∀ γ, (∫⁻ g, rate (γ, g) * w g ∂ν) ≤ δ := by
      simpa using hbirth 0 le_rfl
    have h := lintegral_power_step hw hrate hbalance 0 hb (hbirth 0 le_rfl)
    refine h.trans ?_
    simp only [pow_zero, one_mul, lintegral_const, Nat.cast_ofNat, two_mul]
    have hmass := mul_le_mul' hμ (le_refl δ)
    rw [one_mul] at hmass
    exact add_le_add hmass hmass
  | succ q ih =>
    obtain ⟨D, hD, hmoment⟩ := ih
    refine ⟨2 ^ (q + 1) * (D * A + 1), by positivity, ?_⟩
    intro J W _ _ _ μ ν w rate δ hw hrate hμ hδ hbalance hbirth
    have hb : ∀ γ, (∫⁻ g, rate (γ, g) * w g ∂ν) ≤ δ := by
      simpa using hbirth 0 (Nat.zero_le _)
    have hlow : (∫⁻ γ, total w γ ^ (q + 1) ∂μ) ≤ D * δ :=
      hmoment hw hrate hμ hδ hbalance fun i hi => hbirth i (Nat.le_succ_of_le hi)
    refine (lintegral_power_step hw hrate hbalance (q + 1) hb (hbirth _ le_rfl)).trans ?_
    calc
      _ ≤ (2 : ℝ≥0∞) ^ (q + 1) * ((D * A : ℝ≥0∞) * δ + 1 * δ) := by
        gcongr
        exact hlow.trans (mul_le_mul' (le_refl _) hδ)
      _ = _ := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
          add_mul, mul_assoc, one_mul]

end SigmaModel.HistoryMoments
