module

public import SigmaModel.Proofs.Hist.JetLocalisation.NumericalBounds
public import SigmaModel.Proofs.Hist.JetLocalisation.UniformInputs
import SigmaModel.Proofs.Hist.JetLocalisation.ShortTest

/-! The pointwise agreement and L² estimates with their uniform spatial rates, P2:L2247–2275. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryJetInsertion HistoryInsertionSmallness
open scoped ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ p U c Btail K : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {w : Fin m → Amb n} {E : Set d.Word}

noncomputable section

@[expose] def spatialRate (α : ℝ) : ℝ := α / 64

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem neighbourhood_card_rate (I : Fin m → X ⊕ Y) (hm : m ≤ 9) {t : ℕ} (ht : t ≤ s)
    (hs : 1 ≤ s) (hK : ∀ s : ℕ, 1 ≤ s →
      9 * (2 * (s : ℝ) + 1) ^ 2 ≤ K * Real.exp (spatialRate α * s)) :
    ((Compact.neighbourhood (jetSites d I Finset.univ) t).card : ℝ) ≤
      K * Real.exp (spatialRate α * s) := by
  have hc : (jetSites d I Finset.univ).card ≤ 9 := by
    refine Finset.card_image_le.trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin] using hm
  refine (le_trans ?_ (hK s hs))
  exact_mod_cast (HistLog.card_neighbourhood_le (jetSites d I Finset.univ) t).trans
    (Nat.mul_le_mul hc (Nat.pow_le_pow_left (by omega) _))

theorem short_bound_rate
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r) (hM : 0 < M)
    (hg : jetGrowth C / M ≤ spatialRate α)
    (hI : admissibleJet I) (hw : ∀ i, ‖w i‖ ≤ 1) (γ : d.Collection) :
    |shortInsertionTest d E r M s I w γ| ≤
      3 * testConst C * d.b ^ (9 * (P + 1)) * Real.exp (spatialRate α * s) := by
  refine (shortInsertionTest_le hp hM hI hw γ).trans ?_
  have hC := hp.rules.positive.1
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have hT := testConst_nonneg (zero_le_one.trans hC)
  have hl := Real.log_nonneg (one_le_growth hC)
  have h : (729 / 8 * Real.log (HistoryInsertionSmallness.growth C)) / M ≤ spatialRate α :=
    (div_le_div_of_nonneg_right (show _ ≤ jetGrowth C by unfold jetGrowth; linarith) hM.le).trans hg
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hT) (pow_nonneg hb _))
  apply Real.exp_le_exp.mpr
  convert mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) s) using 1
  ring

@[expose] def smallScale (sStar : ℕ) : ℕ := 2 * sStar + 2

theorem short_agreement_rate {γ : d.Collection} (S S' : Setup d)
    (H : ShortAgreement d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ S'.r₀ I w γ)
    (hp' : PointData d C P c₀ cPath α sStar M₀ β₀ S'.r₀)
    (hE : MeasurableSet E) (hs : 1 ≤ s) (hα : 0 < α)
    (hg : jetGrowth C / M ≤ spatialRate α)
    (hK : 0 ≤ K) (hvol : ∀ s : ℕ, 1 ≤ s →
      9 * (2 * (s : ℝ) + 1) ^ 2 ≤ K * Real.exp (spatialRate α * s)) :
    |shortInsertionTest d E S.r₀ M s I w γ - shortInsertionTest d E S'.r₀ M s I w γ| ≤
      (deletionPrefactor C K + 6 * testConst C *
        Real.exp (2 * spatialRate α * smallScale sStar)) *
      d.b ^ (11 * (P + 1)) * Real.exp (-spatialRate α * s) := by
  have hC := H.point.rules.positive.1
  have hb := H.point.rules.positive.2.1
  have hv : 0 < spatialRate α := div_pos hα (by norm_num)
  have hD := deletionPrefactor_nonneg hC hK
  have hT := testConst_nonneg (zero_le_one.trans hC)
  have hK' : 0 ≤ 6 * testConst C * Real.exp (2 * spatialRate α * smallScale sStar) :=
    mul_nonneg (mul_nonneg (by norm_num) hT) (Real.exp_nonneg _)
  by_cases hh : sStar ≤ s
  · have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
    have hdec : 4 * spatialRate α * (s : ℝ) ≤ α * s := by
      unfold spatialRate
      nlinarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) s)]
    have hbound := deletionBound_rate (P := P) hC hb hv hg hK
      (neighbourhood_card_rate (d := d) I hm (show s / 8 ≤ s by omega) hs hvol) hdec
    exact (H.test_agreement S S' hE hh).trans (hbound.trans
      (prefactor_mono hD (le_add_of_nonneg_right hK') hb le_rfl
        (by linarith [mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) s)])))
  · have h₁ := short_bound_rate (E := E) (s := s) H.point H.hM hg H.admissible H.norm γ
    have h₂ := short_bound_rate (E := E) (s := s) hp' H.hM hg H.admissible H.norm γ
    have hsmall : (s : ℝ) ≤ smallScale sStar := by
      exact_mod_cast (show s ≤ smallScale sStar by unfold smallScale; omega)
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have he : spatialRate α * s ≤ 2 * spatialRate α * smallScale sStar - spatialRate α * s := by
      linarith [mul_le_mul_of_nonneg_left hsmall hv.le]
    calc
      _ = (6 * testConst C) * d.b ^ (9 * (P + 1)) * Real.exp (spatialRate α * s) := by ring
      _ ≤ (6 * testConst C) * d.b ^ (11 * (P + 1)) *
          Real.exp (2 * spatialRate α * smallScale sStar - spatialRate α * s) :=
        prefactor_mono (mul_nonneg (by norm_num) hT) le_rfl hb (by omega) he
      _ = (6 * testConst C * Real.exp (2 * spatialRate α * smallScale sStar)) *
          d.b ^ (11 * (P + 1)) * Real.exp (-spatialRate α * s) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
      _ ≤ _ := prefactor_mono hK' (le_add_of_nonneg_left hD) hb le_rfl le_rfl

end
end SigmaModel.HistoryJetLocalisation
