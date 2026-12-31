module

public import SigmaModel.Proofs.Hist.JetLocalisation.FactorTest
public import SigmaModel.Proofs.Hist.JetLocalisation.Quantitative

/-! Uniform constant and spatial rate for factorisation of the short tests, P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryInsertionSmallness HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ K : ℝ} {P sStar s : ℕ} {S : Setup d}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {γ : d.Collection} {E : Set d.Word}
  {A D : Finset (Fin m)}

@[expose] noncomputable def factorPrefactor (C K α : ℝ) (sStar : ℕ) : ℝ :=
  (2 ^ 10 : ℝ) * partitionCount * deletionPrefactor C K +
    (3 * testConst C + (3 * testConst C) ^ 2) *
      Real.exp (3 * spatialRate α * smallScale sStar)

theorem short_factorisation_rate
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ I v A D γ)
    (hA : A.Nonempty) (hD : D.Nonempty) (hE : MeasurableSet E) (hα : 0 < α)
    (hg : jetGrowth C / M ≤ spatialRate α)
    (hK : 0 ≤ K) (hvol : ∀ s : ℕ, 1 ≤ s →
      9 * (2 * (s : ℝ) + 1) ^ 2 ≤ K * Real.exp (spatialRate α * s)) :
    |shortInsertionTest d E S.r₀ M s I v γ -
      shortInsertionTest d E S.r₀ M s (I ∘ A.orderEmbOfFin rfl) (v ∘ A.orderEmbOfFin rfl) γ *
      shortInsertionTest d E S.r₀ M s (I ∘ D.orderEmbOfFin rfl) (v ∘ D.orderEmbOfFin rfl) γ| ≤
      factorPrefactor C K α sStar * d.b ^ (18 * (P + 1)) * Real.exp (-spatialRate α * s) := by
  let rate := spatialRate α
  let W := (2 ^ 10 : ℝ) * partitionCount
  let G := 3 * testConst C
  let G' := (G + G ^ 2) * Real.exp (3 * rate * smallScale sStar)
  have hC := H.rules.positive.1
  have hb := H.rules.positive.2.1
  have hC₀ := zero_le_one.trans hC
  have hb₀ := zero_le_one.trans hb
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _)
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (testConst_nonneg hC₀)
  have hG' : 0 ≤ G' := mul_nonneg (add_nonneg hG (sq_nonneg _)) (Real.exp_nonneg _)
  have hDel := deletionPrefactor_nonneg hC hK
  have hRate : 0 < rate := div_pos hα (by norm_num)
  have hS : 0 ≤ rate * (s : ℝ) := mul_nonneg hRate.le (Nat.cast_nonneg _)
  by_cases hs : sStar ≤ s
  · refine (H.test_factorisation hs hE).trans ?_
    have hm : m ≤ 9 := by rcases H.admissible.2 with hm | hm <;> omega
    let a := (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    let J := shortJetBound C d.b P M s
    have hJ := zero_le_one.trans
      (one_le_shortJetBound (d := d) (P := P) (s := s) hC hb H.scalePos)
    let L := C * d.b ^ (P + 1) * a
    have hL : 0 ≤ L := mul_nonneg (mul_nonneg hC₀ (pow_nonneg hb₀ _)) (Nat.cast_nonneg _)
    have hcoef : 0 ≤ (2 ^ 18 : ℝ) * partitionCount ^ 2 * partitionCount * J ^ 10 :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))
        (Nat.cast_nonneg _)) (pow_nonneg hJ _)
    have ha := neighbourhood_card_rate (d := d) I hm (show s / 8 ≤ s by omega) H.scale hvol
    have hdec : 4 * rate * (s : ℝ) ≤ α * s := by
      unfold rate spatialRate
      nlinarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) s)]
    have h := deletionBound_rate (P := P) hC hb hRate hg hK ha hdec
    have hsmall : 9 + 2 * L ≤ 2 * (9 + L) := by linarith
    calc
      _ = (2 ^ 18 : ℝ) * partitionCount ^ 2 * partitionCount * J ^ 10 *
          (9 + 2 * L) * Real.exp (-α * s) := by unfold factorTermBound L J; ring
      _ ≤ (2 ^ 18 : ℝ) * partitionCount ^ 2 * partitionCount * J ^ 10 *
          (2 * (9 + L)) * Real.exp (-α * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hcoef) (Real.exp_nonneg _)
      _ = W * ((2 ^ 9 : ℝ) * partitionCount ^ 2 * J ^ 10 * (9 + L) *
          Real.exp (-α * s)) := by unfold W; ring
      _ ≤ W * (deletionPrefactor C K * d.b ^ (11 * (P + 1)) *
          Real.exp (-2 * rate * s)) := mul_le_mul_of_nonneg_left h hW
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact prefactor_mono (mul_nonneg hW hDel) (le_add_of_nonneg_right hG') hb
          (by omega) (by linarith)
  · let J₀ := G * d.b ^ (9 * (P + 1)) * Real.exp (rate * s)
    have hJ : 0 ≤ J₀ := mul_nonneg (mul_nonneg hG (pow_nonneg hb₀ _)) (Real.exp_nonneg _)
    have h₁ := short_bound_rate (E := E) (s := s) H.point H.scalePos hg H.admissible H.direction γ
    have h₂ := short_bound_rate (E := E) (s := s) (w := v ∘ A.orderEmbOfFin rfl)
      H.point H.scalePos hg (HistLog.admissible_sub H.admissible hA)
      (fun i => H.direction (A.orderEmbOfFin rfl i)) γ
    have h₃ := short_bound_rate (E := E) (s := s) (w := v ∘ D.orderEmbOfFin rfl)
      H.point H.scalePos hg (HistLog.admissible_sub H.admissible hD)
      (fun i => H.direction (D.orderEmbOfFin rfl i)) γ
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add h₁ (mul_le_mul h₂ h₃ (abs_nonneg _) hJ)).trans ?_
    have hScale : (s : ℝ) ≤ smallScale sStar := by
      exact_mod_cast (show s ≤ smallScale sStar by unfold smallScale; omega)
    have he (j : ℝ) (hj : j ≤ 2) :
        j * rate * s ≤ 3 * rate * smallScale sStar - rate * s := by
      nlinarith [mul_le_mul_of_nonneg_right hj hS, mul_le_mul_of_nonneg_left hScale hRate.le]
    let e := Real.exp (3 * rate * smallScale sStar - rate * s)
    have hJ₁ : J₀ ≤ G * d.b ^ (18 * (P + 1)) * e :=
      prefactor_mono hG le_rfl hb (by omega) (by simpa using he 1 (by norm_num))
    have hJ₂ : J₀ * J₀ ≤ G ^ 2 * d.b ^ (18 * (P + 1)) * e := by
      rw [← pow_two, mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul,
        show 9 * (P + 1) * 2 = 18 * (P + 1) by omega]
      exact prefactor_mono (sq_nonneg G) le_rfl hb le_rfl (by
        norm_num
        simpa [mul_assoc] using he 2 le_rfl)
    refine (add_le_add hJ₁ hJ₂).trans ?_
    rw [← add_mul, ← add_mul]
    have hh : (G + G ^ 2) * d.b ^ (18 * (P + 1)) * e =
        G' * d.b ^ (18 * (P + 1)) * Real.exp (-rate * s) := by
      unfold e G'
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring
    rw [hh]
    exact prefactor_mono hG' (le_add_of_nonneg_left (mul_nonneg hW hDel)) hb le_rfl le_rfl

end SigmaModel.HistoryJetLocalisation
