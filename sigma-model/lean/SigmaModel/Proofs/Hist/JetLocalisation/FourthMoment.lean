module

public import SigmaModel.Proofs.Hist.JetLocalisation.Bounds
import all SigmaModel.Proofs.Hist.Insertion.Smallness

/-! A fourth moment for the short-test error on the exceptional event, P2:L2252–2257. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory Filter HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {E : Set d.Word}

omit [DecidableEq X] [DecidableEq Y] in
theorem jetLoad_short_le (γ : d.Collection) :
    jetLoad I (shortCollection d E r M s I γ) ≤ jetLoad I γ := by
  unfold jetLoad
  refine Finset.sum_le_sum fun x _ => ?_
  unfold HistoryInsertionSmallness.load
  refine Finset.sum_le_sum fun j _ => ?_
  classical
  simp only [shortCollection]
  cases h : γ j
  · rfl
  · dsimp only
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _

private theorem abs_test_le_load
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) {γ : d.Collection}
    (ha : d.active E r γ) (L : Set d.Word) :
    |insertionTest d E L r I v γ| ≤
      3 * (testConst C * d.b ^ (9 * (P + 1))) *
        HistoryInsertionSmallness.growth C ^ (81 * jetLoad I γ) := by
  classical
  have hC := hp.rules.positive.1
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have htest := testConst_nonneg (zero_le_one.trans hC)
  have hg := zero_le_one.trans (one_le_growth hC)
  have he : Real.exp (-α * d.b) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hp.rate hb)
  refine (test_le hp hI hv ha).trans ?_
  have h3 : β₀ + Real.exp (-α * d.b) + (if Meets I γ then 1 else 0) ≤ 3 := by
    split_ifs <;> linarith [hp.small]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)

theorem insertionTest_error_fourthMoment
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) [IsProbabilityMeasure (d.π E r)]
    (hact : ∀ᵐ γ ∂d.π E r, d.active E r γ)
    (hf : Measurable (insertionTest d E Set.univ r I v))
    (hf' : Measurable (shortInsertionTest d E r M s I v))
    {p U : ℝ} (hp1 : 1 ≤ p) (hU : 0 ≤ U)
    (hpΛ : 1458 * Real.log (HistoryInsertionSmallness.growth C ^ 2) ≤ p)
    (hmom : ∀ x, d.moment E r x p ≤ U) :
    let f := fun γ => insertionTest d E Set.univ r I v γ - shortInsertionTest d E r M s I v γ
    Integrable (fun γ => f γ ^ 4) (d.π E r) ∧
    (∫ γ, f γ ^ 4 ∂d.π E r) ≤
      (6 * (testConst C * d.b ^ (9 * (P + 1)))) ^ 4 * (1 + 9 * U) := by
  classical
  dsimp only
  let f := fun γ => insertionTest d E Set.univ r I v γ - shortInsertionTest d E r M s I v γ
  let A := 6 * (testConst C * d.b ^ (9 * (P + 1)))
  let G := HistoryInsertionSmallness.growth C
  have hG : 1 ≤ G := one_le_growth hp.rules.positive.1
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hT := testConst_nonneg (zero_le_one.trans hp.rules.positive.1)
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpt : ∀ᵐ γ ∂d.π E r, f γ ^ 4 ≤
      A ^ 4 * (1 + ∑ x ∈ jetBlocks d I, momentFn p x γ) := by
    filter_upwards [hact] with γ ha
    have h0 := abs_test_le_load hp hI hv ha Set.univ
    have h1 := abs_test_le_load hp hI hv (active_shortCollection E M s I hp.base ha.2.1)
      (shortHistory d M s)
    have hpow := pow_le_pow_right₀ hG (Nat.mul_le_mul_left 81
      (jetLoad_short_le (d := d) (E := E) (r := r) (M := M) (s := s) (I := I) γ))
    have h2 : |f γ| ≤ A * G ^ (81 * jetLoad I γ) := by
      refine (abs_sub _ _).trans ((add_le_add h0 (h1.trans
        (mul_le_mul_of_nonneg_left hpow (by positivity)))).trans_eq ?_)
      dsimp [A, G]
      ring
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 4
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul,
      mul_pow, ← pow_mul] at h3
    have hmom := growth_le_moments hp.rules.locality
      (one_le_pow₀ (n := 2) hG) hp1 hpΛ (I := I) hm hI.1 ha.2.1
    change f γ ^ 4 ≤ A ^ 4 * G ^ (81 * jetLoad I γ * 4) at h3
    rw [← pow_mul] at hmom
    have hg : 81 * jetLoad I γ * 4 = 2 * (162 * jetLoad I γ) := by omega
    rw [hg] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hmom (pow_nonneg hA _))
  have hmean (x : Site R R) := momentFn_integrable (zero_le_one.trans hp1) x (d.π E r)
  have hint : Integrable (fun γ => A ^ 4 * (1 + ∑ x ∈ jetBlocks d I, momentFn p x γ))
      (d.π E r) :=
    ((integrable_const _).add (integrable_finsetSum _ fun x _ => hmean x)).const_mul _
  refine ⟨hint.mono' ((hf.sub hf').pow_const 4).aestronglyMeasurable
    (hpt.mono fun _ h => by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]), ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hint hpt).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _)
    (integrable_finsetSum _ fun x _ => hmean x), integral_const,
    integral_finsetSum _ (fun x _ => hmean x)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA _)
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _ ∈ jetBlocks d I, U := Finset.sum_le_sum fun x _ => hmom x
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_jetBlocks_le I).trans hm) hU

end SigmaModel.HistoryJetLocalisation


