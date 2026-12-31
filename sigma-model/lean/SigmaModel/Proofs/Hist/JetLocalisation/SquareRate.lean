module

public import SigmaModel.Proofs.Hist.JetLocalisation.Quantitative

/-! Absorb the fourth-moment and long-coverage terms at one rate, P2:L2252–2272. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryJetInsertion HistoryInsertionSmallness
open scoped ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ p U c Btail K : ℝ} {P sStar s : ℕ}
  {I : Fin m → X ⊕ Y} {w : Fin m → Amb n} {E : Set d.Word}

noncomputable section

@[expose] def fourthPrefactor (C U : ℝ) : ℝ := (6 * testConst C) ^ 4 * (1 + 9 * U)

@[expose] def squarePrefactor (C U K Btail α : ℝ) (sStar : ℕ) : ℝ :=
  (insertionPrefactor C + deletionPrefactor C K) ^ 2 + K * Btail + fourthPrefactor C U +
    (1 + fourthPrefactor C U) * Real.exp (2 * spatialRate α * smallScale sStar)

private theorem fourthPrefactor_eq (C U b : ℝ) (P : ℕ) :
    (6 * (testConst C * b ^ (9 * (P + 1)))) ^ 4 * (1 + 9 * U) =
      fourthPrefactor C U * b ^ (36 * (P + 1)) := by
  unfold fourthPrefactor
  rw [← mul_assoc, mul_pow, ← pow_mul, show 9 * (P + 1) * 4 = 36 * (P + 1) by omega]
  ring

private theorem square_exponential (b : ℝ) (j : ℕ) (A z : ℝ) :
    (A * b ^ j * Real.exp z) ^ 2 = A ^ 2 * b ^ (2 * j) * Real.exp (2 * z) := by
  rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul, Nat.mul_comm j 2]
  norm_num

theorem short_integral_rate (S : Setup d) (D : UniformInputs d C P c₀ cPath α sStar M₀ β₀
      p U c Btail)
    (hr : S.r₀ ∈ d.chart) (hM : 0 < M) (hsize : SizeBound d M)
    (hE : MeasurableSet E) (hI : admissibleJet I) (hw : ∀ i, ‖w i‖ ≤ 1) (hs : 1 ≤ s)
    (hf : Measurable (insertionTest d E Set.univ S.r₀ I w))
    (hf' : Measurable (shortInsertionTest d E S.r₀ M s I w))
    (hα : 0 < α) (hg : jetGrowth C / M ≤ spatialRate α)
    (hreserve : 16 * spatialRate α ≤ (c₀ / 32) * d.b / M)
    (htail : 16 * spatialRate α ≤ (c / 8) * d.b / M)
    (hp1 : 1 ≤ p) (hpΛ : 1458 * Real.log (HistoryInsertionSmallness.growth C ^ 2) ≤ p)
    (hU : 0 ≤ U) (hBt : 0 ≤ Btail)
    (hK : 0 ≤ K) (hvol : ∀ s : ℕ, 1 ≤ s →
      9 * (2 * (s : ℝ) + 1) ^ 2 ≤ K * Real.exp (spatialRate α * s)) :
    (∫ γ, |insertionTest d E Set.univ S.r₀ I w γ -
      shortInsertionTest d E S.r₀ M s I w γ| ^ 2 ∂d.π E S.r₀) ≤
    squarePrefactor C U K Btail α sStar * d.b ^ (36 * (P + 1)) *
      Real.exp (-2 * spatialRate α * s) := by
  have := D.probability E hE S.r₀ hr
  let H := D.point S.r₀ hr
  let v := spatialRate α
  let Z := fourthPrefactor C U
  let W := insertionPrefactor C + deletionPrefactor C K
  have hv : 0 < v := div_pos hα (by norm_num)
  have hC := H.rules.positive.1
  have hb := H.rules.positive.2.1
  have hT := testConst_nonneg (zero_le_one.trans hC)
  have hW : 0 ≤ W := add_nonneg (insertionPrefactor_nonneg hC) (deletionPrefactor_nonneg hC hK)
  have hZ : 0 ≤ Z := by unfold Z fourthPrefactor; positivity
  have hvS : 0 ≤ v * (s : ℝ) := mul_nonneg hv.le (Nat.cast_nonneg _)
  let X := (1 + Z) * Real.exp (2 * v * smallScale sStar)
  have hX : 0 ≤ X := mul_nonneg (add_nonneg zero_le_one hZ) (Real.exp_nonneg _)
  have hsum : 0 ≤ W ^ 2 + K * Btail + Z :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hK hBt)) hZ
  by_cases hlarge : smallScale sStar ≤ s
  · have hss : 2 ≤ s := by unfold smallScale at hlarge; omega
    have hrad : sStar ≤ s / 2 := by unfold smallScale at hlarge; omega
    have hs2 : (s : ℝ) ≤ 3 * (s / 2 : ℕ) := by
      exact_mod_cast (show s ≤ 3 * (s / 2) by omega)
    have hdec : 4 * v * (s : ℝ) ≤ α * (s / 2 : ℕ) := by
      unfold v spatialRate
      nlinarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) (s / 2 : ℕ)),
        mul_le_mul_of_nonneg_left hs2 hα.le]
    let A := Compact.neighbourhood (jetSites d I Finset.univ) s
    let a := (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    let L := Real.exp (2 * v * s)
    let V := Btail * Real.exp (-16 * v * s)
    have hV : 0 ≤ V := mul_nonneg hBt (Real.exp_nonneg _)
    have hbad (x : Site R R) : d.π E S.r₀ (hasLongAt d M s x) ≤ ENNReal.ofReal V := by
      refine (D.tail E hE S.r₀ hr M hM s x).trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ hBt
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg (α := ℝ) s)
      convert neg_le_neg ht using 1 <;> (try dsimp only [v]) <;> ring
    have hraw := short_test_error_integral S H hsize hM hrad hE hI hw D.siteSum
      (D.active E hE S.r₀ hr) hf hf' hp1 hU hV hpΛ (D.moment E hE S.r₀ hr)
      hbad L (Real.exp_pos _)
    have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
    have ha := neighbourhood_card_rate I hm (show s / 8 ≤ s by omega) hs hvol (d := d)
    have hA := neighbourhood_card_rate I hm (le_refl s) hs hvol (d := d)
    let G := longInsertionBound C c₀ d.b P M s + deletionBound C α d.b P M s a
    have hG : 0 ≤ G := by
      have hD := zero_le_one.trans (one_le_shortJetBound (d := d) (P := P) (s := s) hC hb hM)
      have hc := zero_le_one.trans hC
      have hb₀ := zero_le_one.trans hb
      have hc' := chainConst_nonneg hc
      dsimp only [G, longInsertionBound, deletionBound]
      have hbase : 0 ≤ (chainConst C + C + 1) * d.b ^ (P + 1) :=
        mul_nonneg (by linarith) (pow_nonneg hb₀ _)
      have hcoeff : 0 ≤ (2 ^ 9 : ℝ) * partitionCount ^ 2 :=
        mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)
      exact add_nonneg
        (mul_nonneg (mul_nonneg hcoeff (pow_nonneg hbase _))
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
        (mul_nonneg (mul_nonneg (mul_nonneg hcoeff (pow_nonneg hD _)) (by positivity))
          (Real.exp_nonneg _))
    have h₁ : G ≤ W * d.b ^ (11 * (P + 1)) * Real.exp (-2 * v * s) := by
      have hi := longInsertionBound_rate hC hb hM hv hg hreserve (P := P) (s := s)
      have hd := deletionBound_rate hC hb hv hg hK ha hdec (P := P)
      refine (add_le_add (hi.trans (prefactor_mono (insertionPrefactor_nonneg hC)
        le_rfl hb (show 9 * (P + 1) ≤ 11 * (P + 1) by omega) le_rfl)) hd).trans_eq ?_
      unfold W
      ring
    have h₂ : L ^ 2 * (A.card : ℝ) * V ≤ K * Btail * d.b ^ (36 * (P + 1)) *
        Real.exp (-2 * v * s) := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (sq_nonneg L)) hV).trans ?_
      have he : L ^ 2 * (K * Real.exp (v * s)) * V = K * Btail * Real.exp (-11 * v * s) := by
        rw [show L ^ 2 = Real.exp (4 * v * s) by
          unfold L; rw [← Real.exp_nat_mul]; norm_num; ring]
        unfold V
        rw [show -11 * v * (s : ℝ) = (4 * v * s + v * s) + (-16 * v * s) by ring,
          Real.exp_add, Real.exp_add]
        ring
      rw [he]
      simpa only [pow_zero, mul_one] using
        (prefactor_mono (mul_nonneg hK hBt) le_rfl hb (Nat.zero_le (36 * (P + 1)))
          (show -11 * v * (s : ℝ) ≤ -2 * v * s by linarith))
    have h₃ : Z * d.b ^ (36 * (P + 1)) / L ^ 2 ≤
        Z * d.b ^ (36 * (P + 1)) * Real.exp (-2 * v * s) := by
      have he : (L ^ 2)⁻¹ = Real.exp (-(4 * v * s)) := by
        unfold L
        rw [← Real.exp_nat_mul, Real.exp_neg]
        congr 2
        norm_num
        ring
      rw [div_eq_mul_inv, he]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (mul_nonneg hZ (pow_nonneg (zero_le_one.trans hb) _))
    have h₁' := pow_le_pow_left₀ hG h₁ 2
    rw [square_exponential] at h₁'
    have hG' := h₁'.trans (prefactor_mono (sq_nonneg W) le_rfl hb
      (show 2 * (11 * (P + 1)) ≤ 36 * (P + 1) by omega)
      (show 2 * (-2 * v * (s : ℝ)) ≤ -2 * v * s by linarith))
    dsimp only at hraw
    rw [fourthPrefactor_eq] at hraw
    refine hraw.trans ((add_le_add (add_le_add hG' h₂) h₃).trans ?_)
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
    exact prefactor_mono hsum (le_add_of_nonneg_right hX) hb le_rfl le_rfl
  · have hs' : (s : ℝ) ≤ smallScale sStar := by exact_mod_cast (le_of_not_ge hlarge)
    have hraw := short_test_error_integral_small H hI hw (D.active E hE S.r₀ hr) hf hf'
      hp1 hU hpΛ (D.moment E hE S.r₀ hr)
    rw [fourthPrefactor_eq] at hraw
    refine hraw.trans ?_
    have he : 1 ≤ d.b ^ (36 * (P + 1)) := one_le_pow₀ hb
    calc
      _ ≤ (1 + Z) * d.b ^ (36 * (P + 1)) := by rw [add_mul, one_mul]; gcongr
      _ = (1 + Z) * d.b ^ (36 * (P + 1)) * Real.exp 0 := by simp
      _ ≤ (1 + Z) * d.b ^ (36 * (P + 1)) *
          Real.exp (2 * v * smallScale sStar - 2 * v * s) :=
        prefactor_mono (add_nonneg zero_le_one hZ) le_rfl hb le_rfl
          (by linarith [mul_le_mul_of_nonneg_left hs' hv.le])
      _ = X * d.b ^ (36 * (P + 1)) * Real.exp (-2 * v * s) := by
        unfold X
        rw [sub_eq_add_neg, Real.exp_add, neg_mul, neg_mul]
        ring
      _ ≤ _ := prefactor_mono hX (le_add_of_nonneg_left hsum) hb le_rfl le_rfl

end
end SigmaModel.HistoryJetLocalisation


