module

public import SigmaModel.Proofs.Drift.HighPrediction.TermBounds

/-!
# Prediction estimate for `DriftHighPrediction`

L2360–L2373. One term contributes to the diagonal. The other terms
are controlled by the lower-arity entries of the Ward identity.
-/

public section

namespace SigmaModel.DriftHighPrediction

noncomputable section

def diagonalConstant (h a C : ℝ) (k : ℕ) :=
  C ^ (k + 1) * latticeExpSum (a / 2) * latticeExpSum (h / 12) ^ k

def lowerConstant (h a C L W : ℝ) (k : ℕ) :=
  (Fintype.card (Finset (Fin k)) : ℝ) * C ^ (k + 1) * W *
    (L ^ 2 * latticeExpSum (a / 2)) * latticeExpSum (h / 12) ^ (k - 1)

theorem diagonalConstant_pos {h a C : ℝ} (hh : 0 < h) (ha : 0 < a) (hC : 0 < C) (k : ℕ) :
    0 < diagonalConstant h a C k := by
  have h₁ := latticeExpSum_pos (half_pos ha)
  have h₂ := latticeExpSum_pos (show 0 < h / 12 by positivity)
  unfold diagonalConstant
  positivity

theorem lowerConstant_nonneg {h a C L W : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hC : 0 < C) (hW : 0 ≤ W) (k : ℕ) : 0 ≤ lowerConstant h a C L W k := by
  have h₁ := latticeExpSum_pos (half_pos ha)
  have h₂ := latticeExpSum_pos (show 0 < h / 12 by positivity)
  unfold lowerConstant
  positivity

private theorem scale_power {L : ℝ} (hL : L ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (L ^ k)⁻¹ * L ^ 2 = (L ^ (k - 2))⁻¹ := by
  have hp : L ^ k = L ^ (k - 2) * L ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hp, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hL), mul_one]

theorem prediction_summable_unit {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (P : Periods X) (Q : Periods Y)
    (hP : P.IsCoarse (ordinaryGrid φ L) Q) {p : X → Y → ℝ} {h a C : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hC : 0 < C)
    (hr : RowEstimate P.dist Q.dist (P.blockOf (ordinaryGrid φ L) Q) p h a C L)
    {k : ℕ} (hk : k ≤ 6) (I : Fin (k + 1) → Y)
    {N : ℝ} (hN : 0 ≤ N) (t : (Fin (k + 1) → X) → ℝ)
    (ht : ∀ J, |t J| ≤ N * Real.exp (-h * tupleDiameter P.dist J)) :
    Summable (fun J => (∏ i, p (J i) (I i)) * t J) := by
  have hs (S : Finset (Fin k)) : Summable (fun J => expandedWeight p I S J * t J) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using
      (expanded_top_bound hL P Q hP hh ha hC hr hk I S hN t ht).1)
  simp_rw [prediction_product_expansion, Finset.sum_mul]
  exact summable_sum (s := Finset.univ) fun S _ => hs S

private theorem sum_one_distinguished {ι : Type} [Fintype ι] [DecidableEq ι]
    (o : ι) (f : ι → ℝ) {A B : ℝ} (hA : f o ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i, i ≠ o → f i ≤ B) :
    (∑ i, f i) ≤ A + (Fintype.card ι : ℝ) * B := by
  have h (i : ι) : f i ≤ (if i = o then A else 0) + B := by
    by_cases hi : i = o
    · simpa [hi] using hA.trans (le_add_of_nonneg_right hB)
    · simpa [hi] using hf i hi
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const]
    simp)

theorem unit_prediction_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (P : Periods X) (Q : Periods Y)
    (hP : P.IsCoarse (ordinaryGrid φ L) Q) {p : X → Y → ℝ} {h a C : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hC : 0 < C)
    (hr : RowEstimate P.dist Q.dist (P.blockOf (ordinaryGrid φ L) Q) p h a C L)
    {d n : ℕ} (hn : n = 2 ∨ n = 4) (T : DriftTensors d X)
    (hW : HasDriftWardAt T (n + 1))
    (hS : ∀ J w (σ : Equiv.Perm (Fin (n + 2))),
      T.entry (n + 2) (J ∘ σ) (w ∘ σ) = T.entry (n + 2) J w)
    {N R W : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (hW₀ : 0 ≤ W)
    (ht : ∀ J w, (∀ i, ‖w i‖ ≤ 1) →
      |T.entry (n + 2) J w| ≤ N * Real.exp (-h * tupleDiameter P.dist J))
    (hl : ∀ (J : Fin (n + 1) → X) (u : Fin (n + 1) → Amb d) (w : Amb d),
      (∀ i, ‖u i‖ ≤ 1) → ‖w‖ ≤ 1 →
      |driftWardRemainder T J u w| ≤ (W * R) * Real.exp (-h * tupleDiameter P.dist J))
    (I : Fin (n + 2) → Y) (w : Fin (n + 2) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    |driftTensorPrediction p (T.entry (n + 2)) I w| ≤
      (diagonalConstant h a C (n + 1) / (L : ℝ) ^ (n - 1) * N +
        lowerConstant h a C L W (n + 1) * R) * Real.exp (-(a / 4) * tupleDiameter Q.dist I) := by
  let f (S : Finset (Fin (n + 1))) J := expandedWeight p I S J * T.entry (n + 2) J w
  have htop (S : Finset (Fin (n + 1))) :=
    expanded_top_bound hL P Q hP hh ha hC hr (show n + 1 ≤ 6 by rcases hn <;> omega)
      I S hN (fun J => T.entry (n + 2) J w) (fun J => ht J w hw)
  have hs (S : Finset (Fin (n + 1))) : Summable (f S) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using (htop S).1)
  let D := Real.exp (-(a / 4) * tupleDiameter Q.dist I)
  let A := diagonalConstant h a C (n + 1) / (L : ℝ) ^ (n - 1) * N
  let B := C ^ (n + 2) * (W * R) * ((L : ℝ) ^ 2 * latticeExpSum (a / 2)) *
    latticeExpSum (h / 12) ^ n
  have hdiag : |∑' J, f Finset.univ J| ≤ A * D := by
    refine (htop Finset.univ).2.trans_eq ?_
    rw [differenceFactor_univ]
    have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hpow := scale_power hL' (show 2 ≤ n + 1 by rcases hn <;> omega)
    have hp : n + 1 - 2 = n - 1 := by omega
    rw [hp] at hpow
    dsimp only [A, D, diagonalConstant]
    simp only [div_eq_mul_inv]
    rw [← hpow]
    ring
  have hlower (S : Finset (Fin (n + 1))) (hSu : S ≠ Finset.univ) : |∑' J, f S J| ≤ B * D := by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra! he
      exact hSu (Finset.eq_univ_of_forall he)
    rw [show (∑' J, f S J) =
      ∑' J, expandedWeight p I S (reinsertSlot j (J j) J) *
        (-driftWardRemainder T J (Fin.tail (w ∘ bringSlotFirst j)) (w j.succ))
        from ward_sum_slot p I S j hj T hW hS w (hs S)]
    exact expanded_ward_bound hL P Q hP hh ha hC hr (show n + 1 ≤ 6 by rcases hn <;> omega)
      I S j (mul_nonneg hW₀ hR) _ (fun J => by
        rw [abs_neg]
        exact hl J _ _ (fun i => hw _) (hw j.succ))
  have hB : 0 ≤ B * D := by
    have h₁ := latticeExpSum_pos (half_pos ha)
    have h₂ := latticeExpSum_pos (show 0 < h / 12 by positivity)
    dsimp only [B, D]
    positivity
  unfold driftTensorPrediction
  simp_rw [prediction_product_expansion, Finset.sum_mul]
  change |∑' J, ∑ S, f S J| ≤ _
  rw [Summable.tsum_finsetSum (fun S _ => hs S)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_one_distinguished
    Finset.univ (fun S => |∑' J, f S J|) hdiag hB hlower).trans_eq ?_)
  dsimp only [A, B, D, lowerConstant]
  rw [Nat.add_sub_cancel]
  ring

end

end SigmaModel.DriftHighPrediction
