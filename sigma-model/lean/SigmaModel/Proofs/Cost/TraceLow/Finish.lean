module

public import SigmaModel.Proofs.Cost.TraceLow.PathInput
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import SigmaModel.Proofs.Cost.TraceLow.HistorySetup

/-! Assemble the path and strip moment estimates at a fixed cutoff, L5115–L5134. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open FormCalc

/-- Moment bounds supplied by the two successive-projection estimates. -/
structure PathEstimates {n J ℓ k : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (b B : ℕ → ℝ) (β r m Cl Cr : ℝ)
    (S : Finset (Site (t 0) (t 0))) : Prop where
  length : eLpNorm (fun ω : (rectChain t t).LocHistory J n =>
      (∑ q ∈ planes n, ∑ x ∈ S,
        ‖Matrix.toEuclideanLin
          (costPathFinal (fun l => costAncestorSpin g ω l x) B k (planeGen q.1 q.2))
          (ω 0 x : Amb n)‖ ^ 2) /
        (((n : ℝ) - 1) * (ℓ : ℝ) ^ 2 * (B k / β)) -
          (S.card : ℝ) / (ℓ : ℝ) ^ 2)
      (ENNReal.ofReal m) ((rectChain t t).locHistoryLaw g b β J) ≤
        ENNReal.ofReal (Cl * B k ^ (-(1 / 3 : ℝ)))
  loss : ∀ q ∈ planes n, slowNorm β r (square 0 ℓ) (2 * m)
    (hatArray (rectChain t t) g b (discarded (J := J) t g B k S q))
    (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (Cr * (ℓ : ℝ) * Real.sqrt (B k / β) * B k ^ (-(1 / 3 : ℝ)))

/-- Combine the path estimates and the conditional subdivision moments in the
normalization required by the interior comparison. -/
theorem data_of_path {n J ℓ k : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (hn : 3 ≤ n) (g : ℕ → StepGrid) (b B : ℕ → ℝ)
    {β r h m Cl Cr C e : ℝ} (hβ : 0 < β) (hB : 0 < B k)
    (hC : 0 ≤ C) (hCl : Cl ≤ C) (hCr : Cr ≤ C) (he : B k ^ (-(1 / 3 : ℝ)) ≤ e)
    (S : Finset (Site (t 0) (t 0))) (hS : S ⊆ square 0 ℓ)
    (path : PathEstimates (n := n) (J := J) (ℓ := ℓ) (k := k) t g b B β r m Cl Cr S)
    (hInside : eLpNorm (tracePart (n := n) β r (square 0 ℓ) S)
      (ENNReal.ofReal m) (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (C * ((ℓ : ℝ) ^ 2 * ((n : ℝ) - 1) * (B k / β))))
    (hStrip : eLpNorm (tracePart (n := n) β h (square 0 ℓ) (square 0 ℓ \ S))
      (ENNReal.ofReal m) (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (C * ((ℓ : ℝ) ^ 2 * ((n : ℝ) - 1) * (B k / β)) * e ^ 2)) :
    InteriorData (n := n) t g b β h r m ((ℓ : ℝ) ^ 2 * ((n : ℝ) - 1) * (B k / β)) e C
      (square 0 ℓ) S ((S.card : ℝ) / (ℓ : ℝ) ^ 2)
      (retained (n := n) (J := J) t g B k S) (discarded (n := n) (J := J) t g B k S) := by
  refine ⟨retained_continuous t g B k S, discarded_continuous t g B k S,
    fun q _ => path_split t g B k S q, ?_, ?_, hInside, hStrip⟩
  · simp_rw [retained_length t g B k S (square 0 ℓ) hS,
      mul_comm ((ℓ : ℝ) ^ 2) ((n : ℝ) - 1)]
    exact path.length.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hCl he (Real.rpow_nonneg hB.le _) hC))
  · intro q hq
    refine (path.loss q hq).trans (ENNReal.ofReal_le_ofReal ?_)
    have hd : 1 ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hroot := trace_length_scale_le (Nat.cast_nonneg ℓ) (div_nonneg hB.le hβ.le) hd
    simpa only [mul_assoc] using (mul_le_mul (mul_le_mul hCr hroot
      (mul_nonneg (Nat.cast_nonneg ℓ) (Real.sqrt_nonneg _)) hC) he
      (Real.rpow_nonneg hB.le _) (by positivity))

/-- The two subdivision estimates, divided by the parent area and the tangent
dimension as in L5117. -/
theorem subdivision_data (hSub : CostSub.Stmt) (bounds : TraceRatioBounds.Stmt)
    {n R L j k : ℕ} [NeZero R] (hn : 3 ≤ n) (hL : 2 ≤ L) (hR : 3 ≤ R)
    (hk : k < j) (hd : L ^ j ∣ R)
    {β r h m p p₀ C e : ℝ} (hβ : 0 < β) (hrh : r ≤ h)
    (hm : 1 ≤ m) (hmp : m ≤ p) (hC : 24 ≤ C)
    (B : ℕ → ℝ) (hB : 0 < B k) (past : IsCostPast n L β p₀ p B j)
    (hrchild : (L : ℝ) ^ k * B k ^ (-p₀) ≤ r)
    (S : Finset (Site R R)) (hS : S ⊆ square 0 (L ^ j))
    (hSat : ∀ x ∈ S, costCellOf 0 (L ^ k) x ⊆ S)
    (hStripSat : ∀ x ∈ square 0 (L ^ j) \ S,
      costCellOf 0 (L ^ k) x ⊆ square 0 (L ^ j) \ S)
    (hStrip : ((square 0 (L ^ j) \ S).card : ℝ) ≤ 12 * ((L ^ j : ℕ) : ℝ) ^ 2 * e ^ 2) :
    let Q := square (0 : Site R R) (L ^ j)
    let d := ((L ^ j : ℕ) : ℝ) ^ 2 * ((n : ℝ) - 1) * (B k / β)
    eLpNorm (tracePart (n := n) β r Q S) (ENNReal.ofReal m) (torusLaw β R R n) ≤
      ENNReal.ofReal (C * d) ∧
    eLpNorm (tracePart (n := n) β h Q (Q \ S)) (ENNReal.ofReal m) (torusLaw β R R n) ≤
      ENNReal.ofReal (C * d * e ^ 2) := by
  dsimp only
  let Q := square (0 : Site R R) (L ^ j)
  have hd' : L ^ k ∣ R := (pow_dvd_pow L hk.le).trans hd
  have hℓ : 0 < L ^ j := pow_pos (by omega) _
  have hℓR : L ^ j ≤ R := Nat.le_of_dvd (NeZero.pos R) hd
  have : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega) β R R
  have hchild (a : Site R R) :
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ k * B k ^ (-p₀)) a (L ^ k))
      (ENNReal.ofReal m) (torusLaw β R R n) ≤ ENNReal.ofReal (2 * (B k / β)) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hmp)).trans
      ((past k hk).2 R hR hd' a)
  have hchildPos : 0 < (L : ℝ) ^ k * B k ^ (-p₀) := by positivity
  have hd0 : 0 ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard := Finset.card_le_card hS
  rw [(SquareGeometry.proof R (L ^ j) 0 hℓR).1] at hcard
  have hcard' : (S.card : ℝ) ≤ ((L ^ j : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard
  have hI := saturated_moment hSub bounds hn hL hR hd' hβ hchildPos hrchild hm
    (by positivity) Q S hS hSat hchild
  have hS' := saturated_moment hSub bounds hn hL hR hd' hβ hchildPos
    (hrchild.trans hrh) hm (by positivity) Q (Q \ S) Finset.sdiff_subset hStripSat hchild
  exact ⟨hI.trans (ENNReal.ofReal_le_ofReal (trace_area_bound hd0 (div_nonneg hB.le hβ.le)
    (sq_nonneg _) hcard' (by linarith))), hS'.trans (ENNReal.ofReal_le_ofReal
      (trace_strip_bound hd0 (div_nonneg hB.le hβ.le) (sq_nonneg _) hStrip hC))⟩

end SigmaModel.CostTraceLow
