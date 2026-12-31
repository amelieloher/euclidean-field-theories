module

public import KPZ.Proofs.Sec09a.LongFlat.SquareVertices
import KPZ.Proofs.Sec09a.LongFlat.CappedList
import KPZ.Proofs.Sec09a.LongFlat.LatticeTest
import KPZ.Proofs.Sec09a.LongFlat.RegionalHeight
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The forecast list at one cut

The list and the probability of exceeding its cap, from
Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem squareIndex_mem_box {x : Plane} {R : ℝ} (hx : ‖x‖ ≤ R) :
    squareIndex 0 x ∈ latticeBox ⌊R + 1⌋ := by
  apply mem_latticeBox.2
  intro i
  have hxi : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hx
  have hzi : squareIndex 0 x i = ⌊x i⌋ := by simp [squareIndex]
  rw [hzi]
  apply Int.le_floor.2
  rw [Int.cast_abs]
  exact abs_le.2 ⟨by linarith only [(abs_le.1 hxi).1, Int.lt_floor_add_one (x i)],
    by linarith only [(abs_le.1 hxi).2, Int.floor_le (x i)]⟩

private theorem diskSquareCount {R : ℝ} (hR : 1 ≤ R) :
    ((latticeBox ⌊R + 1⌋).card : ℝ) ≤ 25 * R ^ 2 := by
  have hm : (0 : ℤ) ≤ ⌊R + 1⌋ := Int.floor_nonneg.2 (by linarith)
  have hlo : (0 : ℝ) ≤ 2 * (⌊R + 1⌋ : ℤ) + 1 := by exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
  rw [latticeBoxCard hm]
  calc
    (2 * (⌊R + 1⌋ : ℤ) + 1 : ℝ) ^ 2 ≤ (5 * R) ^ 2 := by
      exact pow_le_pow_left₀ hlo (by linarith [Int.floor_le (R + 1)]) 2
    _ = _ := by ring

/-- At one cut, a list of cardinality at most `N/b^4` catches all marked positions
inside the disk, except on a noise event of probability at most `100/b^3`. -/
theorem existsCappedSideList (hd : 0 < d) (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {N s t b : ℝ} (hN : 2 ≤ N) (hst : s + 2 ≤ t) (hb : 2 ≤ b) (right : Bool)
    (htail : P.real {ω | b / 32 <
      |twoEndedHeight η d v ξ 0 (t - s) 0 0 ω - meanHeight η d v P ξ (t - s)|} ≤ b ^ (-10 : ℝ)) :
    ∃ (K : Ω → Finset (Fin 2 → ℤ)) (Bad : Set Ω),
      IsRandomFinsetIn P (noiseSigma ξ (timeSlab s t)) K ∧
      (∀ ω, ((K ω).card : ℝ) ≤ N / b ^ 4) ∧ MeasurableSet Bad ∧
      P.real Bad ≤ 100 / b ^ 3 ∧
      ∀ᵐ ω ∂P, ∀ x : Plane, ‖x‖ ≤ b * Real.sqrt (N * b) →
        meanHeight η d v P ξ (t - s) + b / 32 + 1 < oneEndHeight η d v ξ s t right x ω →
        squareIndex 0 x ∈ K ω ∨ ω ∈ Bad := by
  classical
  let R := b * Real.sqrt (N * b)
  let S := latticeBox ⌊R + 1⌋
  let V := Fin 2 → Bool
  let M := meanHeight η d v P ξ (t - s) + b / 32
  let region (_ : Unit) := noiseSigma ξ (timeSlab s t)
  have hm : region () ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hg (z : Fin 2 → ℤ) (e : V) :
      ∃ g : Ω → ℝ, Measurable[region ()] g ∧
        oneEndHeight η d v ξ s t right (unitSquareVertex z e) =ᵐ[P] g := by
    cases right
    · obtain ⟨G, hm, he⟩ := heightSlabVersion (η := η) hd hv.le hξ hst (unitSquareVertex z e) 0
      refine ⟨G, hm, ?_⟩
      filter_upwards [he] with ω hω
      exact hω
    · obtain ⟨G, hm, he⟩ := heightSlabVersion (η := η) hd hv.le hξ hst 0 (unitSquareVertex z e)
      refine ⟨G, hm, ?_⟩
      filter_upwards [he] with ω hω
      exact hω
  choose g hgm hge using hg
  let B (z : Fin 2 → ℤ) := ⋃ e : V, {ω | M < g z e ω}
  have hBm (z : Fin 2 → ℤ) : MeasurableSet[region ()] (B z) :=
    MeasurableSet.iUnion fun e => measurableSet_lt measurable_const (hgm z e)
  let cap := N / b ^ 4
  let K := cappedList S B cap
  let Bad := {ω | cap < ((markedList S B ω).card : ℝ)}
  have hcap : 0 < cap := by dsimp only [cap]; positivity
  have hB (z : Fin 2 → ℤ) : P.real (B z) ≤ 4 * b ^ (-10 : ℝ) := by
    have hex (e : V) : P.real {ω | M < g z e ω} ≤ b ^ (-10 : ℝ) := by
      have hset : P.real {ω | M < g z e ω} =
          P.real {ω | M < oneEndHeight η d v ξ s t right (unitSquareVertex z e) ω} :=
        measureReal_congr ((hge z e).symm.mono fun ω hω => by simp only [mem_ofPred_eq, hω])
      rw [hset]
      have hcap' : P.real {ω | M < twoEndedHeight η d v ξ 0 (t - s) 0 0 ω} ≤ b ^ (-10 : ℝ) :=
        (measureReal_mono (fun ω hω => show b / 32 <
          |twoEndedHeight η d v ξ 0 (t - s) 0 0 ω - meanHeight η d v P ξ (t - s)| from
            (lt_abs.2 (Or.inl (by change M < _ at hω; dsimp only [M] at hω; linarith))))).trans htail
      suffices he :
          P.real {ω | M < oneEndHeight η d v ξ s t right (unitSquareVertex z e) ω} =
            P.real {ω | M < twoEndedHeight η d v ξ 0 (t - s) 0 0 ω} by rwa [he]
      have hf {a b : ℝ} (hab : a + 2 ≤ b) (x y : Plane) :
          Measurable (twoEndedHeight η d v ξ a b x y) :=
        (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise a b hab).2.1 x y
      have hf0 : Measurable (twoEndedHeight η d v ξ 0 (t - s) 0 0) := hf (by linarith) 0 0
      cases right
      · simp only [oneEndHeight, Bool.false_eq_true, ↓reduceIte]
        change P.real ((twoEndedHeight η d v ξ s t (unitSquareVertex z e) 0) ⁻¹' Ioi M) =
          P.real ((twoEndedHeight η d v ξ 0 (t - s) 0 0) ⁻¹' Ioi M)
        rw [← map_measureReal_apply (hf hst _ _) measurableSet_Ioi,
          heightLawByDuration (η := η) hd hv.le hξ.toIsWhiteNoise hst,
          map_measureReal_apply hf0 measurableSet_Ioi]
      · simp only [oneEndHeight, ↓reduceIte]
        change P.real ((twoEndedHeight η d v ξ s t 0 (unitSquareVertex z e)) ⁻¹' Ioi M) =
          P.real ((twoEndedHeight η d v ξ 0 (t - s) 0 0) ⁻¹' Ioi M)
        rw [← map_measureReal_apply (hf hst _ _) measurableSet_Ioi,
          heightLawByDuration (η := η) hd hv.le hξ.toIsWhiteNoise hst,
          map_measureReal_apply hf0 measurableSet_Ioi]
    calc
      _ ≤ ∑ e : V, P.real {ω | M < g z e ω} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : V, b ^ (-10 : ℝ) := Finset.sum_le_sum fun e _ => hex e
      _ = _ := by simp [V]
  have hR : 1 ≤ R := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
  have hS : (S.card : ℝ) ≤ 25 * N * b ^ 3 := by
    refine (diskSquareCount hR).trans_eq ?_
    dsimp only [R]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N * b)]
    ring
  have hBad : P.real Bad ≤ 100 / b ^ 3 := by
    have hu := cappedListException (P := P) S B hcap.le (fun z _ => hm _ (hBm z))
    have hu' : cap * P.real Bad ≤ 25 * N * b ^ 3 * (4 * b ^ (-10 : ℝ)) := by
      apply hu.trans
      calc
        _ ≤ ∑ _ ∈ S, 4 * b ^ (-10 : ℝ) := Finset.sum_le_sum fun z _ => hB z
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hS (by positivity)
    have hpos : 0 < b := by linarith
    have hpow : b ^ (-10 : ℝ) = (b ^ (10 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hpos.le, Real.rpow_ofNat]
    have heq : 25 * N * b ^ 3 * (4 * b ^ (-10 : ℝ)) = (100 / b ^ 3) * cap := by
      rw [hpow]
      dsimp only [cap]
      field_simp
      ring
    exact le_of_mul_le_mul_right (by rw [mul_comm]; exact hu'.trans_eq heq) hcap
  have hBadM : MeasurableSet Bad := by
    have hmarked : Measurable (markedList S B) := measurable_markedList S B mΩ (fun z => hm _ (hBm z))
    have hcard : Measurable (fun L : Finset (Fin 2 → ℤ) => (L.card : ℝ)) := measurable_of_countable _
    exact measurableSet_lt measurable_const (hcard.comp hmarked)
  refine ⟨K, Bad, cappedListRegional S B cap (region ()) hBm,
    fun ω => cappedListCard S B hcap.le ω, hBadM, hBad, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ z e, oneEndHeight η d v ξ s t right (unitSquareVertex z e) ω = g z e ω :=
    ae_all_iff.2 fun z => ae_all_iff.2 fun e => hge z e
  filter_upwards [hae] with ω hω x hx hx'
  by_cases hbω : ω ∈ Bad
  · exact Or.inr hbω
  · let z := squareIndex 0 x
    have hz : z ∈ S := squareIndex_mem_box hx
    obtain ⟨e, he⟩ := oneEndHeightLeVertex (η := η) hd hv.le hξ.toIsWhiteNoise hst right x ω
    have hbz : ω ∈ B z := mem_iUnion.2 ⟨e, by
      change M < g z e ω
      rw [← hω z e]
      dsimp only [M]
      linarith only [hx', he]⟩
    exact Or.inl (mem_cappedList S B hz hbz (le_of_not_gt hbω))

end KPZ.LongFlat
