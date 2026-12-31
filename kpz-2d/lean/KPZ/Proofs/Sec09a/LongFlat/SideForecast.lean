module

public import KPZ.Proofs.Sec09a.LongFlat.SideLists
public import KPZ.Statements.Sec09a.Forecast
import KPZ.Proofs.Sec09a.LongFlat.LocalMatch
import Mathlib.Tactic.Linarith

/-!
# Forecasts for either side of a split

Average the capped lists from Step 2 of the proof of Lemma 9.13 over the same cut run on
which the unit-mesh forecast is applied.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.LongFlat

/-- Left endpoint of the piece being forecast. -/
@[expose] def sideStart (k : ℕ) (past : Bool) : ℝ := if past then 0 else k

/-- Right endpoint of the piece being forecast. -/
@[expose] def sideEnd (N k : ℕ) (past : Bool) : ℝ := if past then k else N

private theorem sideLengthBounds {N a n k : ℕ} (hr : IsForecastRun N a n)
    (hk : k ∈ Finset.Ico a (a + n)) (past : Bool) :
    4 ≤ sideEnd N k past - sideStart k past ∧ sideEnd N k past - sideStart k past ≤ N := by
  obtain ⟨hN, _, ha, he⟩ := hr
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.1 hk
  have hkN : 4 * k ≤ 3 * N := by omega
  have hk16 : 16 ≤ k := by omega
  have hNk16 : k + 16 ≤ N := by omega
  have hr₁ : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hr₂ : (k : ℝ) + 16 ≤ N := by exact_mod_cast hNk16
  cases past <;> simp only [sideStart, sideEnd, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem runAverage_mono_on {a n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ k ∈ Finset.Ico a (a + n), f k ≤ g k) :
    runAverage a n f ≤ runAverage a n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem runAverage_add {a n : ℕ} (f g : ℕ → ℝ) :
    runAverage a n (fun k => f k + g k) = runAverage a n f + runAverage a n g := by
  simp only [runAverage, Finset.sum_add_distrib, mul_add]

theorem runAverage_const {a n : ℕ} (hn : 0 < n) (x : ℝ) :
    runAverage a n (fun _ => x) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [runAverage, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left,
    ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- The probability of a high side of the cut inside the disk is controlled by the unit-mesh
forecast and the probability that the marks exceed their cap. -/
theorem forecastHighSide (hforecast : Forecast.partI.Stmt)
    (η : Mollifier) (Cw θ : ℝ) (hCw : 1 ≤ Cw) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ N a n : ℕ, IsForecastRun N a n →
    ∀ b : ℝ, 2 ≤ b → ∀ past : Bool,
    (∀ k ∈ Finset.Ico a (a + n), let u := sideEnd N k past - sideStart k past
      P.real {ω | b / 32 < |twoEndedHeight η d v ξ 0 u 0 0 ω - meanHeight η d v P ξ u|} ≤
        b ^ (-10 : ℝ)) →
    runAverage a n (fun k => (heightSampledLaw η d v P ξ N).real
      {p | ‖p.2 k‖ ≤ b * Real.sqrt (N * b) ∧
        meanHeight η d v P ξ (sideEnd N k past - sideStart k past) + b / 32 + 1 <
          oneEndHeight η d v ξ (sideStart k past) (sideEnd N k past) past (p.2 k) p.1}) ≤
      θ + C * Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P) *
        Real.sqrt (((N : ℝ) / b ^ 4) / n) + 100 / b ^ 3 := by
  obtain ⟨C, hC, hforecast⟩ := hforecast η Cw hCw θ hθ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n hr b hb past ht
  classical
  let Q := heightSampledLaw η d v P ξ N
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from (by decide : 2 ≤ 64).trans hr.1)
  have hQ := heightSampledLawProb (η := η) hw.d_pos hw.v_pos.le hξ hN
  have : IsProbabilityMeasure Q := hQ.1
  let cap := (N : ℝ) / b ^ 4
  let F (k : ℕ) := {p : Ω × Path | ‖p.2 k‖ ≤ b * Real.sqrt (N * b) ∧
    meanHeight η d v P ξ (sideEnd N k past - sideStart k past) + b / 32 + 1 <
      oneEndHeight η d v ξ (sideStart k past) (sideEnd N k past) past (p.2 k) p.1}
  let R := Finset.Ico a (a + n)
  have hList (k : ℕ) : ∃ K : Ω → Finset (Fin 2 → ℤ),
      (∀ ω, ((K ω).card : ℝ) ≤ cap) ∧
      (k ∈ R → IsRandomFinsetIn P (noiseSigma ξ (timeSlab (sideStart k past) (sideEnd N k past))) K ∧
        Q.real (F k) ≤ Q.real {p | squareIndex 0 (p.2 k) ∈ K p.1} + 100 / b ^ 3) := by
    by_cases hk : k ∈ R
    · have hst : sideStart k past + 2 ≤ sideEnd N k past := by
        linarith only [(sideLengthBounds hr hk past).1]
      obtain ⟨K, Bad, hKm, hKcard, hBadm, hBad, hcatch⟩ :=
        existsCappedSideList (η := η) hw.d_pos hw.v_pos hξ hN hst hb past (ht k hk)
      refine ⟨K, hKcard, fun _ => ⟨hKm, ?_⟩⟩
      let S : Set (Ω × Path) := {p | squareIndex 0 (p.2 k) ∈ K p.1}
      let Covered (ω : Ω) : Prop := ω ∉ Bad →
        ∀ x : Plane, ‖x‖ ≤ b * Real.sqrt (N * b) →
          meanHeight η d v P ξ (sideEnd N k past - sideStart k past) + b / 32 + 1 <
            oneEndHeight η d v ξ (sideStart k past) (sideEnd N k past) past x ω →
          squareIndex 0 x ∈ K ω
      have hcover : ∀ᵐ ω ∂P, Covered ω := by
        filter_upwards [hcatch] with ω hw hω x hx hh
        exact (hw x hx hh).resolve_right hω
      have hcoverMap : ∀ᵐ ω ∂Q.map Prod.fst, Covered ω := by
        rw [show Q.map Prod.fst = P from hQ.2]
        exact hcover
      have he : ∀ᵐ p ∂Q, Covered p.1 := ae_of_ae_map measurable_fst.aemeasurable hcoverMap
      have hbadpre : Q.real (Prod.fst ⁻¹' Bad) = P.real Bad := by
        rw [← map_measureReal_apply measurable_fst hBadm, show Q.map Prod.fst = P from hQ.2]
      have hle : Q (F k) ≤ Q (S ∪ (Prod.fst ⁻¹' Bad)) := by
        apply measure_mono_ae
        filter_upwards [he] with p hp hpF
        by_cases hbP : p.1 ∈ Bad
        · exact Or.inr hbP
        · exact Or.inl (hp hbP (p.2 k) hpF.1 hpF.2)
      exact ((ENNReal.toReal_mono (measure_ne_top Q _) hle).trans (measureReal_union_le _ _)).trans
        (by rw [hbadpre]; exact add_le_add le_rfl hBad)
    · exact ⟨fun _ => ∅, fun _ => by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun hk' => (hk hk').elim⟩
  choose K hcard hK using hList
  have hRegional :
      (∀ k ∈ R, IsRandomFinsetIn P (noiseSigma ξ (timeSlab 0 k)) (K k)) ∨
      (∀ k ∈ R, IsRandomFinsetIn P (noiseSigma ξ (timeSlab k N)) (K k)) := by
    cases past
    · exact Or.inr fun k hk => (hK k hk).1
    · exact Or.inl fun k hk => (hK k hk).1
  have hfore := hforecast Ω P ξ hξ d v hw N a n hr cap K hcard hRegional
  have hn : 0 < n := by
    have := hr.1
    have := hr.2.1
    omega
  calc
    _ ≤ runAverage a n (fun k => Q.real {p | squareIndex 0 (p.2 k) ∈ K k p.1} + 100 / b ^ 3) :=
      runAverage_mono_on fun k hk => (hK k hk).2
    _ ≤ _ := by
      rw [runAverage_add, runAverage_const hn]
      exact add_le_add hfore le_rfl

end KPZ.LongFlat
