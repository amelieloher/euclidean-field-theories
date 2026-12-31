module

public import SigmaModel.Proofs.Spin.Prediction.PeriodTests
public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments
public import SigmaModel.Proofs.Spin.Prediction.LocalMoments
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# The four moments on the given period
L3509–L3512. Push forward the actual marginal to the lifted window, apply
the local estimates there, and pull the norms back to the period.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory
open scoped ENNReal NNReal

theorem period_moments {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    (p : ℝ≥0) (hp : 1 ≤ p) (q : ℕ) (hq : Even q) (hq₂ : 2 < q)
    (hpq : 11*p ≤ (q:ℝ≥0)) (a Bstar A Kc : ℝ)
    (ha : 0 < a) (hB : 0 < Bstar) (hA : 0 < A) (hKc : 1 ≤ Kc) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
      (b : ℝ) (μ : Measure (Config G n)) [IsProbabilityMeasure μ], b₀ ≤ b →
    (∀ x : Lattice, ∀ d : Fin 2, ∀ p : ℕ, Even p → 2 ≤ p →
      (p:ℝ) ≤ Real.log b ^ (3/2:ℝ) →
      eLpNorm (fun v => (v (T.proj (x+unitStep d)) : Amb n)-v (T.proj x))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Kc*(Real.sqrt p+1)*spinNoise b)) →
    (q:ℝ) ≤ Real.log b ^ (3/2:ℝ) →
    ∀ o : Lattice, ∀ row : Lattice → ℝ, StarLe a o row Bstar → HasSum row 1 →
    let S := spinWindow o (spinRadius 1 b)
    ∀ Y : S, Y.1 = o → ∀ (F R : (S → Amb n) → Tensor n l),
      (∀ e : Sph n, F (fun _ => e) = harmonic l e) → SpinTestNear b R →
      spinSemi Y b 1 6 R ≤ ENNReal.ofReal (A*spinNoise b^3) →
      spinSemi Y b 1 10 (spinParallel Y R) ≤ ENNReal.ofReal (A*spinNoise b^4) →
      SpinCOne F →
      (∀ v : Config S n, F (ambientConfig v) =
        spinLinear l (spinSharp Y (spinRadius 1 b) row) (ambientConfig v) +
          spinChordCutoff (descendingCutoff 1 2) b (ambientConfig v) • R (ambientConfig v)) →
      let f := fun v : Config G n => F (ambientConfig (spinRestrict T S v))
      let G₀ := fun v : Config G n => spinLinear l (spinSharp Y (spinRadius 1 b) row)
        (ambientConfig (spinRestrict T S v))
      let E := fun v : Config G n => harmonic l (v (T.proj o) : Amb n)
      SpinLpLe μ p (f-E) (C*spinNoise b) ∧
      SpinLpLe μ p (fun v => inner ℝ (f v) (E v)-1) (C*spinNoise b^2) ∧
      SpinLpLe μ p (f-G₀) (C*spinNoise b^3) ∧
      SpinLpLe μ p (fun v => inner ℝ (f v-G₀ v) (E v)) (C*spinNoise b^4) := by
  let W := 2*Kc*(Real.sqrt q+1)
  obtain ⟨C,b₁,hC,hb₁,hmom⟩ := local_moments n l hn hl p (q:ℝ≥0) hp hpq
    (by exact_mod_cast hq₂) a Bstar A W ha hB hA (by dsimp [W]; positivity)
  obtain ⟨b₂,hb₂,hch⟩ := lifted_chords Kc hKc (p:ℝ)
  refine ⟨C,max b₁ b₂,hC,hb₁.trans_le (le_max_left _ _),?_⟩
  intro G _ _ T b μ _ hb hchord hqmax o row hrow hmass S Y hY F R haF hR h₆ h₁₀ hF he f G₀ E
  let ν := μ.map (spinRestrict T S)
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (lift_measurePreserving T S μ).measurable.aemeasurable).2 inferInstance
  obtain ⟨htail,hpaths⟩ := hch T b μ ((le_max_right _ _).trans hb) hchord o
  have ht : ν {v | ¬ spinGood b 3 v} ^ (p:ℝ)⁻¹ ≤ ENNReal.ofReal (spinNoise b^2) := by
    have hpos : 0 < b := zero_lt_one.trans (hb₁.trans_le ((le_max_left _ _).trans hb))
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hp)
    have hsubset : {v : Config S n | ¬ spinGood b 3 v} ⊆ {v | ¬ spinGood b 1 v} := by
      intro v hv₃ hv₁
      apply hv₃
      intro e he
      exact (hv₁ e he).trans
        (by nlinarith [mul_nonneg (noise_pos hpos).le (sq_nonneg (Real.log b))])
    calc
      _ ≤ (ENNReal.ofReal (b^(-(p:ℝ))))^((p:ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow ((measure_mono hsubset).trans htail) (by positivity)
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hpos.le,
          neg_mul, mul_inv_cancel₀ hp₀.ne', Real.rpow_neg_one, noise_sq hpos]
  have hh := hmom b ((le_max_left _ _).trans hb) o row hrow hmass Y hY ν
    (fun y => hpaths q hq (by omega) hqmax Y y) ht F R haF hR h₆ h₁₀ hF he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
  refine ⟨?_,?_,?_,?_⟩
  · change SpinLpLe μ p (fun v => f v-E v) _
    simpa [f,E,spinRestrict,hY] using lp_lift T S μ p _ _ h₁
  · simpa [f,E,spinRestrict,hY] using lp_lift T S μ p _ _ h₂
  · change SpinLpLe μ p (fun v => f v-G₀ v) _
    simpa [f,G₀] using lp_lift T S μ p _ _ h₃
  · simpa [f,G₀,E,spinRestrict,hY] using lp_lift T S μ p _ _ h₄

end SigmaModel.SpinPredictionBounds
