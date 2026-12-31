module

public import SigmaModel.Proofs.Mob.Radial.ParentError
public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments

/-! Exceptional good-set estimates on translated output windows, L5235 and L5253. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds MobRadialTranslation
open scoped ENNReal

theorem shifted_tail (Kc : ℝ) (hKc : 1 ≤ Kc) (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
        (P : Periods G) (b : ℝ) (μ : Measure (Config G n)) [IsProbabilityMeasure μ],
        b₀ ≤ b →
        (∀ x : Lattice, ∀ d : Fin 2, ∀ p : ℕ, Even p → 2 ≤ p →
          (p:ℝ) ≤ Real.log b ^ (3/2:ℝ) →
          eLpNorm (fun v => (v (P.proj (x+unitStep d)) : Amb n)-v (P.proj x))
            (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Kc*(Real.sqrt p+1)*spinNoise b)) →
        ∀ z : Lattice, μ {q | ¬ spinGood b 1
          (fun y : spinWindow 0 (spinRadius 1 b) => q (P.proj (z+y.1)))} ≤
          ENNReal.ofReal (b^(-M)) := by
  obtain ⟨b₀,hb₀,H⟩ := lifted_chords Kc hKc M
  refine ⟨b₀,hb₀,?_⟩
  intro G _ _ n P b μ _ hb hch z
  have hh := (H P b μ hb hch z).1
  have hbad : MeasurableSet {v : Config (spinWindow z (spinRadius 1 b)) n | ¬ spinGood b 1 v} :=
    (spinGood_measurable b 1).compl
  rw [Measure.map_apply (lift_measurePreserving P _ μ).measurable hbad] at hh
  refine le_trans (measure_mono ?_) hh
  intro q hq
  change ¬ spinGood b 1 (fun y : spinWindow 0 (spinRadius 1 b) =>
    q (P.proj (z+y.1))) at hq
  change ¬ spinGood b 1 (spinRestrict P (spinWindow z (spinRadius 1 b)) q)
  have he (z' : Lattice) (hz : z' = 0+z) :
      spinGood b 1 (spinRestrict P (spinWindow z' (spinRadius 1 b)) q) ↔
      spinGood b 1 (fun y : spinWindow 0 (spinRadius 1 b) => q (P.proj (z+y.1))) := by
    subst z'
    unfold spinRestrict
    simpa only [add_comm z] using good_up 0 z (spinRadius 1 b) b 1 (fun y => q (P.proj y))
  exact fun h => hq ((he z (zero_add z).symm).mp h)

end SigmaModel.MobRadialBounds
