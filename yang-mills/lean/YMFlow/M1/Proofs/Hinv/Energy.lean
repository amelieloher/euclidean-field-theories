module

public import YMFlow.Defs.Measure

/-!
# Hinv, helper: an energy is invariant under a map which preserves Haar measure and the law
-/

public section

namespace YMFlow.M1.Hinv

open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {L : ℕ+}

theorem energy_invariant
    (hPos : ∀ ρ₁ ρ₂ : Field (Torus L) (SU N) → ℝ, Continuous ρ₁ → Continuous ρ₂ →
      (∀ U, 0 ≤ ρ₁ U) → (∀ U, 0 ≤ ρ₂ U) →
      (haarField L).withDensity (fun U => ENNReal.ofReal (ρ₁ U)) =
        (haarField L).withDensity (fun U => ENNReal.ofReal (ρ₂ U)) → ρ₁ = ρ₂)
    (H : Field (Torus L) (SU N) → ℝ) (hH : Continuous H)
    (T : Field (Torus L) (SU N) → Field (Torus L) (SU N)) (hTc : Continuous T)
    (hTi : Function.Injective T) (hhaar : (haarField L).map T = haarField L)
    (ν : Measure (Field (Torus L) (SU N)))
    (hν : ν = (haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (-H U)))
    (hlaw : ν.map T = ν) (U : Field (Torus L) (SU N)) : H (T U) = H U := by
  have hTm : Measurable T := hTc.measurable
  have hemb : MeasurableEmbedding T := (hTc.isClosedEmbedding hTi).measurableEmbedding
  have hf : Measurable fun U => ENNReal.ofReal (Real.exp (-H U)) :=
    Measurable.ennreal_ofReal (Real.continuous_exp.comp hH.neg).measurable
  have key : (haarField L).withDensity (fun U => ENNReal.ofReal (Real.exp (-H (T U)))) =
      (haarField L).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U))) := by
    ext A hA
    have hB : MeasurableSet (T '' A) := hemb.measurableSet_image.mpr hA
    have e1 : ∀ a, A.indicator (fun U => ENNReal.ofReal (Real.exp (-H (T U)))) a =
        (T '' A).indicator (fun U => ENNReal.ofReal (Real.exp (-H U))) (T a) := fun a => by
      by_cases h : a ∈ A
      · have : T a ∈ T '' A := ⟨a, h, rfl⟩
        simp [Set.indicator, h, this]
      · have : T a ∉ T '' A := fun hh => h ((hTi.mem_set_image).mp hh)
        simp [Set.indicator, h, this]
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    simp_rw [e1]
    rw [← lintegral_map (hf.indicator hB) hTm, hhaar, lintegral_indicator hB,
      ← withDensity_apply _ hB, ← hν]
    calc ν (T '' A) = (ν.map T) (T '' A) := by rw [hlaw]
      _ = ν (T ⁻¹' (T '' A)) := Measure.map_apply hTm hB
      _ = ν A := by rw [Set.preimage_image_eq _ hTi]
  have := hPos (fun U => Real.exp (-H (T U))) (fun U => Real.exp (-H U))
    (Real.continuous_exp.comp (hH.comp hTc).neg) (Real.continuous_exp.comp hH.neg)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) key
  have h2 := congrFun this U
  simpa using h2

end YMFlow.M1.Hinv
