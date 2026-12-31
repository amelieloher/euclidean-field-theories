module

public import SigmaModel.Statements.Count.Continuity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# CountContinuityWindowTail (L7066–L7071)

Integrate the shifted power majorant and use domination for the resolvent tail.
-/

public section

open MeasureTheory Set

namespace SigmaModel

private theorem shiftedRpowIntegral (s v₀ : ℝ) (hs : s < -1) (hv : 0 ≤ v₀) :
    (∫ v in Ioi v₀, (v + 1) ^ s) = -(v₀ + 1) ^ (s + 1) / (s + 1) := by
  have hpre : (fun x : ℝ => x + 1) ⁻¹' Ioi (v₀ + 1) = Ioi v₀ := by
    ext x
    simp
  have hp := (measurePreserving_add_right (volume : Measure ℝ) 1).restrict_preimage
    (s := Ioi (v₀ + 1)) measurableSet_Ioi
  rw [hpre] at hp
  rw [hp.integral_comp (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    (fun x : ℝ => x ^ s)]
  exact integral_Ioi_rpow_of_lt hs (by linarith)

private theorem inversePowerTail (a : ℕ) (v₀ : ℝ) (hv : 0 ≤ v₀) :
    IntegrableOn (fun v : ℝ => ((1 + v) ^ (a + 2))⁻¹) (Ioi v₀) ∧
      (∫ v in Ioi v₀, ((1 + v) ^ (a + 2))⁻¹) =
        ((a + 1) * (1 + v₀) ^ (a + 1))⁻¹ := by
  let s : ℝ := -(↑(a + 2) : ℝ)
  have hs : s < -1 := by
    dsimp [s]
    push_cast
    linarith
  have he : ∀ v ∈ Ioi v₀, ((1 + v) ^ (a + 2))⁻¹ = (v + 1) ^ s := by
    intro v h
    have hv' : 0 ≤ v := hv.trans h.le
    dsimp [s]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, add_comm v 1]
  have hi := integrableOn_add_rpow_Ioi_of_lt (m := 1) hs (by linarith : -1 < v₀)
  refine ⟨hi.congr_fun (fun v h => (he v h).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, shiftedRpowIntegral s v₀ hs hv]
  have hsa : s + 1 = -(↑(a + 1) : ℝ) := by
    dsimp [s]
    push_cast
    ring
  rw [hsa, Real.rpow_neg (by positivity), Real.rpow_natCast, neg_div_neg_eq,
    add_comm v₀ 1]
  push_cast
  simp [div_eq_mul_inv, mul_comm]

theorem CountContinuityWindowTail.proof : CountContinuityWindowTail.Stmt := by
  intro a C q v₀ _ _ hv f hf hb
  obtain ⟨hi, hIntegral⟩ := inversePowerTail a v₀ hv
  have hg := hi.const_mul (C * q ^ (a + 1))
  have hle : ∀ᵐ v ∂volume.restrict (Ioi v₀),
      ‖f v‖ ≤ C * q ^ (a + 1) * ((1 + v) ^ (a + 2))⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v h
    simpa only [div_eq_mul_inv] using hb v h
  refine ⟨hg.mono' hf hle, ?_⟩
  calc
    ‖∫ v in Ioi v₀, f v‖ ≤
        ∫ v in Ioi v₀, C * q ^ (a + 1) * ((1 + v) ^ (a + 2))⁻¹ :=
      norm_integral_le_of_norm_le hg hle
    _ = C * q ^ (a + 1) / ((a + 1) * (1 + v₀) ^ (a + 1)) := by
      rw [integral_const_mul, hIntegral, div_eq_mul_inv]

end SigmaModel
