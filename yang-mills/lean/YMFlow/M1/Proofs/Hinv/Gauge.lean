module

public import YMFlow.M1.Proofs.Hinv.Maps
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Hinv, helper: the gauge action on the fields of a torus
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Hinv

open MeasureTheory

variable {N : ℕ} {L : ℕ+}

theorem gaugeAct_injective (g : Gauge (Torus L) N) :
    Function.Injective (gaugeAct g : Field (Torus L) (SU N) → Field (Torus L) (SU N)) := by
  intro U V h
  funext e
  have := congrFun h e
  simp only [gaugeAct] at this
  exact mul_left_cancel (mul_right_cancel this)

theorem haarField_map_gaugeAct (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (g : Gauge (Torus L) N) :
    (haarField L).map (gaugeAct g : Field (Torus L) (SU N) → Field (Torus L) (SU N)) =
      haarField L := by
  haveI := isProbabilityMeasure_haarSU N
  have := Lib.Resolvent.pi_perm_map (haarSU N) (Equiv.refl (Link (Torus L)))
    (fun e v => g e.1 * v * (g e.tgt)⁻¹) (fun e => by fun_prop) (fun e => by
      have h : (fun v : SU N => g e.1 * v * (g e.tgt)⁻¹) =
          (fun v => v * (g e.tgt)⁻¹) ∘ (fun v => g e.1 * v) := rfl
      rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), hl, hr])
  exact this

/-- The map `ζ ↦ g(e.1) ζ_e g(e.1)⁻¹` of the proof of Statement 2.15(a). -/
def cGauge (g : Gauge (Torus L) N) (ζ : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  fun e => g e.1 * ζ e * (g e.1)⁻¹

theorem gaugeAct_mul (g : Gauge (Torus L) N) (X ζ : Field (Torus L) (SU N)) :
    gaugeAct g (ζ * X) = cGauge g ζ * gaugeAct g X := by
  funext e
  simp only [gaugeAct, cGauge, Pi.mul_apply]
  group

theorem measurable_cGauge (g : Gauge (Torus L) N) :
    Measurable (cGauge g : Field (Torus L) (SU N) → Field (Torus L) (SU N)) := by
  unfold cGauge
  fun_prop

theorem cGauge_map (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (γ : ℝ) (g : Gauge (Torus L) N) :
    (noiseField N L γ).map (cGauge g) = noiseField N L γ := by
  haveI := isProbabilityMeasure_noiseLaw (N := N) γ
  exact Lib.Resolvent.pi_perm_map (noiseLaw N γ) (Equiv.refl (Link (Torus L))) (fun e v => g e.1 * v * (g e.1)⁻¹)
    (fun e => by fun_prop) (fun e => Lib.Resolvent.noiseLaw_map_good (Lib.Resolvent.good_conj hl hr (g e.1)) γ)

end YMFlow.M1.Hinv
