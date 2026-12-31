module

public import YMFlow.Defs.Symmetry
public import YMFlow.Defs.Field
public import YMFlow.Defs.Measure
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Large
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Realise, helper: the one-step kernel `κ_m` is equivariant under the symmetries of `Λ_{m+1}`

(Statement 5.1(ii), the step; note:1082, "for a reversed label the inversion of `ζ_e Q_e` is the inversion
and conjugation of the noise".) The argument is that of the symmetry clause of Statement 2.15(b),
written again here because a proof file may not import another node's helpers.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Realise

open MeasureTheory
open scoped ENNReal

section LinkPerm
variable {R : Type} [CommRing R]

end LinkPerm

section Perm

open MeasureTheory

end Perm

section Group
variable {N : ℕ}

open MeasureTheory
open scoped ENNReal

end Group

section Equivar

open MeasureTheory

end Equivar

section Maps

open MeasureTheory

variable {N : ℕ} {L : ℕ+}

end Maps

section Kernel

open MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

end Kernel

section Induction

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem bind_map_comm {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (κ : α → Measure β) (hκ : Measurable κ) (S : α → α) (hS : Measurable S) (T : β → β)
    (hT : Measurable T) (h : ∀ a, (κ a).map T = κ (S a)) :
    (μ.bind κ).map T = (μ.map S).bind κ := by
  ext s hs
  rw [Measure.map_apply hT hs, Measure.bind_apply (hT hs) hκ.aemeasurable,
    Measure.bind_apply hs hκ.aemeasurable,
    lintegral_map (f := fun a => κ a s) (Measure.measurable_coe hs |>.comp hκ) hS]
  refine lintegral_congr fun a => ?_
  rw [← h a, Measure.map_apply hT hs]

/-- Statement 5.1(ii): the law of `U_m^Θ` given `U_0 = U` is the law of `U_m` given `U_0 = U^{Θ₀}`. -/
theorem kernelFrom0_sym (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hi : (haarSU N).map (·⁻¹) = haarSU N)
    (F : Flow K) : ∀ (m : ℕ) (hm : F.Def m) (Θ : Sym (Torus (F.side m)))
      (U : Field (Torus (F.side 0)) (SU N)),
    (F.kernelFrom0 m hm U).map (fun V => Θ.pull V) = F.kernelFrom0 m hm ((F.symLift0 m hm Θ).pull U)
  | 0, hm, Θ, U => by
    simp only [Flow.kernelFrom0, Flow.symLift0]
    exact Measure.map_dirac' (Lib.Resolvent.measurable_pull Θ) U
  | m + 1, hm, Θ, U => by
    have e : F.symLift0 (m + 1) hm Θ = F.symLift0 m hm.prev (Θ.lift (F.side_succ hm)) := rfl
    have ih := kernelFrom0_sym hl hr hi F m hm.prev (Θ.lift (F.side_succ hm)) U
    rw [e]
    show ((F.kernelFrom0 m hm.prev U).bind (F.stepKernel m hm)).map _ =
      (F.kernelFrom0 m hm.prev ((F.symLift0 m hm.prev (Θ.lift (F.side_succ hm))).pull U)).bind
        (F.stepKernel m hm)
    rw [← ih]
    exact bind_map_comm _ _ (F.measurable_stepKernel m hm) _ (Lib.Resolvent.measurable_pull _) _
      (Lib.Resolvent.measurable_pull Θ) fun a => (Lib.Resolvent.stepKernel_sym hl hr hi F m hm Θ a).symm

end Induction

end YMFlow.M1.Realise
