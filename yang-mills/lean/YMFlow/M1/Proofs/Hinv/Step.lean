module

public import YMFlow.M1.Proofs.Hinv.Kernel
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Hinv, helper: the law of `U_{m+1}` is invariant if the law of `U_m` is
-/

public section

namespace YMFlow.M1.Hinv

open MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem bind_map_equivariant {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (κ : α → Measure β) (hκ : Measurable κ) (S : α → α) (hS : Measurable S) (hμ : μ.map S = μ)
    (T : β → β) (hT : Measurable T) (h : ∀ a, κ (S a) = (κ a).map T) :
    (μ.bind κ).map T = μ.bind κ := by
  have hκT : Measurable fun a => (κ a).map T := (Measure.measurable_map T hT).comp hκ
  ext s hs
  rw [Measure.map_apply hT hs, Measure.bind_apply (hT hs) hκ.aemeasurable]
  conv_rhs => rw [← hμ]
  rw [Measure.bind_apply hs hκ.aemeasurable,
    lintegral_map (f := fun a => κ a s) (Measure.measurable_coe hs |>.comp hκ) hS]
  refine lintegral_congr fun a => ?_
  rw [h a, Measure.map_apply hT hs]

theorem coarsePt_injective {b : ℕ} {Lc Lf : ℕ+} (hb : 0 < b) (h : (Lf : ℕ) = b * Lc) :
    Function.Injective (coarsePt h) := by
  intro y y' hy
  funext i
  have h1 := congrFun hy i
  simp only [coarsePt] at h1
  rw [ZMod.natCast_eq_natCast_iff, h] at h1
  have h2 := Nat.ModEq.mul_left_cancel' hb.ne' h1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at h2
  exact ZMod.val_injective _ h2

theorem law_gauge_succ (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (hstep : F.law (m + 1) hm1 = (F.law m hm1.prev).bind (F.stepKernel m hm1))
    (ih : ∀ g : Gauge (Torus (F.side m)) N, (F.law m hm1.prev).map (gaugeAct g) = F.law m hm1.prev)
    (g' : Gauge (Torus (F.side (m + 1))) N) :
    (F.law (m + 1) hm1).map (gaugeAct g') = F.law (m + 1) hm1 := by
  classical
  have hinj := coarsePt_injective (Construction.b_pos K) (F.side_succ hm1)
  let g : Gauge (Torus (F.side m)) N :=
    Function.extend (coarsePt (F.side_succ hm1)) g' (fun _ => 1)
  have hg : (fun y => g (coarsePt (F.side_succ hm1) y)) = g' :=
    funext fun y => hinj.extend_apply g' _ y
  rw [hstep]
  exact bind_map_equivariant _ _ (F.measurable_stepKernel m hm1) (gaugeAct g) (Lib.Misc.measurable_gaugeAct' g)
    (ih g) (gaugeAct g') (Lib.Misc.measurable_gaugeAct' g') fun U => by
      rw [stepKernel_gauge hl hr F m hm1 g U, hg]

theorem law_sym_succ (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hi : (haarSU N).map (·⁻¹) = haarSU N)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (hstep : F.law (m + 1) hm1 = (F.law m hm1.prev).bind (F.stepKernel m hm1))
    (ih : ∀ Θ : Sym (Torus (F.side m)), (F.law m hm1.prev).map (fun U => Θ.pull U) = F.law m hm1.prev)
    (Θ : Sym (Torus (F.side (m + 1)))) :
    (F.law (m + 1) hm1).map (fun U => Θ.pull U) = F.law (m + 1) hm1 := by
  rw [hstep]
  exact bind_map_equivariant _ _ (F.measurable_stepKernel m hm1) _ (Lib.Resolvent.measurable_pull _)
    (ih (Θ.lift (F.side_succ hm1))) _ (Lib.Resolvent.measurable_pull Θ) fun U =>
      Lib.Resolvent.stepKernel_sym hl hr hi F m hm1 Θ U

end YMFlow.M1.Hinv
