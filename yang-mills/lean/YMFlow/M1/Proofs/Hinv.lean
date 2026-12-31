module

public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Hinv.Step
public import YMFlow.M1.Proofs.Hinv.Energy
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Resolvent.Resolvent02

/-!
# Statement 2.15 (Hinv): invariance of the transitions and of the energies

(a) is the equivariance of the kernel `κ_m` (helper `Hinv.Kernel`, from `Q_gauge` and the invariance of
the noise law); (b) is an induction on the level, with the step `law (m+1) = law m >>= κ_m`
(Statement 2.14, `Joint.Step`), and the invariance of the energies is Fact 2.5(b) applied to the two
densities `exp(-H∘T)` and `exp(-H)` of the same law.
-/

public section

namespace YMFlow.M1.Hinv

open MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

private theorem wilson_gauge (F : Flow K) (g : Gauge (Torus (F.side 0)) N)
    (U : Field (Torus (F.side 0)) (SU N)) : wilsonAction (gaugeAct g U) = wilsonAction U := by
  rw [← F.data0_W, ← F.data0_W]
  exact F.data0.W_inv.1 g U

private theorem wilson_sym (F : Flow K) (Θ : Sym (Torus (F.side 0)))
    (U : Field (Torus (F.side 0)) (SU N)) : wilsonAction (Θ.pull U) = wilsonAction U := by
  rw [← F.data0_W, ← F.data0_W]
  exact F.data0.W_inv.2 Θ U

private theorem law_inv (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hi : (haarSU N).map (·⁻¹) = haarSU N)
    (F : Flow K)
    (hstep : ∀ (m : ℕ) (hm1 : F.Def (m + 1)),
      F.law (m + 1) hm1 = (F.law m hm1.prev).bind (F.stepKernel m hm1)) :
    ∀ (m : ℕ) (hm : F.Def m),
      (∀ g : Gauge (Torus (F.side m)) N, (F.law m hm).map (gaugeAct g) = F.law m hm) ∧
      (∀ Θ : Sym (Torus (F.side m)),
        (F.law m hm).map (fun U : Field (Torus (F.side m)) (SU N) => Θ.pull U) = F.law m hm)
  | 0, hm => ⟨fun g => wilsonLaw_map_invariant _ _ (Lib.Misc.measurable_gaugeAct' g)
      (haarField_map_gaugeAct hl hr g) (wilson_gauge F g),
    fun Θ => wilsonLaw_map_invariant _ _ (Lib.Resolvent.measurable_pull Θ) (haarField_map_pull hi Θ)
      (wilson_sym F Θ)⟩
  | m + 1, hm => by
      have ih := law_inv hl hr hi F hstep m hm.prev
      exact ⟨law_gauge_succ hl hr F m hm (hstep m hm) ih.1,
        law_sym_succ hl hr hi F m hm (hstep m hm) ih.2⟩

private theorem energy_inv
    (hP : ∀ (I : Type) [Fintype I], (Measure.pi fun _ : I => haarSU N).IsOpenPosMeasure ∧
      ∀ ρ₁ ρ₂ : (I → SU N) → ℝ, Continuous ρ₁ → Continuous ρ₂ → (∀ U, 0 ≤ ρ₁ U) →
        (∀ U, 0 ≤ ρ₂ U) →
        (Measure.pi fun _ : I => haarSU N).withDensity (fun U => ENNReal.ofReal (ρ₁ U)) =
          (Measure.pi fun _ : I => haarSU N).withDensity (fun U => ENNReal.ofReal (ρ₂ U)) →
          ρ₁ = ρ₂)
    (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (hi : (haarSU N).map (·⁻¹) = haarSU N)
    (F : Flow K) (m : ℕ) (hm : F.Def (m + 1))
    (hg : ∀ g : Gauge (Torus (F.side (m + 1))) N,
      (F.law (m + 1) hm).map (gaugeAct g) = F.law (m + 1) hm)
    (hs : ∀ Θ : Sym (Torus (F.side (m + 1))),
      (F.law (m + 1) hm).map (fun U : Field (Torus (F.side (m + 1))) (SU N) => Θ.pull U) =
        F.law (m + 1) hm) :
    GaugeInv (F.energyAt (m + 1) hm) ∧ SymInv (F.energyAt (m + 1) hm) := by
  have hE := F.energy m hm
  have hPos := fun ρ₁ ρ₂ c₁ c₂ n₁ n₂ h => (hP (Link (Torus (F.side (m + 1))))).2 ρ₁ ρ₂ c₁ c₂ n₁ n₂ h
  exact ⟨fun g U => energy_invariant hPos _ hE.1 _ (Lib.Misc.continuous_gaugeAct g) (gaugeAct_injective g)
      (haarField_map_gaugeAct hl hr g) _ hE.2 (hg g) U,
    fun Θ U => energy_invariant hPos _ hE.1 _ (Lib.Resolvent.continuous_pull Θ) (Lib.Resolvent.pull_injective Θ)
      (haarField_map_pull hi Θ) _ hE.2 (hs Θ) U⟩

private theorem energy0 (F : Flow K) (hm : F.Def 0) :
    GaugeInv (F.energyAt 0 hm) ∧ SymInv (F.energyAt 0 hm) := by
  refine ⟨fun g U => ?_, fun Θ U => ?_⟩
  · change wilsonEnergy _ _ _ = wilsonEnergy _ _ _
    unfold wilsonEnergy
    rw [wilson_gauge]
  · change wilsonEnergy _ _ _ = wilsonEnergy _ _ _
    unfold wilsonEnergy
    rw [wilson_sym]

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Joint.Stmt N ε K) → _root_.YMFlow.Hinv.Stmt N ε K := by
  intro N ε K ⟨⟨hl, hr, hi⟩, hP, _⟩ hJ
  refine ⟨fun F m hm1 g U => stepKernel_gauge hl hr F m hm1 g U, fun F m hm => ?_⟩
  have hstep : ∀ (m : ℕ) (hm1 : F.Def (m + 1)),
      F.law (m + 1) hm1 = (F.law m hm1.prev).bind (F.stepKernel m hm1) :=
    fun m hm1 => (hJ.2 F).2 m hm1 |>.1
  have hlaw := law_inv hl hr hi F hstep m hm
  refine ⟨hlaw.1, hlaw.2, ?_⟩
  cases m with
  | zero => exact energy0 F hm
  | succ m => exact energy_inv hP hl hr hi F m hm hlaw.1 hlaw.2

end YMFlow.M1.Hinv
