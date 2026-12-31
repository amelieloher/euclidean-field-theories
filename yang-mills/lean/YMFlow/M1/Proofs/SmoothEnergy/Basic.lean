module

public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Proofs.SmoothEnergy.Multi
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.SUChart.SUChart06

/-!
# SmoothEnergy: constant functions, the level `0`, `gap = gap 1 - Υ`
-/

@[expose] public section

open scoped ContDiff

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem gap_eq (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) :
    SmoothEnergy.gap F m hm U = SmoothEnergy.gap F m hm 1 - F.Upsilon m hm U := by
  unfold SmoothEnergy.gap Flow.Upsilon
  ring

theorem gap_zero (F : Flow K) (h : F.Def 0) :
    ∃ c : ℝ, ∀ U, SmoothEnergy.gap F 0 h U = c := by
  refine ⟨SmoothEnergy.gap F 0 h 1, fun U => ?_⟩
  have e : ∀ V : Field (Torus (F.side 0)) (SU N), SmoothEnergy.gap F 0 h V =
      wilsonEnergy (F.side 0) (F.βs 0) V - F.βs 0 * (wilsonAction V - wilsonAction (1 : Field (Torus (F.side 0)) (SU N))) := by
    intro V
    simp [SmoothEnergy.gap, Flow.S, Flow.Wt, Flow.adm, Flow.energyAt, F.Em_zero, F.data0_W]
  rw [e U, e 1]
  unfold wilsonEnergy
  ring

section Chart

variable {R : Type} [Fintype (Link R)] [DecidableEq R]

theorem mixedDeriv_const_sub (hN : N ≠ 0) {c₁ : ℝ} (h : LogRadius N c₁) {k : ℕ} (hk1 : 1 ≤ k)
    (hk6 : k ≤ 6) {Υ G : Field R (SU N) → ℝ} {c : ℝ} (hG : ∀ U, G U = c - Υ U)
    (hΥ : IsCk 6 Υ Finset.univ) (As : Fin k → Field R (Lie N)) (U : Field R (SU N)) :
    mixedDeriv G As U = - mixedDeriv Υ As U := by
  have hΥ' : ContDiffAt ℝ k (fun A : Field R (Lie N) => Υ (expMul A U)) 0 :=
    (Lib.SUChart.contDiffAt_chartF hΥ U).of_le (by exact_mod_cast hk6)
  have hG' : ContDiffAt ℝ k (fun A : Field R (Lie N) => G (expMul A U)) 0 := by
    simp only [hG]; exact contDiffAt_const.sub hΥ'
  rw [mixedDeriv_eq hN h k G U hG' As, mixedDeriv_eq hN h k Υ U hΥ' As]
  have h1 : ContDiffAt ℝ k (PsiF (N := N) (R := R) k) 0 :=
    (contDiffAt_PsiF hN h k).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ k (fun A : Field R (Lie N) => Υ (expMul A U)) (PsiF k 0) := by
    rw [PsiF_zero h]; exact hΥ'
  have h3 := h2.comp (0 : Fin k → Field R (Lie N)) h1
  have e : ((fun A : Field R (Lie N) => G (expMul A U)) ∘ PsiF k) =
      fun y => c - ((fun A : Field R (Lie N) => Υ (expMul A U)) ∘ PsiF k) y := by
    funext y; simp only [Function.comp_apply, hG]
  rw [e, show (fun y => c - ((fun A : Field R (Lie N) => Υ (expMul A U)) ∘ PsiF k) y) =
    (fun _ => c) - ((fun A : Field R (Lie N) => Υ (expMul A U)) ∘ PsiF k) from rfl,
    iteratedFDeriv_sub_apply contDiffAt_const h3, iteratedFDeriv_const_of_ne (by omega)]
  simp

end Chart

section Const

variable {R : Type} [DecidableEq R]

omit [DecidableEq R] in
theorem const_mixed {f : Field R (SU N) → ℝ} {c : ℝ} (hc : ∀ U, f U = c) {k : ℕ} (hk : 1 ≤ k)
    (As : Fin k → Field R (Lie N)) (U : Field R (SU N)) : mixedDeriv f As U = 0 := by
  have : (fun s : Fin k → ℝ => f (expSeq As s U)) = fun _ => c := funext fun t => hc _
  unfold mixedDeriv
  rw [this, iteratedFDeriv_const_of_ne (by omega)]
  rfl

theorem const_isCk {f : Field R (SU N) → ℝ} {c : ℝ} (hc : ∀ U, f U = c) (k : WithTop ℕ∞)
    (X : Finset (Link R)) : IsCk k f X := by
  intro U
  have : chart f X U = fun _ => c := funext fun a => hc _
  rw [this]
  exact contDiffAt_const

omit [DecidableEq R] in
theorem const_coord [Fintype (Link R)] {f : Field R (SU N) → ℝ} {c : ℝ} (hc : ∀ U, f U = c) {j : ℕ}
    (hj : 1 ≤ j) (U : Field R (SU N)) (v : Fin j → Field R (Lie N)) :
    iteratedFDeriv ℝ j (fun A : Field R (Lie N) => f (expMul A U)) 0 v = 0 := by
  have : (fun A : Field R (Lie N) => f (expMul A U)) = fun _ => c := funext fun A => hc _
  rw [this, iteratedFDeriv_const_of_ne (by omega)]
  rfl

end Const

section Body

variable {F : Flow K}

theorem mixedBody_of_const {m : ℕ} {hm : F.Def m} (hc : ∃ c, ∀ U, SmoothEnergy.gap F m hm U = c)
    {D C : ℝ} : SmoothEnergy.MixedBody F m hm D C := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨const_isCk hc 6 _, fun j hj _ es As _ => ?_, fun j hj _ es As _ => ?_⟩
  · have h0 : mixedDeriv (SmoothEnergy.gap F m hm) As = fun _ => 0 :=
      funext fun U => const_mixed hc hj As U
    rw [h0]
    exact ⟨MeasureTheory.aestronglyMeasurable_const, by simp⟩
  · have h0 : ∀ (As : Fin j → Field (Torus (F.side m)) (Lie N)) U,
        mixedDeriv (SmoothEnergy.gap F m hm) As U = 0 := fun As U => const_mixed hc hj As U
    refine ⟨fun b U => ⟨fun _ => 0, fun _ => by simp, ?_⟩, fun _ => ?_⟩
    · rw [h0]; simp [h0]
    · simp only [h0]
      exact ⟨MeasureTheory.aestronglyMeasurable_const, by simp⟩

theorem coordBody_of_const {m : ℕ} {hm : F.Def m} (hc : ∃ c, ∀ U, SmoothEnergy.gap F m hm U = c)
    {D C : ℝ} (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) :
    SmoothEnergy.CoordBody F m hm b D C := by
  obtain ⟨c, hc⟩ := hc
  intro j hj _ es as
  simp only [const_coord hc hj]
  exact ⟨MeasureTheory.aestronglyMeasurable_const, by simp⟩

end Body

end YMFlow.M1.SmoothEnergy
