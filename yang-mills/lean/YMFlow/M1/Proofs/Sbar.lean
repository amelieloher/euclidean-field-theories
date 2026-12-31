module

public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.Sbar.Tail2
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep05

public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Mixed.Stmt N) → (_root_.YMFlow.Side.Stmt N ε K) →
    (_root_.YMFlow.Normal.Stmt N ε K) → _root_.YMFlow.Sbar.Stmt N ε K := by
  intro N ε K hMix hSide _
  refine ⟨part_a (K := K), fun v hv => ?_⟩
  obtain ⟨C1, hC1, hT⟩ := tail hSide v hv
  have key : ∀ j : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ (1 ≤ j → j ≤ 6 →
      ∀ (L : ℕ+) (c C : ℝ) (Cj : ℕ → ℝ) (α : ℝ)
      (H : Field (Torus L) (SU N) → ℝ) (d : AdmissibleData N c C Cj L α H) (B : ℝ), 0 ≤ B →
      (∀ (f : Link (Torus L)) (i' : ℕ), i' ≤ 6 →
        ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), supDeriv (d.E X) X i' ≤ ENNReal.ofReal B) →
      ∀ (es : Fin j → Link (Torus L)) (As : Fin j → Field (Torus L) (Lie N)),
        (∀ i, IsUnitFieldAt (es i) (As i)) → ∀ U : Field (Torus L) (SU N),
        |mixedDeriv (Lib.OneStep.Gfun d) As U| ≤ Cm * (j * B)) := by
    intro j
    by_cases h : 1 ≤ j ∧ j ≤ 6
    · obtain ⟨Cm, hCm, h2⟩ := mixed_G hMix j h.1 h.2
      exact ⟨Cm, hCm, fun _ _ => h2⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Cm hCm hMG using key
  refine ⟨(∑ j ∈ Finset.range 7, Cm j) * (6 * C1), fun F m hm U j hj1 hj6 es As hAs => ?_⟩
  have hα3 : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hpow : 0 ≤ F.βs m ^ (-v) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hfun : (fun V => F.S m hm V - F.Sbar m hm V) = Lib.OneStep.Gfun (F.adm m hm) := by
    funext V
    exact Lib.OneStep.S_sub_Sbar F m hm V
  rw [hfun]
  have hB : 0 ≤ C1 * F.βs m ^ (-v) := mul_nonneg hC1 hpow
  have h1 := hMG j hj1 hj6 (F.side m) K.c _ _ (F.βs m) _ (F.adm m hm) (C1 * F.βs m ^ (-v)) hB
    (fun f i' hi' => hT F m hm f i' hi') es As hAs U
  refine h1.trans ?_
  have hle : Cm j ≤ ∑ j ∈ Finset.range 7, Cm j :=
    Finset.single_le_sum (f := Cm) (fun i _ => (hCm i).le)
      (Finset.mem_range.2 (by omega))
  have hj : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have hCj := hCm j
  calc Cm j * (j * (C1 * F.βs m ^ (-v))) ≤ (∑ j ∈ Finset.range 7, Cm j) * (6 * (C1 * F.βs m ^ (-v))) := by
        apply mul_le_mul hle _ (by positivity) (Finset.sum_nonneg fun i _ => (hCm i).le)
        exact mul_le_mul_of_nonneg_right hj hB
    _ = _ := by ring

end YMFlow.M1.Sbar
