module

public import YMFlow.M1.Proofs.SmoothEnergy.Gap
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Large

/-!
# Statement 5.10 (SmoothEnergy, note:1239-1248)

`H_m - S_m = (H_m - S_m)(1) - Υ_m` has six continuous derivatives (Statement 5.7); the gradient inequality
(source 07:302-318), `Mean` and the invariance of `Hinv` give an `L²` bound of the first derivatives of `Υ`;
`Ibp` (with `k = 5`) gives the `L²` bounds of all mixed derivatives up to order five, interpolation with the
bound of 5.7 gives `L^D`; the coordinates and the `U`-dependent fields follow from the multilinearity and the
chain rule (helper files `SmoothEnergy/*.lean`).
-/

public section

namespace YMFlow.M1.SmoothEnergy

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Mixed.Stmt N) →
    (_root_.YMFlow.Hinv.Stmt N ε K) → (_root_.YMFlow.Realise.Stmt N ε K) →
    (_root_.YMFlow.Ibp.Stmt N) → (_root_.YMFlow.Pointwise.Stmt N ε K) →
    (_root_.YMFlow.Mean.Stmt N ε K) → _root_.YMFlow.SmoothEnergy.Stmt N ε K := by
  intro N ε K hSU hMix hHinv _hReal hIbp hPt hMean
  obtain ⟨hmul, hconj, hinv, hexp, -, ⟨c₁, hlog⟩, -⟩ := hSU K.two_le_N
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  obtain ⟨C₀, hP₀⟩ := hPt
  have hCp : 1 ≤ max C₀ 1 := le_max_right _ _
  have hP : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m → Pointwise.Body F m hm (max C₀ 1) :=
    fun F m hm h1 => body_mono (hP₀ F m hm h1) (le_max_left _ _)
  have key : ∀ D : ℝ, 1 ≤ D → ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m →
      IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
        (As : Fin j → Field (Torus (F.side m)) (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
        Good (F.law m hm) D (SmoothEnergy.bound F m D Cm) (mixedDeriv (SmoothEnergy.gap F m hm) As) := by
    intro D hD
    obtain ⟨Cm, hCm1, hCm⟩ := mixed_good_ups hIbp hmul hconj hinv hexp hMean hHinv.2 hCp hP
      (D := max D 2) (le_max_right _ _)
    refine ⟨Cm, by linarith, fun F m hm h1 => ⟨?_, ?_⟩⟩
    · exact isCk_const_sub (c := SmoothEnergy.gap F m hm 1) (fun U => gap_eq F m hm U) (hP F m hm h1).2.1
    · exact good_gap_of_ups hN hlog (le_max_left _ _) (by linarith) (hP F m hm h1).2.1 (hCm F m hm h1)
  refine ⟨fun D hD => ?_, fun D hD => ?_, fun F h => gap_zero F h⟩
  · obtain ⟨Cm, hC, hk⟩ := key D hD
    refine ⟨Cm, fun F m hm => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · exact mixedBody_of_const (gap_zero F hm)
    · exact mixedBody_of_good hN hlog hD hC (hk F m hm h1).1 (hk F m hm h1).2
  · obtain ⟨Cm, hC, hk⟩ := key D hD
    refine ⟨(∑ j ∈ Finset.range 6, Kc N j) * Cm, fun b F m hm => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · exact coordBody_of_const (gap_zero F hm) b
    · exact coordBody_of_good hN hlog hMix hD hC (hk F m hm h1).1 (hk F m hm h1).2 b

end YMFlow.M1.SmoothEnergy
