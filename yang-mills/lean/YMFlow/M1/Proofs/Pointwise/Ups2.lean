module

public import YMFlow.M1.Proofs.Pointwise.Ups
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N} {R : Type} [CommRing R] [DecidableEq R]
  [Fintype (Link R)] {I : Type} (d : RowData R N I) {T Ups H : Field R (SU N) → ℝ} {γ : ℝ}

theorem ups_mixed {k : ℕ} {Cm : ℝ} (hMix : Mixed.Bound N k Cm) (hk : 1 ≤ k) (hk6 : k ≤ 6)
    (hL : LogOK N c₁ L) (hN : N ≠ 0) (hT : ∀ U, HasSum (fun i => d.F i U) (T U))
    (hr : EnergyRep H γ) (hΥ : ∀ U, Ups U = T U - H U + H 1) (hγ : 1 ≤ γ) {Bm : ℝ} (hBm : 1 ≤ Bm)
    (hB : ∀ (V : SU N) (n : ℕ), n ≤ k → ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    {M0 : ℝ} (hM0 : ∀ i, 1 ≤ i → i ≤ k → k * d.B i + Dlog k Bm * γ ^ k ≤ M0)
    (es : Fin k → Link R) (As : Fin k → Field R (Lie N)) (hAs : ∀ i, IsUnitFieldAt (es i) (As i))
    (U : Field R (SU N)) : |mixedDeriv Ups As U| ≤ Cm * M0 := by
  classical
  refine hMix R Finset.univ Ups (EnergyRep.dependsOn_univ Ups)
    (fun V => (ups_isCk d hL hN hT hr hΥ V).of_le (by exact_mod_cast hk6)) es As hAs U M0
    (fun i hi1 hik At hA hA0 => ?_)
  rw [ups_derivX d hL hN hT hr hΥ U hi1 (hik.trans hk6) At]
  set E0 : Finset (Link R) := Finset.univ.image es with hE0
  have hcard : (E0.card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_image_le.trans (by simp))
  have hA0' : ∀ l (e : ↥(Finset.univ : Finset (Link R))), e.1 ∉ E0 → At l e = 0 := fun l e he =>
    hA0 l e (fun h => he (by
      obtain ⟨i, hi⟩ := h
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩))
  have h1 := d.deriv_bound hL hN hT U hi1 (hik.trans hk6) At hA E0 hA0'
  have h2 := hr.derivX_bound hγ hk hBm hB U es hi1 hik At hA hA0
  refine (abs_sub _ _).trans ?_
  refine le_trans (add_le_add h1 h2) ?_
  refine le_trans ?_ (hM0 i hi1 hik)
  have := mul_le_mul_of_nonneg_right hcard (d.B_nonneg i)
  linarith

theorem H_mixed {k : ℕ} {Cm : ℝ} (hMix : Mixed.Bound N k Cm) (hk : 1 ≤ k)
    (hr : EnergyRep H γ) (hγ : 1 ≤ γ) {Bm : ℝ} (hBm : 1 ≤ Bm)
    (hB : ∀ (V : SU N) (n : ℕ), n ≤ k → ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (es : Fin k → Link R) (As : Fin k → Field R (Lie N)) (hAs : ∀ i, IsUnitFieldAt (es i) (As i))
    (U : Field R (SU N)) : |mixedDeriv H As U| ≤ Cm * (Dlog k Bm * γ ^ k) := by
  refine hMix R Finset.univ H (EnergyRep.dependsOn_univ H)
    (fun V => (hr.isCk V).of_le (by exact_mod_cast le_top)) es As hAs U _
    (fun i hi1 hik At hA hA0 => hr.derivX_bound hγ hk hBm hB U es hi1 hik At hA hA0)

end YMFlow.M1.Pointwise
