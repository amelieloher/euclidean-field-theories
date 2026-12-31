module

public import YMFlow.M1.Proofs.Byparts.Bridge
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc09

/-!
# Byparts, helper: the choice of `A₀` and the hypotheses taken from the statements

The conditions on `α ≥ A₀` collected from `Asymp`; the slice hypotheses of Statement 6.5 (`TaylorAt`)
at `r = 3L₇`; the bounds `M₂` of `∂(S - S̄)` (Statement 3.3(b) with `v = 1`) and `M_G` of `∇Υ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow Filter
open scoped ENNReal

/-- The conditions on `α`. -/
def Conds (D ε₁ r₀ c₂ R₀ c' cF C' : ℝ) (P : ℝ → ℝ) (β : ℝ) : Prop :=
  3 ≤ Real.log β ∧ 2 * Real.log β ^ (2 * D + 7) < (β ^ (-(1 / 2 : ℝ)))⁻¹ ∧
    3 * (β ^ (-(1 / 2 : ℝ)) * Real.log β ^ (2 * D + 7)) < r₀ ∧
    β ^ (-(1 / 2 : ℝ)) ≤ c₂ / (3 * Real.log β ^ (2 * D + 7)) ∧
    4 * R₀ + 4 * Real.log β ^ 5 + 5 ≤ Real.log β ^ 6 ∧
    β ^ |C'| * Real.exp (-(c' * Rlow (Real.log β)) / (1 + Real.log β ^ 2)) ≤
      β ^ (-(1 / 2 : ℝ)) ∧
    Real.exp (-(cF / 2 * Real.log β ^ 5)) ≤ β ^ (-(1 / 2 : ℝ)) ∧
    Real.exp (Real.log β ^ D - Real.log β ^ (D + 1)) ≤ β ^ (-(1 / 2 : ℝ)) ∧
    |P β| ≤ β ^ ε₁

theorem exists_A0 {D ε₁ : ℝ} (hD : 1 ≤ D) (hε : 0 < ε₁) {r₀ c₂ : ℝ} (hr₀ : 0 < r₀)
    (hc₂ : 0 < c₂) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {c' cF : ℝ} (hc' : 0 < c') (hcF : 0 < cF) (C' : ℝ)
    {P : ℝ → ℝ} (hP : Lib.Laplace.SubPow P) (A₁ : ℝ) :
    ∃ A₀ : ℝ, 3 ≤ A₀ ∧ A₁ ≤ A₀ ∧ ∀ β, A₀ ≤ β → Conds D ε₁ r₀ c₂ R₀ c' cF C' P β := by
  have h := (Lib.Laplace.ev_log_ge 3).and ((ev_scale (2 * D + 7) hr₀ hc₂).and ((ev_R R₀ hR₀).and
    ((ev_Rlow (C' := C') hc').and ((ev_tail hcF).and ((ev_jensen hD).and (hP ε₁ hε))))))
  obtain ⟨A, hA⟩ := eventually_atTop.1 h
  refine ⟨max (max A 3) A₁, le_max_of_le_left (le_max_right _ _), le_max_right _ _,
    fun β hβ => ?_⟩
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ :=
    hA β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem taylorAt_of (H : HaarChart N) {c₂ C : ℝ}
    (hT : ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (r s : ℝ), 1 ≤ r → 0 < s → s ≤ c₂ / r →
    ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      F.YsDomain m H s A ∧
      (∀ (k : ℕ) (es : Fin k → FreeT K.b (F.side m)) (Xs : Fin k → Lie N),
        ContDiffAt ℝ 1 (fun t : Fin k → ℝ =>
          F.Ys m hm1 H s (A + ∑ i, t i • atLink (es i).1 (Xs i)) B) 0) ∧
      SmoothSlicesAt 2 (fun B' => F.Ys m hm1 H s A B') B ∧
      ∀ e : Link (Torus (F.side m)), ¬ inTreeT K.b e →
      ∀ (f f' : Link (Torus (F.side (m + 1)))) (X X' : Lie N), ‖X‖ ≤ 1 → ‖X'‖ ≤ 1 →
        |dirDeriv (fun A' => F.Ys m hm1 H s A' B - F.Y0 m hm1 A' B) A ![e] ![X]| +
          |dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![f] ![X]| +
          |dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![f, f'] ![X, X']| ≤
        C * s * r ^ 2)
    (h1 : 1 ≤ 3 * Lib.Misc.L7 S) (hs : S.s ≤ c₂ / (3 * Lib.Misc.L7 S)) : TaylorAt S H (max C 0) := by
  intro A B hA hAr hBr
  have h := hT F m hm1 (3 * Lib.Misc.L7 S) S.s h1 (Lib.Graphs.s_pos S) hs A B hA hAr hBr
  refine ⟨h.2.1, fun e he X hX => ?_⟩
  have h2 := h.2.2.2 e he (fun _ => 0, 0) (fun _ => 0, 0) X X hX hX
  have h3 : C * S.s * (3 * Lib.Misc.L7 S) ^ 2 ≤ max C 0 * S.s * (3 * Lib.Misc.L7 S) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Lib.Graphs.s_pos S).le)
      (sq_nonneg _)
  have := abs_nonneg (dirDeriv (fun B' => F.Ys m hm1 H S.s A B' - F.Y0 m hm1 A B') B
    ![(fun _ => 0, 0)] ![X])
  have := abs_nonneg (dirDeriv (fun B' => F.Ys m hm1 H S.s A B' - F.Y0 m hm1 A B') B
    ![(fun _ => 0, 0), (fun _ => 0, 0)] ![X, X])
  linarith

theorem hM2_of {Cv : ℝ} (hv : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (U : Field (Torus (F.side m)) (SU N)) (j : ℕ), 1 ≤ j → j ≤ 6 →
    ∀ (es : Fin j → Link (Torus (F.side m))) (As : Fin j → Field (Torus (F.side m)) (Lie N)),
      (∀ i, IsUnitFieldAt (es i) (As i)) →
      |mixedDeriv (fun V => F.S m hm V - F.Sbar m hm V) As U| ≤ Cv * F.βs m ^ (-(1 : ℝ)))
    (U : F.Fine m) (e : Link (Torus (F.side m))) (X : Lie N) (hX : ‖X‖ ≤ 1) :
    |mixedDeriv (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (fun _ : Fin 1 => atLink e X) U| ≤
      |Cv| * F.βs m ^ (-1 : ℝ) := by
  have hu : IsUnitFieldAt e (atLink e X) :=
    ⟨fun f hf => by simp [atLink, hf], by simpa [atLink] using hX⟩
  refine (hv F m hm1.prev U 1 le_rfl (by norm_num) (fun _ => e) (fun _ => atLink e X)
    fun _ => hu).trans ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_pos_of_pos (by linarith [Lib.Misc.three_le_beta hm1.prev]) _).le

theorem hMG_of {C : ℝ} (hP : 1 ≤ m → IsCk 6 (F.Upsilon m hm1.prev) Finset.univ ∧
      ∀ (es : Fin 1 → Link (Torus (F.side m))) (As : Fin 1 → Field (Torus (F.side m)) (Lie N)),
        (∀ i, IsUnitFieldAt (es i) (As i)) → ∀ U, |mixedDeriv (F.Upsilon m hm1.prev) As U| ≤ C) :
    ∃ MG : ℝ, ∀ U e, ‖lieGrad (F.Upsilon m hm1.prev) U e‖ ≤ MG := by
  choose M hM using fun e => lieGrad_Upsilon_bdd (hm := hm1.prev) hP e
  refine ⟨∑ e, |M e|, fun U e => (hM e U).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun e => |M e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)

end YMFlow.M1.Byparts
