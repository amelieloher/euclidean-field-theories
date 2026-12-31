module

public import YMFlow.M1.Proofs.Byparts.LamPre
public import YMFlow.M1.Statements.OneStep
import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor07

/-!
# Byparts, helper: the hypotheses `hΛ`, `hΛd` of `haar_slice`

On the slice of a link `e'` of `bY` (with `K0 ≠ 0`, `|X| < 3σ`), `Λ` is `C¹` and
`|s∂_vΛ + ⟨P_{e'}, v⟩| ≤ η + sC‖∇_{e'}Υ(U_X)‖`, where `η` collects the four error terms of the note
(Step 2): `S - S̄` (Statement 2.17(b)), the termwise comparison of `S̄` at `Ã_X` and `A_X` (6.4(c),
(e.everyfield)), `Ē` (6.4(b)) and the Taylor remainder (6.5).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem abs_le_of_enorm_le {x a : ℝ} (h : ‖x‖ₑ ≤ ENNReal.ofReal a) : |x| ≤ max a 0 := by
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- The termwise comparison of the derivatives of `S̄` at two fields which agree on `Y`. -/
theorem sbar_term_le {d : Decomp (Torus (F.side m)) N} {c' C' : ℝ}
    (hTW : Data.TorusTermwise d (SbE F m hm1.prev S.s)) (hEF : EveryFieldAt c' C' (F.βs m) d)
    {A₁ A₂ : Field (Torus (F.side m)) (Lie N)} {Y : Set (Link (Torus (F.side m)))}
    (hY : ∀ f ∈ Y, A₁ f = A₂ f) {e : Link (Torus (F.side m))} {R' : ℝ} (hR' : 0 ≤ R')
    (hfar : ∀ f, f ∉ Y → R' ≤ (ldist e f : ℝ)) {v : Lie N} (hv : ‖v‖ ≤ 1) :
    |dirDeriv (SbE F m hm1.prev S.s) A₁ ![e] ![v] - dirDeriv (SbE F m hm1.prev S.s) A₂ ![e] ![v]| ≤
      2 * max (C' * F.βs m ^ C' * Real.exp (-(c' * R') / (1 + Real.log (F.βs m) ^ 2))) 0 := by
  have h1 := (hTW.2.2.2 1 le_rfl (by norm_num) A₁ ![e] ![v]).2
  have h2 := (hTW.2.2.2 1 le_rfl (by norm_num) A₂ ![e] ![v]).2
  have h := Lib.Taylor.enorm_formalDeriv_sub_le d hY hfar hv h1 h2
  set a := C' * F.βs m ^ C' * Real.exp (-(c' * R') / (1 + Real.log (F.βs m) ^ 2))
  have hb : ∀ A, everyFieldSum d A e R' 0 ≤ ENNReal.ofReal (max a 0) := fun A =>
    (hEF.2 A e R' hR' 0 (by simp)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have h3 : ‖dirDeriv (SbE F m hm1.prev S.s) A₁ ![e] ![v] -
      dirDeriv (SbE F m hm1.prev S.s) A₂ ![e] ![v]‖ₑ ≤ ENNReal.ofReal (2 * max a 0) := by
    rw [two_mul, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    exact h.trans (add_le_add (hb _) (hb _))
  have := abs_le_of_enorm_le h3
  rwa [max_eq_left (by positivity)] at this

/-- The constant `η` of one link. -/
def etaL (CL M2 c' C' R' MB CT : ℝ) : ℝ :=
  S.s * CL * M2 + 2 * max (C' * F.βs m ^ C' * Real.exp (-(c' * R') / (1 + Real.log (F.βs m) ^ 2))) 0 +
    max MB 0 + CT * S.s * (3 * Lib.Misc.L7 S) ^ 2

/-- The hypotheses of Statement 6.5 used on one slice, at `r = 3L₇`. -/
def TaylorAt (H : HaarChart N) (CT : ℝ) : Prop :=
  ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
    (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 3 * Lib.Misc.L7 S) → (∀ f, ‖B f‖ ≤ 3 * Lib.Misc.L7 S) →
    (∀ (k : ℕ) (es : Fin k → FreeT K.b (F.side m)) (Xs : Fin k → Lie N),
      ContDiffAt ℝ 1 (fun t : Fin k → ℝ =>
        F.Ys m hm1 H S.s (A + ∑ i, t i • atLink (es i).1 (Xs i)) B) 0) ∧
    ∀ e, ¬ inTreeT K.b e → ∀ X : Lie N, ‖X‖ ≤ 1 →
      |dirDeriv (fun A' => F.Ys m hm1 H S.s A' B - F.Y0 m hm1 A' B) A ![e] ![X]| ≤
        CT * S.s * (3 * Lib.Misc.L7 S) ^ 2

theorem norm_Bfld_le3 (hL1 : 1 ≤ Real.log (F.βs m)) (V : F.Coarse m) (f : Link (Torus (F.side (m + 1)))) :
    ‖S.Bfld V f‖ ≤ 3 * Lib.Misc.L7 S := by
  have hD0 : 0 ≤ D := by linarith [S.six_le_D]
  refine (Lib.Graphs.norm_Bfld_le S V f).trans ?_
  have h1 := Real.rpow_le_rpow_of_exponent_le hL1 (show D ≤ 2 * D + 7 by linarith)
  have h2 : 0 ≤ Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_nonneg (by linarith) _
  unfold Lib.Misc.L7
  linarith

/-- **`Λ` is `C¹`** on the ball of radius `3σ`. -/
theorem lam_C1 (hN : 0 < N) (hc : LogRadius N c₁) (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V)
    (hχ : CutoffSpec χ₀) (hL1 : 1 ≤ Real.log (F.βs m)) (H : HaarChart N)
    (hl : ∀ X : Lie N, ContDiffAt ℝ 1 (Lib.Misc.logExp 1 X) 0)
    (hP : 1 ≤ m → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.energyAt m hm1.prev) Finset.univ)
    (hSb : SmoothSlices 6 (SbE F m hm1.prev S.s)) (hWt : SmoothSlices 6 (WtE F m hm1.prev S.s))
    {CT : ℝ} (hT : TaylorAt S H CT) (V : F.Coarse m) (U : F.Fine m)
    (hU : ∀ e, inTreeT K.b e → U e = 1) (e' : FreeT K.b (F.side m)) (hK : Lib.Graphs.K0 S U e'.1 ≠ 0)
    {X : Lie N} (hX : ‖X‖ ≤ 3 * (S.s * Lib.Misc.L7 S)) :
    ContDiffAt ℝ 1 (Lib.Taylor.sl (fun A => F.Ys m hm1 H S.s A (S.Bfld V)) (Lib.Misc.Ahat S U) e'.1) (S.s⁻¹ • X) ∧
      ContDiffAt ℝ 1 (Lam S H U (Lib.Misc.Ahat S U) e'.1 (S.Bfld V)) X := by
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hb := AX_bounds3 S hN hc hχ hL U hU e' hK hX
  have c3 : ContDiffAt ℝ 1 (Lib.Taylor.sl (fun A => F.Ys m hm1 H S.s A (S.Bfld V)) (Lib.Misc.Ahat S U) e'.1)
      (S.s⁻¹ • X) :=
    Lib.Taylor.contDiffAt_sl fun k Xs =>
      (hT _ (S.Bfld V) hb.1 hb.2 (norm_Bfld_le3 S hL1 V)).1 k (fun _ => e') Xs
  exact ⟨c3, lam_contDiffAt S H U (Lib.Misc.Ahat S U) e'.1 (S.Bfld V) X
    (contDiffAt_energy_UX S hN hc hlog hl hP hSb U e'.1 X)
    (Lib.Taylor.contDiffAt_sl_of_smoothSlices (by norm_num) hWt _ _ _) c3⟩

/-- **The logarithmic derivative of the weight** on the slice. -/
theorem lam_deriv_le (hN : 0 < N) (hE : Facts.Calc.ExpBoundsStmt N) (hc : LogRadius N c₁)
    (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V)
    (hχ : CutoffSpec χ₀) (hL1 : 1 ≤ Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N)
    (hrc : 3 * (S.s * Lib.Misc.L7 S) < c₁) {CL : ℝ}
    (hCL : ∀ X : Lie N, ContDiffAt ℝ 1 (Lib.Misc.logExp 1 X) 0 ∧ ‖fderiv ℝ (Lib.Misc.logExp 1 X) 0‖ ≤ CL)
    (hP : 1 ≤ m → IsCk 6 (F.Upsilon m hm1.prev) Finset.univ ∧
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.energyAt m hm1.prev) Finset.univ)
    {M2 : ℝ} (hM2 : ∀ U (e : Link (Torus (F.side m))) (X : Lie N), ‖X‖ ≤ 1 →
      |mixedDeriv (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (fun _ : Fin 1 => atLink e X) U| ≤
        M2)
    {d : Decomp (Torus (F.side m)) N} (hTW : Data.TorusTermwise d (SbE F m hm1.prev S.s))
    {c' C' : ℝ} (hEF : EveryFieldAt c' C' (F.βs m) d) (hWt : SmoothSlices 6 (WtE F m hm1.prev S.s))
    {D' MB : ℝ} (hD' : 0 ≤ D') (hEb : SmoothSlices 6 (EbE F m hm1.prev S.s))
    (hMB : normD (EbE F m hm1.prev S.s) (F.βs m) D' ≤ ENNReal.ofReal MB)
    (hrD : 3 * Lib.Misc.L7 S ≤ Real.log (F.βs m) ^ D') {CT : ℝ} (hT : TaylorAt S H CT)
    (V : F.Coarse m) (U : F.Fine m) (hU : ∀ e, inTreeT K.b e → U e = 1)
    (e' : FreeT K.b (F.side m)) {R' : ℝ} (hR' : 0 ≤ R')
    (hfar : ∀ f, ¬ LinkOfCellsT (F.side_succ hm1) S.o S.RY f → R' ≤ (ldist e'.1 f : ℝ))
    (hK : Lib.Graphs.K0 S U e'.1 ≠ 0) (v : Lie N) (hv : ‖v‖ ≤ 1) {X : Lie N} (hX : ‖X‖ < 3 * (S.s * Lib.Misc.L7 S)) :
    |S.s * fderiv ℝ (Lam S H U (Lib.Misc.Ahat S U) e'.1 (S.Bfld V)) X v +
        inner ℝ (Pf F m hm1 (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X) (S.Bfld V) e'.1) v| ≤
      etaL S CL M2 c' C' R' MB CT +
        S.s * CL * ‖lieGrad (F.Upsilon m hm1.prev) (Lib.Graphs.UX U e'.1 X) e'.1‖ := by
  have hs := Lib.Graphs.s_pos S
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hXc : ‖X‖ < c₁ := by linarith
  have hSb : SmoothSlices 6 (SbE F m hm1.prev S.s) := hTW.2.1
  have hb := AX_bounds3 S hN hc hχ hL U hU e' hK hX.le
  have c3 := (lam_C1 S hN hc hlog hχ hL1 H (fun X => (hCL X).1) (fun h => (hP h).2) hSb hWt hT V U hU
    e' hK hX.le).1
  have dM := differentiableAt_mslice_SSbar S hE hc habs hlog hP hSb U e'.1 hXc
  have d5' : DifferentiableAt ℝ (Lib.Taylor.sl (fun A => F.Y0 m hm1 A (S.Bfld V)) (Lib.Misc.Ahat S U) e'.1)
      (S.s⁻¹ • X) :=
    ((Lib.Taylor.contDiff_Y0 F m hm1 (S.Bfld V)).comp (contDiff_update 1 (Lib.Misc.Ahat S U) e'.1)).differentiable
      one_ne_zero _
  have key := lam_deriv_split hN hc S H U (Lib.Misc.Ahat S U) (Atil S hlog U) e'.1 (S.Bfld V)
    (exp_Atil S hc hlog U e'.1) X (differentiableAt_mslice_Upsilon (hm1 := hm1) (fun h => (hP h).1) _ _) dM
    (Lib.Taylor.differentiableAt_sl_of_smoothSlices (by norm_num) hSb _ _ _)
    (Lib.Taylor.differentiableAt_sl_of_smoothSlices (by norm_num) hWt _ _ _)
    (Lib.Taylor.differentiableAt_sl_of_smoothSlices (by norm_num) hEb _ _ _)
    (c3.differentiableAt one_ne_zero) d5' ((hCL X).1.differentiableAt one_ne_zero) (hCL X).2 v hv
  rw [Lib.Taylor.dirDeriv_Y0 F m hm1] at key
  have b2 : ‖fderiv ℝ (Lib.Taylor.mslice (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U)
      (Lib.Graphs.UX U e'.1 X) e'.1) 0‖ ≤ M2 :=
    Lib.Taylor.norm_fderiv_mslice_le dM ((abs_nonneg _).trans (hM2 U e'.1 0 (by simp)))
      fun Y hY => hM2 _ _ Y hY
  have b3 := sbar_term_le S hTW hEF (Y := {f | LinkOfCellsT (F.side_succ hm1) S.o S.RY f})
    (fun f hf => Atil_eq S hχ hL hbig hlog U e'.1 hK hf X) hR' (fun f hf => hfar f hf) hv
  have b4 : |dirDeriv (EbE F m hm1.prev S.s) (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X) ![e'.1] ![v]| ≤
      max MB 0 :=
    abs_le_of_enorm_le ((Lib.Taylor.enorm_dirDeriv_le_normD hD' (fun e => (hb.2 e).trans hrD) e'.1 hv).trans hMB)
  have b5 := (hT _ (S.Bfld V) hb.1 hb.2 (norm_Bfld_le3 S hL1 V)).2 e'.1 e'.2 v hv
  have hsCL : 0 ≤ S.s * CL := mul_nonneg hs.le ((norm_nonneg (fderiv ℝ (Lib.Misc.logExp 1 (0 : Lie N)) 0)).trans (hCL 0).2)
  have b2' := mul_le_mul_of_nonneg_left b2 hsCL
  unfold Pf
  unfold etaL
  linarith

end YMFlow.M1.Byparts
