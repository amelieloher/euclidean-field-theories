module

public import YMFlow.M1.Proofs.Byparts.SliceMain
public import YMFlow.M1.Proofs.Byparts.WeightHyp
public import YMFlow.M1.Proofs.Byparts.Exponent
public import YMFlow.M1.Statements.Large
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor02

/-!
# Byparts, helper: the pieces of `Λ` on the slice of one link

A global logarithm `Ã` of `U` (`Atil`): `exp(sÃ_X) = U_X` for every `X`, and `Ã = Â` on the links of
`bY` if the other cut-off factors do not vanish. The smoothness of the pieces of `Λ`: `H_m` and `Υ`
from Statement 5.7 for `m ≥ 1`; at the level `0`, `Υ = 0`, `S̄ = S` and `H = S + const`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- At the level `0`, `Υ = 0`: `H_0` is Wilson's energy and `S_0 = β(W - W(1))`. -/
theorem Upsilon_zero (h : F.Def 0) (U : Field (Torus (F.side 0)) (SU N)) : F.Upsilon 0 h U = 0 := by
  simp only [Flow.Upsilon, Flow.S, Flow.Wt, Flow.Em_zero, Flow.energyAt, wilsonEnergy, Flow.adm,
    F.data0_W]
  ring

open Classical in
/-- A logarithm of `U` at every link, divided by `s`. -/
def Atil (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V) (U : F.Fine m) :
    Field (Torus (F.side m)) (Lie N) := fun e =>
  S.s⁻¹ • (if absSU (U e) < c₁ then logSU (U e) else Classical.choose (hlog (U e)))

theorem exp_Atil (hc : LogRadius N c₁) (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V) (U : F.Fine m)
    (e' : Link (Torus (F.side m))) (X : Lie N) :
    expField (S.s • Lib.Graphs.AX (F := F) S.s (Atil S hlog U) e' X) = Lib.Graphs.UX U e' X := by
  have hs := Lib.Graphs.s_pos S
  funext g
  by_cases he : g = e'
  · subst he
    simp [Lib.Graphs.AX, Lib.Graphs.UX, expField, smul_smul, mul_inv_cancel₀ hs.ne']
  · simp only [expField, Lib.Graphs.AX, Lib.Graphs.UX, Pi.smul_apply, Function.update_of_ne he, Atil, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]
    split_ifs with h
    · exact (hc.2.2.1 _ h).2.1
    · exact Classical.choose_spec (hlog _)

/-- `Ã = Â` on the links of `bY` (if `K0 ≠ 0`). -/
theorem Atil_eq (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V) (U : F.Fine m) (e' : Link (Torus (F.side m)))
    (hK : Lib.Graphs.K0 S U e' ≠ 0) {g : Link (Torus (F.side m))}
    (hg : LinkOfCellsT (F.side_succ hm1) S.o S.RY g) (X : Lie N) :
    Lib.Graphs.AX (F := F) S.s (Atil S hlog U) e' X g = Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X g := by
  have hs := Lib.Graphs.s_pos S
  by_cases he : g = e'
  · subst he; simp [Lib.Graphs.AX]
  · simp only [Lib.Graphs.AX, Function.update_of_ne he]
    have h1 := Lib.Graphs.norm_Ahat_lt_of_K0 S hχ hL hK g he
    by_cases hlt : absSU (U g) < c₁
    · simp [Lib.Misc.Ahat, Atil, hg, hlt]
    · exfalso
      simp only [Lib.Misc.Ahat, hg, if_true, hlt, if_false, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hs, S.Xstar_norm, mul_one] at h1
      linarith

/-- The additive slice of `G` at `U` is the slice of `A ↦ G(exp(sA))` at `Ã`. -/
theorem aslice_eq (hc : LogRadius N c₁) (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V)
    (G : F.Fine m → ℝ) (U : F.Fine m) (e' : Link (Torus (F.side m))) :
    Lib.Taylor.aslice G U e' S.s = Lib.Taylor.sl (fun A => G (expField (S.s • A))) (Atil S hlog U) e' := by
  have hs := Lib.Graphs.s_pos S
  funext a
  have h := exp_Atil S hc hlog U e' (S.s • a)
  have h2 : Lib.Graphs.AX (F := F) S.s (Atil S hlog U) e' (S.s • a) = Function.update (Atil S hlog U) e' a := by
    simp [Lib.Graphs.AX, smul_smul, inv_mul_cancel₀ hs.ne']
  rw [h2] at h
  simp only [Lib.Taylor.aslice, Lib.Taylor.sl, h]
  rfl

theorem logExp_C1 (hE : Facts.Calc.ExpBoundsStmt N) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ X : Lie N,
      ContDiffAt ℝ 1 (Lib.Misc.logExp 1 X) 0 ∧ ‖fderiv ℝ (Lib.Misc.logExp 1 X) 0‖ ≤ CL := by
  obtain ⟨C, hC0, hC⟩ := Lib.Taylor.exists_C_logExp hE
  obtain ⟨C', -, hC'⟩ := (hE.2 1 le_rfl).2
  refine ⟨C, hC0, fun X => ⟨?_, by simpa using (hC 1 one_pos le_rfl X).2⟩⟩
  have h := (hC' 1 one_pos le_rfl X).1
  unfold Lib.Misc.logExp
  exact_mod_cast h

/-- `X ↦ H_m(U_X)` is `C¹`. -/
theorem contDiffAt_energy_UX (hN : 0 < N) (hc : LogRadius N c₁)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V)
    (hl : ∀ X : Lie N, ContDiffAt ℝ 1 (Lib.Misc.logExp 1 X) 0)
    (hP : 1 ≤ m → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.energyAt m hm1.prev) Finset.univ)
    (hSb : SmoothSlices 6 (SbE F m hm1.prev S.s)) (U : F.Fine m) (e' : Link (Torus (F.side m)))
    (X : Lie N) : ContDiffAt ℝ 1 (fun X' => F.energyAt m hm1.prev (Lib.Graphs.UX U e' X')) X := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have heq : (fun X' => F.energyAt 0 hm1.prev (Lib.Graphs.UX U e' X')) = fun X' =>
        Lib.Taylor.sl (SbE F 0 hm1.prev S.s) (Atil S hlog U) e' (S.s⁻¹ • X') +
          (F.energyAt 0 hm1.prev 1 - F.S 0 hm1.prev 1) := by
      funext X'
      have h1 := Upsilon_zero hm1.prev (Lib.Graphs.UX U e' X')
      have h2 : Lib.Taylor.sl (SbE F 0 hm1.prev S.s) (Atil S hlog U) e' (S.s⁻¹ • X') =
          F.Sbar 0 hm1.prev (Lib.Graphs.UX U e' X') := by
        rw [← exp_Atil S hc hlog U e' X']; rfl
      rw [h2, Flow.Sbar_zero]
      simp only [Flow.Upsilon] at h1
      linarith
    rw [heq]
    exact ((Lib.Taylor.contDiffAt_sl_of_smoothSlices (by norm_num) hSb _ e' _).comp X
      (contDiffAt_id.const_smul _)).add contDiffAt_const
  · have hG := hP hm
    have h := Lib.Taylor.contDiffAt_aslice hN hc U e' 1 X
      (Lib.Taylor.contDiffAt_mslice_of_isCk (by exact_mod_cast le_top) hG _ e') (hl X)
    have heq : Lib.Taylor.aslice (F.energyAt m hm1.prev) U e' 1 = fun X' => F.energyAt m hm1.prev (Lib.Graphs.UX U e' X') := by
      funext X'; simp [Lib.Taylor.aslice, Lib.Graphs.UX]
    rwa [heq] at h

/-- The multiplicative slice of `Υ` is differentiable. -/
theorem differentiableAt_mslice_Upsilon
    (hP : 1 ≤ m → IsCk 6 (F.Upsilon m hm1.prev) Finset.univ) (U : F.Fine m)
    (e : Link (Torus (F.side m))) : DifferentiableAt ℝ (Lib.Taylor.mslice (F.Upsilon m hm1.prev) U e) 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : Lib.Taylor.mslice (F.Upsilon 0 hm1.prev) U e = fun _ => 0 := by
      funext Y; exact Upsilon_zero hm1.prev _
    rw [this]; exact differentiableAt_const _
  · exact (Lib.Taylor.contDiffAt_mslice_of_isCk (by norm_num) (hP hm) U e).differentiableAt one_ne_zero

/-- The multiplicative slice of `S - S̄` at `U_X` is differentiable. -/
theorem differentiableAt_mslice_SSbar (hE : Facts.Calc.ExpBoundsStmt N)
    (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V)
    (hP : 1 ≤ m → IsCk 6 (F.Upsilon m hm1.prev) Finset.univ ∧
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.energyAt m hm1.prev) Finset.univ)
    (hSb : SmoothSlices 6 (SbE F m hm1.prev S.s)) (U : F.Fine m) (e' : Link (Torus (F.side m)))
    {X : Lie N} (hX : ‖X‖ < c₁) :
    DifferentiableAt ℝ (Lib.Taylor.mslice (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (Lib.Graphs.UX U e' X) e') 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : Lib.Taylor.mslice (fun U => F.S 0 hm1.prev U - F.Sbar 0 hm1.prev U) (Lib.Graphs.UX U e' X) e' = fun _ => 0 := by
      funext Y; simp [Lib.Taylor.mslice, Flow.Sbar_zero]
    rw [this]; exact differentiableAt_const _
  · have hs := Lib.Graphs.s_pos S
    have h1 := (Lib.Taylor.contDiffAt_mslice_of_isCk (by norm_num) (hP hm).1 (Lib.Graphs.UX U e' X) e').differentiableAt
      one_ne_zero
    have h2 := (Lib.Taylor.contDiffAt_mslice_of_isCk (by exact_mod_cast le_top) (hP hm).2 (Lib.Graphs.UX U e' X)
      e').differentiableAt one_ne_zero
    have hg : DifferentiableAt ℝ (Lib.Taylor.aslice (F.Sbar m hm1.prev) U e' S.s) (S.s⁻¹ • X) := by
      rw [aslice_eq S hc hlog]
      exact Lib.Taylor.differentiableAt_sl_of_smoothSlices (by norm_num) hSb _ e' _
    have h3 := Lib.Taylor.differentiableAt_mslice hE hc habs U e' hs (S.s⁻¹ • X)
      (by rwa [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]) hg
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h3
    have heq : Lib.Taylor.mslice (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (Lib.Graphs.UX U e' X) e' = fun Y =>
        Lib.Taylor.mslice (F.Upsilon m hm1.prev) (Lib.Graphs.UX U e' X) e' Y + Lib.Taylor.mslice (F.energyAt m hm1.prev) (Lib.Graphs.UX U e' X) e' Y -
          Lib.Taylor.mslice (F.Sbar m hm1.prev) (Function.update U e' (expSU X)) e' Y +
          (F.S m hm1.prev 1 - F.energyAt m hm1.prev 1) := by
      funext Y
      simp only [Lib.Taylor.mslice, Flow.Upsilon, Lib.Graphs.UX]
      ring
    rw [heq]
    exact ((h1.add h2).sub h3).add_const _

/-- The bounds of `A_X` on the ball of radius `3σ`. -/
theorem AX_bounds3 (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m)) (U : F.Fine m) (hU : ∀ e, inTreeT K.b e → U e = 1)
    (e' : FreeT K.b (F.side m)) (hK : Lib.Graphs.K0 S U e'.1 ≠ 0) {X : Lie N}
    (hX : ‖X‖ ≤ 3 * (S.s * Lib.Misc.L7 S)) :
    (∀ e, inTreeT K.b e → Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X e = 0) ∧
      ∀ e, ‖Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X e‖ ≤ 3 * Lib.Misc.L7 S := by
  have hs := Lib.Graphs.s_pos S
  refine ⟨fun e he => ?_, fun e => ?_⟩
  · have hne : e ≠ e'.1 := fun h => e'.2 (h ▸ he)
    simp [Lib.Graphs.AX, Function.update_of_ne hne, Lib.Graphs.Ahat_tree S hN hc hU e he]
  · by_cases hne : e = e'.1
    · subst hne
      simp only [Lib.Graphs.AX, Function.update_self, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
      rw [inv_mul_le_iff₀ hs]; linarith
    · simp only [Lib.Graphs.AX, Function.update_of_ne hne]
      linarith [(Lib.Graphs.norm_Ahat_lt_of_K0 S hχ hL hK e hne).le, Lib.Graphs.L7_pos S hL]

end YMFlow.M1.Byparts
