module

public import YMFlow.M1.Proofs.Backstep.OnU
public import YMFlow.M1.Statements.Compare
import YMFlow.Lib.Misc.PJ1

/-!
# Backstep, helper: Statement 6.14 for the local polynomial `f` (Step 4 of the note)

By Statement 8.2, `f = (N²-1)^{-4}(P_X)_{loc}` is local at `{0}` with rate `ν` and degree at most
`4`, and `{0}` is admissible; Statement 6.14 then bounds `‖⟨f⟩ - E[f(J^ΛB + Z^Λ)]‖_{1,𝒰}`.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem T3_bound (hPZ : PolyZero.PartPoly N ε K) (hPL : PolyLocal.Stmt N ε K) {c₁ : ℝ}
    (hc : LogRadius N c₁) {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀) {ν : ℝ} (hν : 0 < ν) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) : ∃ A₀ : ℝ, 3 ≤ A₀ ∧
      ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ 10),
        S.o = 0 → (K.b : ℤ) * (2 * S.RY + 1) ≤ ((F.side m : ℕ) : ℤ) → A₀ ≤ F.βs m →
        ∀ P : Poly N 4, P.wnorm ν ≤ 1 →
        S.norm1U (fun V => S.avg (localEval (floc F m S.RY P)) V -
            F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V)) ≤
          ENNReal.ofReal (F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) := by
  obtain ⟨A₀, hA₀, hA⟩ := hPZ c₁ hc χ₀ hχ 10 (by norm_num) ν hν 4 ε₁ hε₁
  refine ⟨A₀, hA₀, fun F m hm1 S ho hside hαA P hP => ?_⟩
  have hcube : InCubeT S.o S.RY 0 := by
    rw [ho]
    refine ⟨0, fun α => by simp, ?_⟩
    funext α
    simp [proj]
  have hdist : (pdist (0 : Pt (Torus (F.side (m + 1)))) S.o : ℝ) ≤ Real.log (F.βs m) ^ 4 := by
    rw [ho]
    have h0 : pdist (0 : Pt (Torus (F.side (m + 1)))) 0 = 0 := by
      simp [pdist, CoordAbs.cabs]
    rw [h0, Nat.cast_zero]
    positivity
  have hXT : ∀ e ∈ Xfin K.b S.RY, ¬ inTree K.b e := fun e he => (mem_Xfin.1 he).2
  have hinj : Set.InjOn (projLink (F.side m)) (Xfin K.b S.RY : Set (Link ℤ)) :=
    (Lib.Misc.projLink_injOn_hat hside).mono fun e he => (mem_Xfin.1 he).1
  have hPX : (PX P (Lib.Misc.Xset K.b S.RY)).wnorm ν ≤ 1 := (wnorm_polyRestr_le P _ _ ν).trans hP
  have hvan : ∀ l es, (∃ i : Fin l, es i ∉ Xfin K.b S.RY) → (PX P (Lib.Misc.Xset K.b S.RY)).coef l es = 0 :=
    fun l es ⟨i, hi⟩ => PX_coef_out P _ ⟨i, fun h => hi (mem_Xfin.2 h)⟩
  obtain ⟨hadm, -, hloc, hdeg, -⟩ := hPL ν hν.le 4 F m hm1 c₁ hc χ₀ hχ 10 S hcube hdist
    (Xfin K.b S.RY) hXT hinj (PX P (Lib.Misc.Xset K.b S.RY)) hPX hvan
  exact hA F m hm1 S {0} (floc F m S.RY P) hαA hadm hdeg hloc

end YMFlow.M1.Backstep
