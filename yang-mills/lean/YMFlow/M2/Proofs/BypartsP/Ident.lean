module

public import YMFlow.M2.Proofs.BypartsP.Link
public import YMFlow.M2.Statements.OneStep
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Taylor.Taylor07

/-!
# BypartsP, helper (adapted from M1 Byparts): the left side as a sum over the free links

Almost surely under `P̃_V` the gauge-fixed field `U'` is one on the tree (Statement 6.7(d)), so `Â(U')`
vanishes on the tree, `f(Â, B) = f_z(Â)` with `f_z = f(zeroTree ·, B)`, the same for the coordinate
gradients at the free links, and `Â_e - (J^Λ B)_e = Σ_{e'} Γ^Λ(e,e') P_{e'}` (`sum_gamma_Pfield`, for the
kernel `K = (W 0).kernel` of the data). Hence, with `P̃_{e'} = P_{e'} + ∂_{e'}(Σ_j s^jY_j + 𝓡)`,
`⟨(A - JB)_e f⟩ - Σ_{e'} Γ(e,e')⟨∂_{e'}f - f ∂_{e'}(Σ_j s^jY_j + 𝓡)⟩ = Σ_{e'} Γ(e,e') 𝓔_V[Ψ_{e'}(U')]`, and the
averages are genuine (`AvgIntegrable`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `P̃_{e'}(A) = P_{e'}(A, B) + ∂_{e'}Y(A)` for the kernel `Kk` and a function `Y` of the fine field. -/
def Ptil (Kk : Kern) (Y : Field (Torus (F.side m)) (Lie N) → ℝ) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (e' : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N)) : Lie N :=
  Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk A B e' + coordGrad Y A e'

theorem continuous_Ptil {Kk : Kern} {Y : Field (Torus (F.side m)) (Lie N) → ℝ} (hY : ContDiff ℝ 1 Y)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (e' : Link (Torus (F.side m))) :
    Continuous (Ptil (F := F) (m := m) Kk Y B e') :=
  (Lib.Taylor.continuous_Pfield B e').add (Lib.Misc.continuous_coordGrad hY e')

/-- The pointwise identity at a field which vanishes on the tree. -/
theorem pointwise_eq (Kk : Kern) (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) Kk).PosDef)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (e : FreeT K.b (F.side m)) (r : ℝ)
    {A : Field (Torus (F.side m)) (Lie N)} (hA : ∀ e, inTreeT K.b e → A e = 0) :
    r • (f A B • (A e.1 - applyJT (jmapT K.params (F.side (m + 1)) (F.side m) Kk) B e.1)) =
      ∑ e' : FreeT K.b (F.side m),
        gammaT K.params (F.side (m + 1)) (F.side m) Kk e.1 e'.1 •
          (r • (Lib.Misc.fz K.b f B A • Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk A B e'.1)) := by
  have h1 := Lib.Taylor.sum_gamma_Pfield hPD A B hA e
  have h2 : f A B = Lib.Misc.fz K.b f B A := by simp only [Lib.Misc.fz, Lib.Graphs.zeroTree_eq_self hA]
  rw [h2]
  unfold applyJT
  rw [← h1, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [smul_comm (Lib.Misc.fz K.b f B A), smul_comm r]

/-- **The left side as a sum over the free links**, and the averages are genuine. -/
theorem lhs_eq (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (Kk : Kern)
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) Kk).PosDef)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (Y : Field (Torus (F.side (m + 1))) (Lie N) → Field (Torus (F.side m)) (Lie N) → ℝ)
    (V : F.Coarse m) (hg : ContDiff ℝ 1 (Lib.Misc.fz K.b f (S.Bfld V))) (hY : ContDiff ℝ 1 (Y (S.Bfld V)))
    (e : FreeT K.b (F.side m)) :
    let g₁ : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → Lie N :=
      fun A B => f A B • (A e.1 - applyJT (jmapT K.params (F.side (m + 1)) (F.side m) Kk) B e.1)
    let g₂ : FreeT K.b (F.side m) → Field (Torus (F.side m)) (Lie N) →
        Field (Torus (F.side (m + 1))) (Lie N) → Lie N := fun e' A B =>
      coordGrad (fun A' => f A' B) A e'.1 - f A B • coordGrad (Y B) A e'.1
    (M2.AvgIntegrable S g₁ V ∧ ∀ e' : FreeT K.b (F.side m), M2.AvgIntegrable S (g₂ e') V) ∧
    S.avg g₁ V - ∑ e' : FreeT K.b (F.side m),
        gammaT K.params (F.side (m + 1)) (F.side m) Kk e.1 e'.1 • S.avg (g₂ e') V =
      ∑ e' : FreeT K.b (F.side m), gammaT K.params (F.side (m + 1)) (F.side m) Kk e.1 e'.1 •
        ∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (Ptil (F := F) Kk (Y (S.Bfld V)) (S.Bfld V) e'.1) e'.1
          (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V) := by
  intro g₁ g₂
  set B := S.Bfld V
  set Γ := gammaT K.params (F.side (m + 1)) (F.side m) Kk
  have hz : ∀ᵐ p ∂(F.condLaw m hm1 V), ∀ e, inTreeT K.b e → Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1) e = 0 :=
    (Lib.Resolvent.ae_treeOne S hD V).mono fun p hp e he => Lib.Graphs.Ahat_tree S hN hc hp e he
  have hX : ∀ e' : FreeT K.b (F.side m), Integrable (fun p => Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
      (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) •
        Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) B e'.1))
      (F.condLaw m hm1 V) :=
    fun e' => Lib.Graphs.integrable_chi_comp S hA hc hχ hL V
      (h := fun A => Lib.Misc.fz K.b f B A • Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk A B e'.1)
      (hg.continuous.smul (Lib.Taylor.continuous_Pfield _ _))
  have hY1 : ∀ e' : FreeT K.b (F.side m), Integrable (fun p => Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
      coordGrad (Lib.Misc.fz K.b f B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1) (F.condLaw m hm1 V) :=
    fun e' => Lib.Graphs.integrable_chi_comp S hA hc hχ hL V
      (h := fun A => coordGrad (Lib.Misc.fz K.b f B) A e'.1) (Lib.Misc.continuous_coordGrad hg e'.1)
  have hY2 : ∀ e' : FreeT K.b (F.side m), Integrable (fun p => Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
      (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) • coordGrad (Y B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1))
      (F.condLaw m hm1 V) :=
    fun e' => Lib.Graphs.integrable_chi_comp S hA hc hχ hL V
      (h := fun A => Lib.Misc.fz K.b f B A • coordGrad (Y B) A e'.1)
      (hg.continuous.smul (Lib.Misc.continuous_coordGrad hY e'.1))
  -- the integrand of `g₁`
  have h1e : (fun p => S.chi p.1 V • g₁ (S.Afld p.1 V) B) =ᵐ[F.condLaw m hm1 V] fun p =>
      ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 • (Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
        (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) •
          Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) B e'.1)) :=
    hz.mono fun p hp => pointwise_eq Kk hPD f B e (Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1)) hp
  have hsum : Integrable (fun p => ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 •
      (Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) •
        Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) B e'.1)))
      (F.condLaw m hm1 V) :=
    integrable_finsetSum _ fun e' _ => (hX e').smul (Γ e.1 e'.1)
  -- the integrand of `g₂ e'`
  have h2e : ∀ e' : FreeT K.b (F.side m), (fun p => S.chi p.1 V • g₂ e' (S.Afld p.1 V) B) =ᵐ[F.condLaw m hm1 V]
      fun p => Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • coordGrad (Lib.Misc.fz K.b f B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1 -
        Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
          (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) • coordGrad (Y B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1) :=
    fun e' => hz.mono fun p hp => by
      show Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • (coordGrad (fun A' => f A' B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1 -
        f (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) B • coordGrad (Y B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1) = _
      rw [Lib.Misc.coordGrad_fz f B hp e', smul_sub]
      congr 3
      simp only [Lib.Misc.fz, Lib.Graphs.zeroTree_eq_self hp]
  refine ⟨⟨hsum.congr h1e.symm, fun e' => ((hY1 e').sub (hY2 e')).congr (h2e e').symm⟩, ?_⟩
  have h1 : S.avg g₁ V = ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 • ∫ p, Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
      (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) •
        Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) B e'.1)
        ∂(F.condLaw m hm1 V) := by
    unfold EventSetting.avg
    refine (integral_congr_ae h1e).trans ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun e' _ => integral_smul _ _
    · intro e' _
      have := (hX e').smul (Γ e.1 e'.1)
      rw [Pi.smul_def] at this
      exact this
  have h2 : ∀ e' : FreeT K.b (F.side m), S.avg (g₂ e') V =
      ∫ p, Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • coordGrad (Lib.Misc.fz K.b f B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1
        ∂(F.condLaw m hm1 V) -
      ∫ p, Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
          (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) • coordGrad (Y B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1)
        ∂(F.condLaw m hm1 V) := fun e' => by
    unfold EventSetting.avg
    rw [integral_congr_ae (h2e e'), integral_sub (hY1 e') (hY2 e')]
  rw [h1]
  simp_rw [h2]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← smul_sub]
  congr 1
  have hpt : (fun p : F.Fine m × Ω (F.side (m + 1)) => PsiL S (Lib.Misc.fz K.b f B) (Ptil (F := F) Kk (Y B) B e'.1) e'.1 (Lib.Misc.Uprime S V p.1)) =
      fun p : F.Fine m × Ω (F.side (m + 1)) => Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) •
          Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) B e'.1) -
        (Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • coordGrad (Lib.Misc.fz K.b f B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1 -
          Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
            (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) • coordGrad (Y B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1)) :=
    funext fun p => by
      simp only [PsiL, Ptil, smul_sub, smul_add]
      abel
  have hY12 : Integrable (fun p : F.Fine m × Ω (F.side (m + 1)) =>
      Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • coordGrad (Lib.Misc.fz K.b f B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1 -
        Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
          (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) • coordGrad (Y B) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1))
      (F.condLaw m hm1 V) := (hY1 e').sub (hY2 e')
  rw [hpt, integral_sub (hX e') hY12, integral_sub (hY1 e') (hY2 e')]

end YMFlow.M2.Proofs.BypartsP
