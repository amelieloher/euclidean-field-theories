module

public import YMFlow.M2.Proofs.TorusMoment.EFinal
public import YMFlow.M2.Proofs.TorusMoment.TorW
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Taylor.Taylor26
import YMFlow.Lib.Taylor.Taylor27
import YMFlow.Lib.Taylor.Taylor35

/-!
# `ā_m = β_m (moment of K^W) + (moment of the E part)`

By p.composed `cgm_m(1) = Hess H_m(1)`, and near the flat field `H_m = β_m W + Σ_X E_X + const`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

variable {L : ℕ+} {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem card_lieIdx_ne (hN : 2 ≤ N) : (Fintype.card (LieIdx N) : ℝ) ≠ 0 := by
  simp only [Fintype.card_fin]
  exact Lib.Resolvent.finrank_Lie_ne_zero hN

/-- The blocks of `D²Ψ(0)` split into the `W` part and the `E` part. -/
theorem blockScalar_split (hN : 2 ≤ N) (d : AdmissibleData N c C Cj L α H) {c' : ℝ} {Cj' : ℕ → ℝ}
    (W' : LocalTerms N c' Cj') (hW' : ∀ U : Field (Torus L) (SU N), W'.onTorus U = d.W.onTorus U)
    (e f : Link (Torus L)) :
    blockScalar (fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiS d) 0 ![B, B]) e f =
      α * perKern L L W'.kernel e f + blockScalar (fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0 ![B, B]) e f := by
  have hfun : (fun A : Field (Torus L) (Lie N) => d.W.onTorus (expField A)) =
      fun A => W'.onTorus (expField A) := by funext A; rw [hW']
  have hW := Lib.OneStep.psi_contDiffAt_zero d.W L (n := 2)
  have hT : iteratedFDeriv ℝ 2 (Lib.Taylor.psiS d) 0 =
      α • iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => d.W.onTorus (expField A)) 0 +
        iteratedFDeriv ℝ 2 (Lib.Taylor.psiE d) 0 := by
    have e1 : Lib.Taylor.psiS d = (fun A => α • d.W.onTorus (expField A)) + Lib.Taylor.psiE d := by
      funext A; simp [Lib.Taylor.psiS, Lib.Taylor.psiE, smul_eq_mul]
    rw [e1, iteratedFDeriv_add_apply (hW.const_smul α) (Lib.Taylor.contDiffAt_psiE d),
      iteratedFDeriv_const_smul_apply' hW]
  rw [Lib.Taylor.blockScalar_hess (Lib.Taylor.contDiffAt_psiS d), Lib.Taylor.blockScalar_hess (Lib.Taylor.contDiffAt_psiE d), hT]
  simp only [add_apply, smul_apply, hfun,
    Lib.OneStep.psi_hess_atLink, Lib.Taylor.inner_basis_self, mul_one, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
  congr 1
  rw [inv_mul_cancel_left₀ (card_lieIdx_ne hN)]

/-- **The split of `ā_m`.** -/
theorem abar_split (hComp : _root_.YMFlow.M2.Composed.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    {c' : ℝ} {Cj' : ℕ → ℝ} (W' : LocalTerms N c' Cj')
    (hW' : ∀ U : Field (Torus (F.side m)) (SU N), W'.onTorus U = (F.adm m hm).W.onTorus U) :
    F.abar m hm = F.βs m * torMom W'.kernel (F.side m) +
      -(1 / 2) * ∑ x : Pt (Torus (F.side m)), ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 *
        blockScalar (fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiE (F.adm m hm)) 0 ![B, B])
          ((0 : Pt (Torus (F.side m))), (1 : Dir)) (x, 1) := by
  have hcgm : F.cgm m hm 1 = fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiS (F.adm m hm)) 0 ![B, B] := by
    funext B
    rw [hComp.2.1 F m hm 1 B]
    exact Lib.Taylor.vHess_eq_psiS K.two_le_N K.c_pos (F.adm m hm) B
  unfold Flow.abar torMom
  rw [hcgm]
  simp only [blockScalar_split K.two_le_N (F.adm m hm) W' hW', mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

end YMFlow.M2.Proofs.TorusMoment
