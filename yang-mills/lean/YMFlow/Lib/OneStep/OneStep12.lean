module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.OneStep.OneStep10
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor36
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Torus.Torus11

/-!
# YMFlow.Lib.OneStep.OneStep12

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.WKernel`
- `YMFlow.M2.Proofs.LaplaceRadius.WHess`
- `YMFlow.M1.Proofs.Data.Inst`
- `YMFlow.M1.Proofs.Data.WInst`
- `YMFlow.M1.Proofs.Normal.WTorus`
- `YMFlow.M2.Proofs.LaplaceRadius.Class`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem hessian_normLT_canon {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hW : W.a = canonicalWilsonTerm) (e e' : Link ℤ) (X' Y' : Lie N) :
    (normLT W).hessian e e' X' Y' = curlKern e e' * inner ℝ X' Y' := by
  rw [YMFlow.Lib.Taylor.hessian_normalize]
  have h1 : ∀ σ : PointSym, YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) * YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') *
      curlKern (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') = curlKern e e' := fun σ => by
    have h0 : Kern.pull (inversePointSym σ) curlKern e e' =
        YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) * YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') *
          curlKern (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e') := by
      simp only [Kern.pull, YMFlow.Lib.LatticeSym.sg_lk_inv]
      rfl
    rw [← h0]
    exact congrFun (congrFun (YMFlow.Lib.Resolvent.curlKern_symInv (inversePointSym σ)) e) e'
  simp only [hessian_canon W hW, ← mul_assoc, h1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : (Fintype.card PointSym : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem psi_iter (W : LocalTerms N c Cj) (L : ℕ+) {n : ℕ} (m : Fin n → Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ n (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0 m =
      derivX (torusSum W.a (L := L)) Finset.univ 1 n (fun i => YMFlow.Lib.Misc.iotaU L (m i)) := by
  have hc : ContDiffAt ℝ n (chart (torusSum W.a (L := L)) Finset.univ 1) (YMFlow.Lib.Misc.iotaU L 0) := by
    rw [map_zero]
    exact (YMFlow.Lib.Torus.isCk_torusSum W 1).of_le (WithTop.coe_le_coe.2 (by exact le_top))
  rw [psi_eq_chart, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (YMFlow.Lib.Misc.iotaU L) hc le_rfl, map_zero]
  rfl

theorem psi_contDiffAt_zero (W : LocalTerms N c Cj) (L : ℕ+) {n : ℕ} :
    ContDiffAt ℝ n (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0 := by
  have hc : ContDiffAt ℝ n (chart (torusSum W.a (L := L)) Finset.univ 1) (YMFlow.Lib.Misc.iotaU L 0) := by
    rw [map_zero]
    exact (YMFlow.Lib.Torus.isCk_torusSum W 1).of_le (WithTop.coe_le_coe.2 (by exact le_top))
  rw [psi_eq_chart]
  exact hc.comp 0 (YMFlow.Lib.Misc.iotaU L).contDiff.contDiffAt

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem supDeriv_shift_le (g : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hY : DependsOn g (Y : Set (Link ℤ))) (x : Pt ℤ) {l : ℕ}
    (hg : ∀ V : Field ℤ (SU N), ContDiffAt ℝ (l : WithTop ℕ∞) (chart g Y V) 0) :
    supDeriv (fun V : Field ℤ (SU N) => g (fun y => V (YMFlow.Lib.Misc.tl x y))) (shiftLinks x Y) l ≤
      supDeriv g Y l :=
  supDeriv_comp_le g Y hY (shiftLinks x Y) (YMFlow.Lib.Misc.tl x) (fun _ hy => YMFlow.Lib.Torus.shiftLinkMap_mem hy) hg

theorem coverTerms_cover {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (s : ℝ) :
    CoverTerms (W.coverDecomp s) 1 s
      (fun t => fun V : Field ℤ (SU N) => W.a t.2 (fun y => V (YMFlow.Lib.Misc.tl t.1 y)))
      (fun t => shiftLinks t.1 t.2) where
  term i A := by simp [termFn]; rfl
  supp i := rfl
  dep i := dependsOn_comp (W.a i.2) i.2 (W.dep i.2) (shiftLinks i.1 i.2) (YMFlow.Lib.Misc.tl i.1)
    (fun _ hy => YMFlow.Lib.Torus.shiftLinkMap_mem hy)
  smooth i U := contDiffAt_chart_comp (W.a i.2) i.2 (W.dep i.2) (shiftLinks i.1 i.2)
    (YMFlow.Lib.Misc.tl i.1) (fun _ hy => YMFlow.Lib.Torus.shiftLinkMap_mem hy)
    (fun V => (W.smooth i.2 V).of_le (by exact WithTop.coe_le_coe.2 le_top)) U

theorem Dsum_shift_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (x : Pt ℤ)
    (Y : Finset (Link ℤ)) (k : ℕ) :
    Dsum (fun V : Field ℤ (SU N) => W.a Y (fun y => V (YMFlow.Lib.Misc.tl x y))) (shiftLinks x Y) k ≤
      (k : ℝ≥0∞) * cNorm (W.a Y) Y k :=
  Dsum_le_mul _ _ k _ fun l hl => (supDeriv_shift_le (W.a Y) Y (W.dep Y) x
    (contDiffAt_of_isCk W Y · l)).trans (supDeriv_le_cNorm _ _ (Finset.mem_Icc.1 hl).2)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ}

theorem hol_translate_periodic (L : ℕ+) (U : Field (Torus L) (SU N)) (x : Pt (Torus L))
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    hol (translate (liftPt x) (periodic L U)) (((0 : Pt ℤ), ij) : Plaq ℤ) = hol U (x, ij) := by
  have h1 : ∀ i : Dir, proj L (unit i + liftPt x) = x + unit i := fun i => by
    rw [YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_unit, YMFlow.Lib.Torus.proj_liftPt, add_comm]
  simp only [hol, translate, periodic, projLink, zero_add, YMFlow.Lib.Torus.proj_liftPt, h1]

theorem torusSum_canon {L : ℕ+} (U : Field (Torus L) (SU N)) :
    torusSum canonicalWilsonTerm U = wilsonAction U := by
  unfold torusSum wilsonAction
  simp only [tsum_canon]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ij _ => ?_
  show rho (hol _ _) = _
  rw [hol_translate_periodic]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- Every pair of links has a summable cover form of degree two. -/
theorem coverForm_summable (W : LocalTerms N c Cj) (es : Fin 2 → Link ℤ) :
    CoverFormSummable W.a 2 es := by
  let L : ℕ+ := 1
  let fs : FibreLifts (fun i : Fin (1 + 1) => projLink L (es i)) := fun i => ⟨es i.succ, rfl⟩
  have h := YMFlow.Lib.Torus.part_iii (L := L) W (es 0) fs
  have : fs.links (es 0) = es := by
    funext i; fin_cases i <;> rfl
  rw [this] at h
  exact h

theorem coverForm_eq_hessian' (W : LocalTerms N c Cj) (e e' : Link ℤ) (X Y : Lie N) :
    coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y :=
  coverForm_eq_hessian W e e' (coverForm_summable W _) X Y

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hessian_swap (W : LocalTerms N c Cj) (e e' : Link ℤ) (X Y : Lie N) :
    W.hessian e' e Y X = W.hessian e e' X Y := by
  rw [← coverForm_eq_hessian', ← coverForm_eq_hessian']
  exact coverForm_swap W.smooth one_le_two (coverForm_summable W _) (coverForm_summable W _) X Y

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `D²(W^Λ ∘ exp)(0)[X δ_e, Y δ_e'] = K^Λ(e, e') ⟨X, Y⟩`. -/
theorem psi_hess_atLink (W : LocalTerms N c Cj) (L : ℕ+) (e e' : Link (Torus L)) (X Y : Lie N) :
    iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0
        ![atLink e X, atLink e' Y] = perKern L L W.kernel e e' * inner ℝ X Y := by
  rw [psi_iter W L]
  have e1 : (fun i => YMFlow.Lib.Misc.iotaU L ((![atLink e X, atLink e' Y] : Fin 2 → Field (Torus L) (Lie N)) i)) =
      fun i p => atLink ((![e, e'] : Fin 2 → Link (Torus L)) i) ((![X, Y] : Fin 2 → Lie N) i) p.1 := by
    funext i; fin_cases i <;> rfl
  rw [e1]
  have hv := YMFlow.Lib.Torus.part_v (L := L) W (j := 1) (es := ![e, e']) (liftLink e)
    (by simpa using projLink_liftLink e) ![X, Y]
  refine hv.trans ?_
  have e2 : ∀ fs : FibreLifts (![e, e'] : Fin (1 + 1) → Link (Torus L)),
      coverForm W.a (1 + 1) (Nat.le_add_left 1 1) (fs.links (liftLink e)) ![X, Y] =
        W.kernel (liftLink e) (fs 0).1 * inner ℝ X Y := by
    intro fs
    have : fs.links (liftLink e) = ![liftLink e, (fs 0).1] := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact YMFlow.Lib.Resolvent.coverForm_scalar W (coverForm_eq_hessian' W) (coverForm_summable W) _ _ X Y
  rw [tsum_congr e2, tsum_mul_right]
  congr 1
  unfold perKern
  let eqv : FibreLifts (![e, e'] : Fin (1 + 1) → Link (Torus L)) ≃
      {x : Link ℤ // projLink L x = e'} :=
    { toFun := fun fs => fs 0
      invFun := fun x i => ⟨x.1, by
        have : i = 0 := Subsingleton.elim _ _
        subst this; exact x.2⟩
      left_inv := fun fs => funext fun i => by fin_cases i; rfl
      right_inv := fun x => rfl }
  exact eqv.tsum_eq (fun x => W.kernel (liftLink e) x.1)

theorem psi_grad_atLink (W : LocalTerms N c Cj) (L : ℕ+) (e : Link (Torus L)) (X : Lie N) :
    iteratedFDeriv ℝ 1 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0
        ![atLink e X] = 0 := by
  rw [psi_iter W L]
  have e1 : (fun i => YMFlow.Lib.Misc.iotaU L ((![atLink e X] : Fin 1 → Field (Torus L) (Lie N)) i)) =
      fun i p => atLink ((![e] : Fin (0 + 1) → Link (Torus L)) i) ((![X] : Fin (0 + 1) → Lie N) i) p.1 := by
    funext i; fin_cases i; rfl
  rw [e1]
  refine (YMFlow.Lib.Torus.part_v (L := L) W (j := 0) (es := ![e]) (liftLink e)
    (by simpa using projLink_liftLink e) ![X]).trans ?_
  refine (tsum_congr fun fs => ?_).trans tsum_zero
  rw [coverForm_one_zero]; rfl

/-- `D(W^Λ ∘ exp)(0) = 0`. -/
theorem psi_hasFDerivAt_zero (W : LocalTerms N c Cj) (L : ℕ+) :
    HasFDerivAt (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A))
      (0 : Field (Torus L) (Lie N) →L[ℝ] ℝ) 0 := by
  have hd : DifferentiableAt ℝ (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0 :=
    (psi_contDiffAt_zero W L (n := 1)).differentiableAt (by norm_num)
  have h0 : fderiv ℝ (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0 = 0 := by
    ext D
    rw [YMFlow.Lib.Misc.field_eq_sum_atLink D, map_sum]
    simp only [zero_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h1 := iteratedFDeriv_one_apply (𝕜 := ℝ)
      (f := fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) (x := 0) ![atLink e (D e)]
    simp only [Matrix.cons_val_zero] at h1
    rw [← h1, psi_grad_atLink]
  exact h0 ▸ hd.hasFDerivAt

/-- `D²(W^Λ ∘ exp)(0)[D, D] = Σ K^Λ(e, e') ⟨D_e, D_e'⟩`. -/
theorem psi_hess (W : LocalTerms N c Cj) (L : ℕ+) (D : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0 ![D, D] =
      ∑ e, ∑ e', perKern L L W.kernel e e' * inner ℝ (D e) (D e') := by
  classical
  conv_lhs => rw [YMFlow.Lib.Misc.field_eq_sum_atLink D]
  rw [map_sum_two]
  simp only [psi_hess_atLink]

end YMFlow.Lib.OneStep
