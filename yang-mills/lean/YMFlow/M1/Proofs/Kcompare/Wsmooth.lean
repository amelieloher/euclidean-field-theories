module

public import YMFlow.M1.Proofs.Kcompare.DataE
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Laws
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor12

/-!
# Kcompare, helper: the second derivative of `β W̃(exp(sA))` at the flat field (Step 3(d))

`dirDeriv_eq_iter`: for a function `C^j` at `A`, `dirDeriv` is the iterated derivative applied to the
fields `X_i δ_{e_i}`. `hess_phi`: `D²[β_m W̃_m(exp(β_m^{-1/2}·))](0)[X δ_e, Y δ_e'] = K̃_m^Λ(e,e')⟨X,Y⟩`
(Statements 6.3, 6.1 and 2.16; the computation of the Taylor helper `hess_what`, with the scalar form
of Statement 6.1 in place of the commutant).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {N : ℕ}

/-- For a function `C^j` at `A`, `dirDeriv` is the iterated derivative. -/
theorem dirDeriv_eq_iter {L : ℕ+} {F : Field (Torus L) (Lie N) → ℝ} {A : Field (Torus L) (Lie N)}
    {j : ℕ} (es : Fin j → Link (Torus L)) (Xs : Fin j → Lie N) (hF : ContDiffAt ℝ j F A) :
    dirDeriv F A es Xs = iteratedFDeriv ℝ j F A (fun i => atLink (es i) (Xs i)) := by
  have h := Lib.Taylor.dirDeriv_comp_aff F (ContinuousLinearMap.id ℝ _) 0 A es Xs (by simpa using hF)
  simpa using h

/-- `D²ŵ_s(0)[X δ_e, Y δ_e'] = s² K^Λ(e,e') ⟨X, Y⟩` for a family whose cover form of degree two is
`K⟨·,·⟩`. -/
theorem hess_flat (hPR : PerRule.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (Kf : Kern)
    (hK : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm W.a 2 (by norm_num) ![e, e'] ![X, Y] = Kf e e' * inner ℝ X Y)
    (L : ℕ+) (s : ℝ) (e e' : Link (Torus L)) (X Y : Lie N) :
    iteratedFDeriv ℝ 2 (Lib.Taylor.what W.a L s) 0 ![atLink e X, atLink e' Y] =
      s ^ 2 * (perKern L L Kf e e' * inner ℝ X Y) := by
  obtain ⟨hck, -, -, -, hder⟩ := hPR c Cj W L 1 ![e, e'] ![X, Y] (liftLink e)
    (by simpa using projLink_liftLink e)
  have hc : ContDiffAt ℝ 2 (chart (torusSum W.a (L := L)) Finset.univ 1) 0 :=
    (hck 1).of_le (WithTop.coe_le_coe.2 (by exact le_top))
  rw [Lib.Taylor.iter_what W.a L s hc]
  congr 1
  have e1 : (fun i => Lib.Misc.iotaU L ((![atLink e X, atLink e' Y] : Fin 2 → Field (Torus L) (Lie N)) i)) =
      fun i p => atLink ((![e, e'] : Fin 2 → Link (Torus L)) i) ((![X, Y] : Fin 2 → Lie N) i) p.1 := by
    funext i; fin_cases i <;> rfl
  rw [e1, hder]
  have e2 : ∀ fs : FibreLifts (![e, e'] : Fin (1 + 1) → Link (Torus L)),
      coverForm W.a (1 + 1) (Nat.le_add_left 1 1) (fs.links (liftLink e)) ![X, Y] =
        Kf (liftLink e) (fs 0).1 * inner ℝ X Y := by
    intro fs
    have : fs.links (liftLink e) = ![liftLink e, (fs 0).1] := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact hK _ _ X Y
  rw [tsum_congr e2, tsum_mul_right]
  congr 1
  unfold perKern
  let eqv : FibreLifts (![e, e'] : Fin (1 + 1) → Link (Torus L)) ≃ {x : Link ℤ // projLink L x = e'} :=
    { toFun := fun fs => fs 0
      invFun := fun x i => ⟨x.1, by
        have : i = 0 := Subsingleton.elim _ _
        subst this; exact x.2⟩
      left_inv := fun fs => funext fun i => by fin_cases i; rfl
      right_inv := fun x => rfl }
  exact eqv.tsum_eq (fun x => Kf (liftLink e) x.1)

variable {ε : ℝ} {K : Construction N ε}

/-- `φ_m(A) = β_m W̃_m(exp(β_m^{-1/2} A))`. -/
def phiW (F : Flow K) (m : ℕ) (hm : F.Def m) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))

/-- **The flat second derivative**: `D²φ_m(0)[X δ_e, Y δ_e'] = K̃_m^Λ(e,e')⟨X,Y⟩`. -/
theorem hess_phi (hPR : PerRule.Stmt N) (hKF : KForm.Stmt N ε K) (hN : Normal.Stmt N ε K)
    (F : Flow K) (m : ℕ) (hm : F.Def m) (e e' : Link (Torus (F.side m))) (X Y : Lie N) :
    iteratedFDeriv ℝ 2 (phiW F m hm) 0 ![atLink e X, atLink e' Y] =
      perKern (F.side m) (F.side m) (F.Kt m hm) e e' * inner ℝ X Y := by
  obtain ⟨-, -, Cj, -, hN⟩ := hN
  obtain ⟨d, hdW, -, -, hWt, -, -, -, -, -⟩ := hN F m hm
  obtain ⟨η₀, ν₀, -, -, -, hK⟩ := hKF
  have hK' := fun e e' X Y => (hK F m hm).2.2.2.2.2 e e' X Y
  set s := F.βs m ^ (-(1 / 2 : ℝ)) with hs
  have hphi : phiW F m hm = fun A => F.βs m * Lib.Taylor.what d.W.a (F.side m) s A := by
    funext A
    simp only [phiW, Lib.Taylor.what, hWt, hdW, hs]
  have hKW : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm d.W.a 2 (by norm_num) ![e, e'] ![X, Y] = F.Kt m hm e e' * inner ℝ X Y := by
    intro e e' X Y; rw [hdW]; exact hK' e e' X Y
  have hck : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (torusSum d.W.a (L := F.side m)) Finset.univ := by
    obtain ⟨h, -⟩ := hPR K.c Cj d.W (F.side m) 0 ![e] ![X] (liftLink e)
      (by simpa using projLink_liftLink e)
    exact h
  have hc := Lib.Taylor.what_contDiffAt_zero d.W.a (F.side m) s hck
  rw [hphi]
  have e1 : (fun A => F.βs m * Lib.Taylor.what d.W.a (F.side m) s A) = F.βs m • Lib.Taylor.what d.W.a (F.side m) s := by
    funext A; simp
  rw [e1, iteratedFDeriv_const_smul_apply hc]
  rw [smul_apply, hess_flat hPR d.W (F.Kt m hm) hKW, smul_eq_mul]
  have hα : 0 < F.βs m := by have := (F.adm m hm).three_le; linarith
  have hs2 : F.βs m * s ^ 2 = 1 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hα.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hα.ne']
  rw [← mul_assoc, hs2, one_mul]

end YMFlow.M1.Kcompare
