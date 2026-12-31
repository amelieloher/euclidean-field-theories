module

public import YMFlow.M2.Proofs.Contraction.Inv
public import YMFlow.M2.Proofs.Contraction.Props
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart02
import YMFlow.Lib.SUChart.SUChart03

/-!
# t.contraction: the form `F_m`, the second derivative of `𝓡_m` at `A = 0` (10:372-374)

`hessF R` is the form with the values `D²𝓡(0)(e,e')[X,Y]`. It is symmetric, invariant under the symmetries
of `ℤ⁴` and conjugation by constants, and vanishes on gradients by x.orbit when the first derivative
vanishes (`q2_hess`); its scalar kernel is `kernel0`. The facts about `adSU` are copied from M2
`Proofs/PertStep/Normal/Ad.lean`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ} (R : WeaklyLocal N β)

/-- The form `F = D²𝓡(0)`. -/
@[expose] def hessF : Form N 2 := Lib.OneStep.formOf fun es Xs => R.deriv 0 es Xs

/-! ## The fields of the symmetries -/

/-- `Ad_V` as a linear map. -/
@[expose] def adL (V : SU N) : Lie N →ₗ[ℝ] Lie N where
  toFun := adSU V
  map_add' X Y := Subtype.ext (by
    change (adSU V (X + Y)).mat = (adSU V X).mat + (adSU V Y).mat
    have : (X + Y).mat = X.mat + Y.mat := rfl
    simp [Lib.SUChart.adSU_mat, this, Matrix.mul_add, Matrix.add_mul])
  map_smul' r X := Subtype.ext (by
    change (adSU V (r • X)).mat = r • (adSU V X).mat
    have : (r • X).mat = r • X.mat := rfl
    simp [Lib.SUChart.adSU_mat, this])

theorem adL_apply (V : SU N) (X : Lie N) : adL V X = adSU V X := rfl

/-- The conjugation by a constant on fields. -/
@[expose] def conjL (V : SU N) : Field ℤ (Lie N) →ₗ[ℝ] Field ℤ (Lie N) :=
  LinearMap.pi fun e => (adL V).comp (LinearMap.proj e)

/-- The action of a symmetry on fields. -/
@[expose] def symL (Θ : Sym ℤ) : Field ℤ (Lie N) →ₗ[ℝ] Field ℤ (Lie N) :=
  LinearMap.pi fun e => Θ.linkSign e • LinearMap.proj (Θ.applyLink e).1

theorem symL_apply (Θ : Sym ℤ) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    symL Θ A e = Θ.linkSign e • A (Θ.applyLink e).1 := rfl

theorem conjL_apply (V : SU N) (A : Field ℤ (Lie N)) (e : Link ℤ) : conjL V A e = adSU V (A e) := rfl

theorem expField_symL (Θ : Sym ℤ) (b : ℝ) (A : Field ℤ (Lie N)) :
    expField (b • symL Θ A) = Θ.pull (expField (b • A)) := by
  funext e
  simp only [expField, Pi.smul_apply, symL_apply, Sym.linkSign, Sym.pull]
  split_ifs
  · rw [one_smul]
  · rw [neg_one_smul, smul_neg, Lib.SUChart.expSU_neg]

theorem diffInv_symL (Θ : Sym ℤ) : DiffInv R (symL Θ) := by
  intro Q A S hA
  have h := R.symm Θ (expField (β ^ (-(1 : ℝ) / 2) • Q)) (expField (β ^ (-(1 : ℝ) / 2) • (Q + A))) ?_
  · simp only [← expField_symL] at h
    exact h
  · refine S.finite_toSet.subset fun e he => ?_
    by_contra hn
    refine he ?_
    simp [expField, hA e hn]

theorem diffInv_conjL (V : SU N) : DiffInv R (conjL V) := by
  intro Q A S hA
  have h : ∀ t B, R.term t (conjL V B) = R.term t B := fun t B => by
    unfold WeaklyLocal.term wlTerm
    rw [← R.gauge t.2 (fun _ => V) (translate t.1 (expField (β ^ (-(1 : ℝ) / 2) • B)))]
    congr 1
    funext e
    simp only [translate, expField, gaugeAct, Pi.smul_apply, conjL_apply]
    rw [← adL_apply, ← map_smul, adL_apply, Lib.SUChart.expSU_adSU]
  simp_rw [h]

theorem applyLink_injective (Θ : Sym ℤ) : Function.Injective fun e : Link ℤ => (Θ.applyLink e).1 := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have h2 : Θ.perm i = Θ.perm j := by
    have := congrArg Prod.snd h
    simp only [Sym.applyLink] at this
    split_ifs at this <;> exact this
  obtain rfl := Θ.perm.injective h2
  have h3 : Θ.apply x = Θ.apply y := by
    have := congrArg Prod.fst h
    simp only [Sym.applyLink] at this
    split_ifs at this with h5
    · exact sub_left_injective this
    · exact this
  refine Prod.ext (funext fun k => ?_) rfl
  have h4 := congrFun h3 (Θ.perm k)
  simp only [Sym.apply, Equiv.symm_apply_apply, Sym.sgn] at h4
  split_ifs at h4 <;> simpa using h4

theorem symL_atLink (Θ : Sym ℤ) (e : Link ℤ) (X : Lie N) :
    symL Θ (atLink (Θ.applyLink e).1 X) = atLink e (Θ.linkSign e • X) := by
  funext f
  rw [symL_apply]
  by_cases h : f = e
  · subst h; simp [atLink]
  · have : (Θ.applyLink f).1 ≠ (Θ.applyLink e).1 := fun hh => h (applyLink_injective Θ hh)
    simp [atLink, h, this]

theorem conjL_atLink (V : SU N) (e : Link ℤ) (X : Lie N) :
    conjL V (atLink e X) = atLink e (adSU V X) := by
  funext f
  rw [conjL_apply, ← adL_apply]
  by_cases h : f = e
  · subst h; simp [atLink, adL_apply]
  · simp [atLink, h]

/-! ## The form -/

section Form

variable {c C : ℝ} (hdec : HasDecayOf R.a β c C)

include hdec

theorem hessF_apply (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N) : hessF R es Xs = R.deriv 0 es Xs := by
  have h : (hessF R es).toMultilinearMap = derivML R hdec (j' := 1) (by norm_num) 0 es := by
    refine Module.Basis.ext_multilinear (fun _ => (lieBasis N).toBasis) fun v => ?_
    simp only [OrthonormalBasis.coe_toBasis]
    exact Lib.OneStep.formOf_bas (fun es Xs => R.deriv 0 es Xs) es v
  exact congrArg (fun m => m Xs) h

theorem isSymm_hess : (hessF R).IsSymm := by
  intro σ es X
  rw [hessF_apply R hdec, hessF_apply R hdec]
  have h01 : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by
    have := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    generalize σ 0 = a at this ⊢
    generalize σ 1 = b at this ⊢
    revert a b; decide
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e1 : es ∘ σ = es := by funext i; fin_cases i <;> simp [h0, h1]
    have e2 : X ∘ σ = X := by funext i; fin_cases i <;> simp [h0, h1]
    rw [e1, e2]
  · have e1 : es ∘ σ = ![es 1, es 0] := by funext i; fin_cases i <;> simp [h0, h1]
    have e2 : X ∘ σ = ![X 1, X 0] := by funext i; fin_cases i <;> simp [h0, h1]
    rw [e1, e2]
    exact tsum_congr fun t => dirDeriv_term_swap2 R t 0 es X

theorem deriv2_sym (Θ : Sym ℤ) (e e' : Link ℤ) (X Y : Lie N) :
    R.deriv 0 ![e, e'] ![Θ.linkSign e • X, Θ.linkSign e' • Y] =
      R.deriv 0 ![(Θ.applyLink e).1, (Θ.applyLink e').1] ![X, Y] := by
  have h := deriv2_inv R hdec (diffInv_symL R Θ) 0 (symL_atLink Θ e X) (symL_atLink Θ e' Y)
  rwa [map_zero] at h

theorem symInv_hess : (hessF R).SymInv := by
  intro σ
  funext es
  ext Xs
  have h := deriv2_sym R hdec (σ.toSym : Sym ℤ) (es 0) (es 1) (Xs 0) (Xs 1)
  have e1 : (fun i => ((σ.toSym : Sym ℤ).applyLink (es i)).1) =
      ![((σ.toSym : Sym ℤ).applyLink (es 0)).1, ((σ.toSym : Sym ℤ).applyLink (es 1)).1] := by
    funext i; fin_cases i <;> rfl
  have hsq : ∀ e : Link ℤ, (σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e = 1 := fun e => by
    unfold Sym.linkSign; split_ifs <;> norm_num
  simp only [Form.pull, smul_apply]
  rw [hessF_apply R hdec, e1, Lib.Misc.fin2_eta Xs, ← h, ← hessF_apply R hdec]
  have e2 : (![(σ.toSym : Sym ℤ).linkSign (es 0) • Xs 0, (σ.toSym : Sym ℤ).linkSign (es 1) • Xs 1] :
      Fin 2 → Lie N) = fun i => (σ.toSym : Sym ℤ).linkSign (es i) • ![Xs 0, Xs 1] i := by
    funext i; fin_cases i <;> rfl
  rw [e2, ContinuousMultilinearMap.map_smul_univ, smul_smul, ← Lib.Misc.fin2_eta es, Fin.prod_univ_two,
    mul_mul_mul_comm, hsq, hsq, one_mul, one_smul]

theorem transInv_hess : (hessF R).TransInv := by
  intro x es
  ext Xs
  set Θ : Sym ℤ := ⟨1, fun _ => false, x⟩
  have h := deriv2_sym R hdec Θ (es 0) (es 1) (Xs 0) (Xs 1)
  have e1 : ∀ e : Link ℤ, (Θ.applyLink e).1 = (e.1 + x, e.2) := fun e => by
    have h1 : Θ.apply e.1 = e.1 + x := by
      funext k
      simp [Sym.apply, Sym.sgn, Θ, Equiv.Perm.one_def]
    rw [← h1]
    rfl
  have e2 : ∀ e : Link ℤ, Θ.linkSign e = 1 := fun e => by
    simp [Sym.linkSign, Sym.applyLink, Θ]
  rw [e1, e1, e2, e2, one_smul, one_smul] at h
  rw [hessF_apply R hdec, hessF_apply R hdec, Lib.Misc.fin2_eta Xs, Lib.Misc.fin2_eta es, h]
  congr 1
  funext i; fin_cases i <;> rfl

theorem conjInv_hess : (hessF R).ConjInv := by
  intro V es Xs
  have h := deriv2_inv R hdec (diffInv_conjL R V) 0 (conjL_atLink V (es 0) (Xs 0))
    (conjL_atLink V (es 1) (Xs 1))
  rw [map_zero] at h
  rw [hessF_apply R hdec, hessF_apply R hdec, Lib.Misc.fin2_eta Xs, Lib.Misc.fin2_eta es, ← h]
  congr 1
  funext i; fin_cases i <;> rfl

omit hdec in
theorem evalFin_two (F : Form N 2) (A : Fin 2 → (Link ℤ →₀ Lie N)) :
    F.evalFin A = ∑ e ∈ (A 0).support, ∑ e' ∈ (A 1).support, F ![e, e'] ![A 0 e, A 1 e'] := by
  unfold Form.evalFin
  rw [← Finset.sum_product']
  refine Finset.sum_equiv (piFinTwoEquiv fun _ => Link ℤ) (fun es => ?_) fun es _ => ?_
  · simp [Fintype.mem_piFinset, Fin.forall_fin_two]
  · have h1 : (fun i => A i (es i)) = ![A 0 (es 0), A 1 (es 1)] := Lib.Misc.fin2_eta _
    have h2 := Lib.Misc.fin2_eta es
    rw [h1]
    change _ = F ![es 0, es 1] ![A 0 (es 0), A 1 (es 1)]
    rw [← h2]

theorem vanishes_hess (hN : 2 ≤ N) (hβ : 3 ≤ β) (hO : _root_.YMFlow.M2.Orbit.Stmt N)
    (hfirst : ∀ (e : Link ℤ) (X : Lie N), R.deriv 0 ![e] ![X] = 0) : (hessF R).VanishesOnGrad := by
  have h := ((hO hN).2 β hβ R hfirst).1
  have hrow : ∀ (e : Link ℤ) (X : Lie N) (φ : Pt ℤ →₀ Lie N),
      ∑ e' ∈ (gradFin φ).support, hessF R ![e, e'] ![X, gradFin φ e'] = 0 := fun e X φ => by
    rw [← h e X φ, tsum_eq_sum (s := (gradFin φ).support) fun e' he' => ?_]
    · exact Finset.sum_congr rfl fun e' _ => hessF_apply R hdec _ _
    · rw [← hessF_apply R hdec, Finsupp.notMem_support_iff.1 he']
      exact (hessF R _).map_coord_zero 1 rfl
  intro A i φ
  rw [evalFin_two]
  fin_cases i
  · simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e' _ => ?_
    rw [← hrow e' (A 1 e') φ]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs := isSymm_hess R hdec (Equiv.swap 0 1) ![e', e] ![A 1 e', gradFin φ e]
    have a1 : (![e', e] ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2))) = ![e, e'] := by
      funext i; fin_cases i <;> simp
    have a2 : (![A 1 e', gradFin φ e] ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2))) =
        ![gradFin φ e, A 1 e'] := by
      funext i; fin_cases i <;> simp
    rwa [a1, a2] at hs
  · simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne]
    exact Finset.sum_eq_zero fun e _ => hrow e _ φ

/-- **The invariances of `F`** (10:372-373). -/
theorem q2_hess (hN : 2 ≤ N) (hβ : 3 ≤ β) (hO : _root_.YMFlow.M2.Orbit.Stmt N)
    (hfirst : ∀ (e : Link ℤ) (X : Lie N), R.deriv 0 ![e] ![X] = 0) : Q2 (hessF R) :=
  ⟨isSymm_hess R hdec, transInv_hess R hdec, symInv_hess R hdec, conjInv_hess R hdec,
    vanishes_hess R hdec hN hβ hO hfirst⟩

theorem formKern_hess : QuadForm.formKern (hessF R) = R.kernel0 := by
  unfold QuadForm.formKern WeaklyLocal.kernel0
  congr 1
  funext e e' X Y
  exact hessF_apply R hdec _ _

end Form

end YMFlow.M2.Proofs.Contraction
