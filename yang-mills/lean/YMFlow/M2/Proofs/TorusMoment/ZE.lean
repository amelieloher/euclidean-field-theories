module

public import YMFlow.M2.Proofs.TorusMoment.ETaylor
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor27
import YMFlow.Lib.Torus.Torus01

/-!
# The terms `E_X` of `S̄_m` regarded on `ℤ⁴`

The term `(σ, X, e₀, y)` is `A ↦ κ E_X(Flow.pullTorus e₀ (θ_y (exp A)^σ))`. It is `E_X ∘ exp` composed with the
linear map `Λ` with `(ΛA)(e) = ±A(σ(lift e + y))`, so its slices are `C²` and its second derivative at
two links of `ℤ⁴` is `D²(E_X ∘ exp)(0)` at the images under `Λ`, a scalar multiple of `⟨X,Y⟩`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The link of `ℤ⁴` read at the torus link `e` by the term `(σ, e₀, y)`. -/
def lamL (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (e : Link (Torus L)) : Link ℤ :=
  Lib.LatticeSym.linkMap σ ((liftNear e₀ e).1 + y, e.2)

/-- The orientation sign at the torus link `e`. -/
def lamS (σ : PointSym) (e : Link (Torus L)) : ℝ := Lib.LatticeSym.sg σ (0, e.2)

/-- `(ΛA)(e) = ±A(σ(lift e + y))`. -/
def lamF (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) :
    Field ℤ (Lie N) →ₗ[ℝ] Field (Torus L) (Lie N) where
  toFun A e := lamS σ e • A (lamL σ e₀ y e)
  map_add' A B := by funext e; simp [smul_add]
  map_smul' r A := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

theorem lamF_apply (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (A : Field ℤ (Lie N))
    (e : Link (Torus L)) : lamF σ e₀ y A e = lamS σ e • A (lamL σ e₀ y e) := rfl

theorem pull_exp (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (A : Field ℤ (Lie N)) :
    Flow.pullTorus e₀ (translate y ((σ.toSym : Sym ℤ).pull (expField A))) =
      expField (lamF σ e₀ y A) := by
  funext e
  simp only [Flow.pullTorus, translate, Lib.LatticeSym.pull_eq, expField, lamF_apply, lamS, lamL, Lib.LatticeSym.sg_def,
    Lib.Torus.liftNear_snd]
  by_cases h : σ.2 (σ.1 e.2) = true
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [h, hne, Lib.SUChart.expSU_neg]
  · simp [h]

/-! ## Slices through a linear map -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slice `t ↦ Σ_i t_i Λ(X_i δ_{e_i})`. -/
def sliceL (Λ : Field ℤ (Lie N) →ₗ[ℝ] E) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    (Fin k → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (Λ (atLink (es i) (Xs i)))

theorem sliceL_apply (Λ : Field ℤ (Lie N) →ₗ[ℝ] E) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) (t : Fin k → ℝ) :
    sliceL Λ es Xs t = ∑ i, t i • Λ (atLink (es i) (Xs i)) := by
  simp [sliceL]

theorem lin_slice (G : E → ℝ) (Λ : Field ℤ (Lie N) →ₗ[ℝ] E) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) :
    (fun t : Fin k → ℝ => G (Λ (0 + ∑ i, t i • atLink (es i) (Xs i)))) = G ∘ sliceL Λ es Xs := by
  funext t
  simp only [Function.comp_apply, sliceL_apply, zero_add, map_sum, map_smul]

theorem smoothSlicesAt_lin {G : E → ℝ} (hG : ContDiffAt ℝ 2 G 0) (Λ : Field ℤ (Lie N) →ₗ[ℝ] E) :
    SmoothSlicesAt 2 (fun A => G (Λ A)) 0 := by
  intro k es Xs
  rw [lin_slice G Λ es Xs]
  have h0 : ContDiffAt ℝ 2 G (sliceL Λ es Xs 0) := by rw [map_zero]; exact hG
  exact h0.comp 0 (sliceL Λ es Xs).contDiff.contDiffAt

theorem dirDeriv_lin {G : E → ℝ} (hG : ContDiffAt ℝ 2 G 0) (Λ : Field ℤ (Lie N) →ₗ[ℝ] E)
    (l l' : Link ℤ) (X Y : Lie N) :
    dirDeriv (fun A => G (Λ A)) 0 ![l, l'] ![X, Y] =
      iteratedFDeriv ℝ 2 G 0 ![Λ (atLink l X), Λ (atLink l' Y)] := by
  unfold dirDeriv
  rw [lin_slice G Λ]
  have h0 : ContDiffAt ℝ (2 : ℕ) G (sliceL Λ ![l, l'] ![X, Y] 0) := by
    rw [map_zero]; exact hG
  rw [Lib.Taylor.iteratedFDeriv_comp_clm_at _ h0 le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  rw [sliceL_apply]
  fin_cases i <;> simp [Pi.single_apply]

/-! ## The terms -/

variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- The term `(σ, X, e₀, y)` with the factor `κ`. -/
def eTerm (d : AdmissibleData N c C Cj L α H) (κ : ℝ) (X : Finset (Link (Torus L))) (σ : PointSym)
    (e₀ : Link (Torus L)) (y : Pt ℤ) (A : Field ℤ (Lie N)) : ℝ :=
  if e₀ ∈ X then κ * d.E X (Flow.pullTorus e₀ (translate y ((σ.toSym : Sym ℤ).pull (expField A))))
  else 0

theorem eTerm_eq (d : AdmissibleData N c C Cj L α H) (κ : ℝ) (X : Finset (Link (Torus L)))
    (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (he : e₀ ∈ X) :
    eTerm d κ X σ e₀ y = fun A => (fun B => κ * d.E X (expField B)) (lamF σ e₀ y A) := by
  funext A
  simp only [eTerm, if_pos he, pull_exp]

theorem eTerm_not (d : AdmissibleData N c C Cj L α H) (κ : ℝ) (X : Finset (Link (Torus L)))
    (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (he : e₀ ∉ X) :
    eTerm d κ X σ e₀ y = fun _ => 0 := by
  funext A
  simp only [eTerm, if_neg he]

theorem contDiffAt_kE (d : AdmissibleData N c C Cj L α H) (κ : ℝ) (X : Finset (Link (Torus L))) :
    ContDiffAt ℝ 2 (fun B : Field (Torus L) (Lie N) => κ * d.E X (expField B)) 0 :=
  contDiffAt_const.mul (Lib.Taylor.contDiffAt_E d X)

theorem smoothSlicesAt_eTerm (d : AdmissibleData N c C Cj L α H) (κ : ℝ)
    (X : Finset (Link (Torus L))) (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) :
    SmoothSlicesAt 2 (eTerm d κ X σ e₀ y) 0 := by
  by_cases he : e₀ ∈ X
  · rw [eTerm_eq d κ X σ e₀ y he]
    exact smoothSlicesAt_lin (contDiffAt_kE d κ X) _
  · rw [eTerm_not d κ X σ e₀ y he]
    intro k es Xs
    exact contDiffAt_const

/-! ## Scalar blocks on the torus -/

/-- The scalar of the block `(e, e')` of `D²(E_X ∘ exp)(0)`. -/
def hX (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (e e' : Link (Torus L)) : ℝ :=
  blockScalar (fun B => hessE d X ![B, B]) e e'

theorem E_adF (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (V : SU N)
    (A : Field (Torus L) (Lie N)) : d.E X (expField (Lib.Taylor.adF V A)) = d.E X (expField A) := by
  rw [Lib.Taylor.expField_adF]
  exact d.E_gauge X (fun _ => V) (expField A)

theorem hessE_atLink (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (e e' : Link (Torus L)) (X' Y' : Lie N) :
    hessE d X ![atLink e X', atLink e' Y'] = hX d X e e' * inner ℝ X' Y' := by
  have h := Lib.Taylor.block_scalar (Lib.Taylor.contDiffAt_E d X) (fun V A => E_adF d X V A) e e' X' Y'
  rw [Lib.Taylor.bilinOf_hess (Lib.Taylor.contDiffAt_E d X)] at h
  exact h

/-- `X δ_e` as a field `f ξ`, general `ξ`. -/
theorem hessE_fld2 (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (ξ η : Lie N)
    (f g : Link (Torus L) → ℝ) :
    hessE d X ![fld ξ f, fld η g] =
      ∑ e, ∑ e', f e * g e' * hessE d X ![atLink e ξ, atLink e' η] := by
  rw [fld_eq_sum, fld_eq_sum, Lib.OneStep.map_sum_two]
  simp only [T2_smul]

/-- The coefficient of `Λ(X δ_l)` at the torus link `e`. -/
def lamC (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (l : Link ℤ) (e : Link (Torus L)) : ℝ :=
  if lamL σ e₀ y e = l then lamS σ e else 0

theorem lamF_atLink (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (l : Link ℤ) (X : Lie N) :
    lamF σ e₀ y (atLink l X) = fld X (lamC σ e₀ y l) := by
  funext e
  simp only [lamF_apply, fld, lamC, atLink, Pi.single_apply]
  split_ifs <;> simp

/-- The scalar kernel of the term `(σ, X, e₀, y)`. -/
def kE (d : AdmissibleData N c C Cj L α H) (κ : ℝ) (X : Finset (Link (Torus L))) (σ : PointSym)
    (e₀ : Link (Torus L)) (y : Pt ℤ) (l l' : Link ℤ) : ℝ :=
  if e₀ ∈ X then κ * ∑ e, ∑ e', lamC σ e₀ y l e * lamC σ e₀ y l' e' * hX d X e e' else 0

theorem dirDeriv_eTerm (d : AdmissibleData N c C Cj L α H) (κ : ℝ) (X : Finset (Link (Torus L)))
    (σ : PointSym) (e₀ : Link (Torus L)) (y : Pt ℤ) (l l' : Link ℤ) (X' Y' : Lie N) :
    dirDeriv (eTerm d κ X σ e₀ y) 0 ![l, l'] ![X', Y'] = kE d κ X σ e₀ y l l' * inner ℝ X' Y' := by
  by_cases he : e₀ ∈ X
  · rw [eTerm_eq d κ X σ e₀ y he, dirDeriv_lin (contDiffAt_kE d κ X)]
    have e1 : (fun B : Field (Torus L) (Lie N) => κ * d.E X (expField B)) =
        fun B => κ • (fun B : Field (Torus L) (Lie N) => d.E X (expField B)) B := rfl
    rw [e1, iteratedFDeriv_const_smul_apply' (Lib.Taylor.contDiffAt_E d X)]
    simp only [smul_apply, smul_eq_mul]
    rw [show iteratedFDeriv ℝ 2 (fun B : Field (Torus L) (Lie N) => d.E X (expField B)) 0 = hessE d X
      from rfl, lamF_atLink, lamF_atLink, hessE_fld2]
    simp only [hessE_atLink, kE, if_pos he, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    ring
  · rw [eTerm_not d κ X σ e₀ y he]
    simp only [kE, if_neg he, zero_mul]
    unfold dirDeriv
    simp

end YMFlow.M2.Proofs.TorusMoment
