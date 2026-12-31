module

public import YMFlow.M3.Proofs.Annulus.GMainSum
public import YMFlow.M3.Proofs.Annulus.Perm3
public import YMFlow.Lib.SUChart.SUChart10

/-!
# l.annulus, helper: the continuum ghost loop is the graph `𝔑_x` (B:939-944)

`loop_cPair`: `Σ_{γε}G_{γε}Tr(ad_γ A ad_ε B) = -⟨𝔠,(Bᵀ⊗G⊗A)𝔠⟩`; `Ncirc_neg_T`: `N̊_a(-y)ᵀ = N̊*_a(y)`; hence
`2Σ_{a,d}[t²]gCont_{ad}(y) = 𝔑_y(N̊*, G̊, N̊)` (`gCont_ident`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

lemma sum6_prod {ι : Type} [Fintype ι] (f : ι → ι → ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g =
      ∑ p : ι × ι × ι × ι × ι × ι, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- The permutation `(γ,ε,β₁,α₂,β₂,α₁) ↦ (α₁,ε,β₂,β₁,γ,α₂)` of six indices. -/
def perm6 (ι : Type) : ι × ι × ι × ι × ι × ι ≃ ι × ι × ι × ι × ι × ι where
  toFun p := (p.2.2.2.2.2, p.2.1, p.2.2.2.2.1, p.2.2.1, p.1, p.2.2.2.1)
  invFun q := (q.2.2.2.2.1, q.2.1, q.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma loop_cPair (G A B : LieEnd N) :
    ∑ γ, ∑ ε, G γ ε * Matrix.trace (Cm N γ * A * Cm N ε * B) = -cPair B.transpose G A := by
  simp only [trace_expand, Finset.mul_sum]
  unfold cPair
  rw [sum6_prod, sum6_prod, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (perm6 (LieIdx N)) _ _ fun p => ?_
  obtain ⟨γ, ε, β₁, α₂, β₂, α₁⟩ := p
  show G γ ε * (Cm N γ β₁ α₂ * Cm N ε β₂ α₁ * (A α₂ β₂ * B α₁ β₁)) =
    -(cComp β₁ γ α₂ * B.transpose β₁ α₁ * G γ ε * A α₂ β₂ * cComp α₁ ε β₂)
  rw [cComp_swap02 β₂ ε α₁, Matrix.transpose_apply]
  have h1 : Cm N γ β₁ α₂ = cComp β₁ γ α₂ := rfl
  have h2 : Cm N ε β₂ α₁ = cComp β₂ ε α₁ := rfl
  rw [h1, h2]
  ring

lemma zfrak_T (X : Lie N) (t : ℝ) : (zfrak X t).transpose = -zfrak X t := by
  simp only [zfrak, Matrix.transpose_smul, YMFlow.Lib.SUChart.adMat_transpose, smul_neg]

lemma Scirc_T (X : Lie N) (t R : ℝ) (w : Dir → ℝ) : (Scirc X t R w).transpose = Scirc X t R w := by
  simp only [Scirc, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    zfrak_T, neg_mul_neg]

lemma Scirc_neg (X : Lie N) (t R : ℝ) (w : Dir → ℝ) : Scirc X t R (-w) = Scirc X t R w := by
  have e1 : esq (-w) = esq w := by simp [esq]
  have e2 : qfrak (-w) = qfrak w := by simp [qfrak]
  have e3 : varsig R (-w) = varsig R w := by simp [varsig, YMFlow.Lib.Taylor.enorm4_neg]
  simp only [Scirc, e1, e2, e3]

lemma zfrak_Scirc (X : Lie N) (t R : ℝ) (w : Dir → ℝ) :
    zfrak X t * Scirc X t R w = Scirc X t R w * zfrak X t := by
  simp only [Scirc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc]

lemma perpV_neg (w : Dir → ℝ) (i : Dir) : perpV (-w) i = -perpV w i := by
  simp [perpV, Matrix.mulVec_neg]

lemma posDeriv_even {f : (Dir → ℝ) → LieEnd N} (hf : ∀ w, f (-w) = f w) (a : Dir) (y : Dir → ℝ) :
    posDeriv f a (-y) = -posDeriv f a y := by
  funext α β
  show deriv (fun s : ℝ => f (-y + s • Pi.single a 1) α β) 0 = -deriv (fun s : ℝ => f (y + s • Pi.single a 1) α β) 0
  have e : (fun s : ℝ => f (-y + s • Pi.single a 1) α β) =
      fun s => (fun s' : ℝ => f (y + s' • Pi.single a 1) α β) (-s) := by
    funext s
    rw [show -y + s • Pi.single a 1 = -(y + (-s) • (Pi.single a 1 : Dir → ℝ)) by
      rw [neg_add, neg_smul, neg_neg], hf]
  rw [e]
  exact (deriv_comp_neg (f := fun s' : ℝ => f (y + s' • Pi.single a 1) α β) (x := (0 : ℝ))).trans
    (by rw [neg_zero])

lemma posDeriv_Scirc_neg (X : Lie N) (t R : ℝ) (a : Dir) (y : Dir → ℝ) :
    posDeriv (Scirc X t R) a (-y) = -posDeriv (Scirc X t R) a y :=
  posDeriv_even (Scirc_neg X t R) a y

lemma posDeriv_T (X : Lie N) (t R : ℝ) (a : Dir) (y : Dir → ℝ) :
    (posDeriv (Scirc X t R) a y).transpose = posDeriv (Scirc X t R) a y := by
  funext α β
  simp only [Matrix.transpose_apply, posDeriv]
  congr 1
  funext s
  rw [← Matrix.transpose_apply (Scirc X t R _) α β, Scirc_T]

/-- **`N̊_a(-y)ᵀ = N̊*_a(y)`.** -/
lemma Ncirc_neg_T (X : Lie N) (t R : ℝ) (a : Dir) (y : Dir → ℝ) :
    (Ncirc X t R a (-y)).transpose = NcircStar X t R a y := by
  simp only [Ncirc, NcircStar, Dop2, Dop1, posDeriv_Scirc_neg, neg_neg, Scirc_neg, perpV_neg,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, posDeriv_T, Scirc_T, zfrak_T,
    zfrak_Scirc]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul]
  congr 2
  simp only [neg_mul, zfrak_Scirc, smul_neg, mul_neg, neg_neg]

lemma gCont_eq (X : Lie N) (R : ℝ) (a d : Dir) (y : Dir → ℝ) (t : ℝ) :
    gCont X R a d y t = -(1 / 4 : ℝ) * cPair (NcircStar X t R a y) (Gcirc X t R a d y) (Ncirc X t R d y) := by
  unfold gCont
  rw [loop_cPair, Ncirc_neg_T]
  ring

/-- **The continuum ghost loops are the graph `𝔑_y`.** -/
lemma gCont_ident (X : Lie N) (R : ℝ) (y : Dir → ℝ) :
    2 * ∑ a, ∑ d, taylorCoeff 2 (gCont X R a d y) =
      Ngraph y (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R) := by
  unfold Ngraph
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [show gCont X R a d y = fun t => -(1 / 4 : ℝ) *
      cPair (NcircStar X t R a y) (Gcirc X t R a d y) (Ncirc X t R d y) from funext (gCont_eq X R a d y),
    YMFlow.Lib.Taylor.taylorCoeff_const_mul]
  ring

end YMFlow.M3.Proofs.Annulus
