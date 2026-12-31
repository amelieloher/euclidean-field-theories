module

public import YMFlow.M2.Proofs.ChangeVariables.JacA
public import YMFlow.Lib.SUChart.XM2

/-!
# l.changevariables: `[t²]𝔧(𝒜) = 0` (11:331)

`𝔧(1 + 𝔫) = 0` for the four nilpotent factors (l.covariant (iv), `𝔫` maps `E_1` into `E_2` and vanishes on
`E_2`), `[t²]𝔧 = 0` for the constant factors, and `𝔧` is additive.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc
open YMFlow.Lib.SUChart (anti_triple)

set_option synthInstance.maxSize 4096

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}

/-- `[t²]𝔧(𝒜𝒜') = 0` when `[t²]𝔧(𝒜) = [t²]𝔧(𝒜') = 0`. -/
theorem jfrak_mul {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [DecidableEq ι] [DecidableEq ι']
    [DecidableEq ι''] (hC : M2.Covariant.Stmt) {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {adE'' : Matrix ι'' ι'' ℝ} (a : adE.transpose = -adE) (a' : adE'.transpose = -adE')
    (a'' : adE''.transpose = -adE'') {A : TKernel ι ι'} {B : TKernel ι' ι''}
    (hA : M2.IsCov adE adE' A ∧ M2.HasCovInv adE adE' A) (hB : M2.IsCov adE' adE'' B ∧ M2.HasCovInv adE' adE'' B)
    (jA : jfrak A 2 = 0) (jB : jfrak B 2 = 0) : jfrak (A.mul B) 2 = 0 := by
  rw [hC.2.2.2.2.1.1 _ _ _ adE adE' adE'' a a' a'' A B hA.1 hA.2 hB.1 hB.2 2, jA, jB, add_zero]

/-- `𝔧(1 + 𝔫) = 0`. -/
theorem jfrak_nil {ι : Type} [Fintype ι] [DecidableEq ι] (hC : M2.Covariant.Stmt) {adE : Matrix ι ι ℝ}
    (a : adE.transpose = -adE) (p : ι → Prop) {nf : TKernel ι ι} (hn : M2.IsCov adE adE nf)
    (hp : ∀ n y y' i j, nf n y y' i j ≠ 0 → p i ∧ ¬ p j) : jfrak (TKernel.one + nf) 2 = 0 :=
  hC.2.2.2.2.1.2.2.1 _ adE a p nf hn hp 2

/-- `[t²]𝔧(cst M) = 0`. -/
theorem jfrak_cst {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (hC : M2.Covariant.Stmt)
    {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} (a : adE.transpose = -adE) (a' : adE'.transpose = -adE')
    {M : Matrix ι ι' ℝ} (h : adE * M = M * adE') (hi : M2.HasCovInv adE adE' (cst M)) : jfrak (cst M) 2 = 0 :=
  (hC.2.2.2.2.1.2.2.2 _ _ adE adE' a a' (cst M) _ (cst_cov h) hi fun z n hzn => by
    rcases hzn with hz | hn
    · simp [hz]
    · simp [hn]).2

theorem jfrak_F1 (hC : M2.Covariant.Stmt) (h : Facts K W0 X) : jfrak (TKernel.one + nA1 K.b N) 2 = 0 := by
  refine jfrak_nil hC (anti_triple X K.b) (Sum.elim (fun _ => False) (Sum.elim (fun _ => True) fun _ => False))
    (cov_nA1 h) ?_
  intro n y y' i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp_all [nA1, TKernel.fromRows, TKernel.fromCols]

theorem jfrak_F2 (hC : M2.Covariant.Stmt) (h : Facts K W0 X) : jfrak (TKernel.one + nA2 K.b X) 2 = 0 := by
  refine jfrak_nil hC (anti_triple X K.b) (Sum.elim (fun _ => True) fun _ => False) (cov_nA2 h) ?_
  intro n y y' i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp_all [nA2, TKernel.fromRows, TKernel.fromCols]

theorem jfrak_F3 (hC : M2.Covariant.Stmt) (h : Facts K W0 X) : jfrak (TKernel.one + nA3 K W0 X) 2 = 0 := by
  refine jfrak_nil hC (anti_pair X K.b) (Sum.elim (fun _ => True) fun _ => False) (cov_nA3 h) ?_
  intro n y y' i j hij
  rcases i with i | i <;> rcases j with j | j <;> simp_all [nA3, TKernel.fromRows, TKernel.fromCols]

theorem jfrak_F5 (hC : M2.Covariant.Stmt) (h : Facts K W0 X) : jfrak (TKernel.one + nA5 K X) 2 = 0 := by
  refine jfrak_nil hC (anti_pair X K.b) (Sum.elim (fun _ => False) fun _ => True) (cov_nA5 h) ?_
  intro n y y' i j hij
  rcases i with i | i <;> rcases j with j | j <;> simp_all [nA5, TKernel.fromRows, TKernel.fromCols]

theorem jfrak_C2 (hC : M2.Covariant.Stmt) (h : Facts K W0 X) : jfrak (cA2 K.b N) 2 = 0 := by
  have hi := (cov_C2 h).2
  rw [cA2_eq] at hi ⊢
  exact jfrak_cst hC (anti_pair X K.b) (anti_triple X K.b) (intw_C2 h) hi

theorem jfrak_S (hC : M2.Covariant.Stmt) (K : Construction N ε) (X : Lie N) :
    jfrak (sA4 K.b N (K.b : ℝ)⁻¹) 2 = 0 := by
  have hi := (cov_S K X).2
  rw [sA4_eq] at hi ⊢
  exact jfrak_cst hC (anti_pair X K.b) (anti_pair X K.b) (intw_S X _ _) hi

/-- **`𝒜` is covariant, has a covariant inverse, and `[t²]𝔧(𝒜) = 0`.** -/
theorem changeA_props (hC : M2.Covariant.Stmt) (h : Facts K W0 X) :
    M2.IsCov (M2.adPair X K.b) (M2.adTriple X K.b) (changeA K W0 X) ∧
      M2.HasCovInv (M2.adPair X K.b) (M2.adTriple X K.b) (changeA K W0 X) ∧ jfrak (changeA K W0 X) 2 = 0 := by
  have aP := anti_pair X K.b
  have aT := anti_triple X K.b
  have c21 := cov_mul (cov_F2 h) (cov_F1 h)
  have c3 := cov_mul (cov_C2 h) c21
  have c4 := cov_mul (cov_F3 h) c3
  have c5 := cov_mul (cov_S K X) c4
  have c6 := cov_mul (cov_F5 h) c5
  rw [A_eq h]
  refine ⟨c6.1, c6.2, ?_⟩
  refine jfrak_mul hC aP aP aT (cov_F5 h) c5 (jfrak_F5 hC h) ?_
  refine jfrak_mul hC aP aP aT (cov_S K X) c4 (jfrak_S hC K X) ?_
  refine jfrak_mul hC aP aP aT (cov_F3 h) c3 (jfrak_F3 hC h) ?_
  refine jfrak_mul hC aP aT aT (cov_C2 h) c21 (jfrak_C2 hC h) ?_
  exact jfrak_mul hC aT aT aT (cov_F2 h) (cov_F1 h) (jfrak_F2 hC h) (jfrak_F1 hC h)

end YMFlow.M2.Proofs.ChangeVariables
