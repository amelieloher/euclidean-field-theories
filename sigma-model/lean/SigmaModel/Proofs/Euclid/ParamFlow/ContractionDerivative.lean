module

public import SigmaModel.Proofs.Euclid.ParamFlow.Contraction
public import SigmaModel.Statements.Euclid.Response
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Differentiation of finite contractions, with a separate derivative term
for each response block. P2:L2627–2633. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Finset

noncomputable section

variable {κ B I : Type} [Fintype κ] [DecidableEq κ] [DecidableEq B] [Fintype I]
  {p : κ → ℝ} {k : κ}

theorem coordDeriv_sum {A : Type} (s : Finset A) (f : A → (κ → ℝ) → ℝ)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) p) :
    Bg.coordDeriv k (fun q => ∑ a ∈ s, f a q) p =
      ∑ a ∈ s, Bg.coordDeriv k (f a) p := by
  simp only [Bg.coordDeriv,fderiv_fun_sum hf,_root_.sum_apply]

theorem coordDeriv_mul {f g : (κ → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Bg.coordDeriv k (fun q => f q * g q) p =
      Bg.coordDeriv k f p * g p + f p * Bg.coordDeriv k g p := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) p (Pi.single k 1) = _
  rw [h]
  simp [Bg.coordDeriv]
  ring

theorem coordDeriv_prod {A : Type} [Fintype A] [DecidableEq A]
    (w : A → (κ → ℝ) → ℝ) (hw : ∀ a, DifferentiableAt ℝ (w a) p) :
    Bg.coordDeriv k (fun q => ∏ a, w a q) p =
      ∑ a, ∏ j, if j = a then Bg.coordDeriv k (w j) p else w j p := by
  have h := (HasFDerivAt.finsetProd (u := (univ : Finset A))
    (fun a _ => (hw a).hasFDerivAt)).fderiv
  have he : fderiv ℝ (fun q => ∏ a, w a q) p = _ := h
  simp only [Bg.coordDeriv,he,_root_.sum_apply,
    smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [← insert_erase (mem_univ a),prod_insert (notMem_erase _ _)]
  rw [ite_eq_left rfl,mul_comm]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (ne_of_mem_erase hj)]

omit [DecidableEq κ] in
theorem blockContract_smooth {U : Set (κ → ℝ)} (Q : Finset B)
    (g : List I → (κ → ℝ) → ℝ) (w : B → I → (κ → ℝ) → ℝ)
    (hg : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (g l) U)
    (hw : ∀ b i, ContDiffOn ℝ (⊤ : ℕ∞) (w b i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => blockContract Q (fun l => g l q)
      (fun b i => w b i q)) U := by
  classical
  unfold blockContract
  exact ContDiffOn.sum (fun C _ =>
    (hg _).mul (contDiffOn_prod (fun b _ => hw b (C b))))

/-- Differentiating a contraction differentiates the outer tensor once, or
differentiates exactly one of the block weights. -/
theorem coordDeriv_blockContract (Q : Finset B)
    (g : List I → (κ → ℝ) → ℝ) (w : B → I → (κ → ℝ) → ℝ)
    (hg : ∀ l, DifferentiableAt ℝ (g l) p)
    (hw : ∀ b i, DifferentiableAt ℝ (w b i) p) :
    Bg.coordDeriv k (fun q => blockContract Q (fun l => g l q)
      (fun b i => w b i q)) p =
      blockContract Q (fun l => Bg.coordDeriv k (g l) p) (fun b i => w b i p) +
        ∑ b ∈ Q, blockContract Q (fun l => g l p)
          (fun j i => if j = b then Bg.coordDeriv k (w j i) p else w j i p) := by
  classical
  unfold blockContract
  have hprod (C : Q → I) : DifferentiableAt ℝ (fun q => ∏ b : Q, w b (C b) q) p :=
    (HasFDerivAt.finsetProd (u := (univ : Finset Q))
      (fun b _ => (hw b (C b)).hasFDerivAt)).differentiableAt
  have hsum := coordDeriv_sum (p := p) (k := k) (univ : Finset (Q → I))
    (fun C q => g (Q.attach.toList.map C) q * ∏ b : Q, w b (C b) q)
    (fun C _ => (hg _).mul (hprod C))
  rw [hsum]
  have hP (C : Q → I) := coordDeriv_prod (p := p) (k := k)
    (fun (b : ↥Q) => w b (C b)) (fun b => hw b (C b))
  simp_rw [coordDeriv_mul (hg _) (hprod _),hP,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm,← sum_attach Q]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro C _
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases h : j = b
  · subst j
    simp
  · have h' : j.val ≠ b.val := fun hval => h (Subtype.ext hval)
    simp only [ite_eq_right h,ite_eq_right h']

end

end SigmaModel.EuclidParamFlowTools
