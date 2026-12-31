module

public import YMFlow.M3.Proofs.Kernels.LatSymb
public import YMFlow.M3.Proofs.Kernels.StarAs
public import YMFlow.M3.Proofs.Kernels.MatSy

/-!
# l.kernels, helper: the padded index

Links and points are one index `Option Dir × LieIdx N` (`some i` a link of direction `i`, `none` a point), so that the
symbols of all kernels are square matrices and the star product `stp` (StarAs) applies. The entries of `stp F X` at a
row of a padded symbol `F` are the lattice symbols `SS` of LatMat.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ}

/-- The padded index: a type (`some i` for links, `none` for points) and a colour. -/
abbrev Ui (N : ℕ) : Type := Option Dir × LieIdx N

/-- `1 ⊗ ad_X` on the padded index. -/
def AmU (X : Lie N) : Matrix (Ui N) (Ui N) ℂ := fun p p' => if p.1 = p'.1 then ((adMat X p.2 p'.2 : ℝ) : ℂ) else 0

lemma AmU_mul_apply (X : Lie N) (M : Matrix (Ui N) (Ui N) ℂ) (o : Option Dir) (γ : LieIdx N) (p'' : Ui N) :
    (AmU X * M) (o, γ) p'' = ∑ γ', ((adMat X γ γ' : ℝ) : ℂ) * M (o, γ') p'' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single o]
  · simp [AmU]
  · intro o' _ ho'
    simp [AmU, Ne.symm ho']
  · simp

lemma AmU_pow_mul (X : Lie N) (e : ℕ) (M : Matrix (Ui N) (Ui N) ℂ) (p p'' : Ui N) :
    (AmU X ^ e * M) p p'' = ∑ γ, (((adMat X ^ e) p.2 γ : ℝ) : ℂ) * M (p.1, γ) p'' := by
  induction e generalizing M with
  | zero =>
    simp only [pow_zero, one_mul, Matrix.one_apply]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  | succ e ih =>
    rw [pow_succ, mul_assoc, ih]
    simp only [AmU_mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, pow_succ, Matrix.mul_apply]
    push_cast
    rfl

section Entry

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pdM_apply {F : (Dir → ℝ) → Matrix ι ι ℂ} {k : Dir → ℝ} (hF : DifferentiableAt ℝ F k) (b : Dir) (i j : ι) :
    pdM b F k i j = pd b (fun k => F k i j) k := by
  have h := (entL i j).hasFDerivAt.comp k hF.hasFDerivAt
  simp only [pd, pdM]
  rw [show (fun k => F k i j) = (entL i j) ∘ F from rfl, h.fderiv]
  rfl

end Entry

/-! ## Rows of padded symbols -/

section Rows

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {S S' T T' : Type} [Fintype T'] {Ls : LatSite S T} {Ls' : LatSite S' T'} {f : ℕ → S → S' → LieEnd N}
    {emb : T → Option Dir} {emb' : T' → Option Dir}

variable {F Y : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ} {k : Dir → ℝ}

end Rows

end YMFlow.M3.Proofs.Kernels
