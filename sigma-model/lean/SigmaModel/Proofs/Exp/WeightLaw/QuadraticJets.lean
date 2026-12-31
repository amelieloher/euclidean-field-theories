module

public import SigmaModel.Proofs.Exp.TransferBound.Budget

/-! # Quadratic Gaussian log-density jet differences (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Telescoping three factors, their jet difference has a bound with one factor of the error. -/
theorem triple_jet_difference {r : ℕ} {x : E} {f f' g g' h h' : E → ℝ}
    {A B C a b c : ℝ}
    (_hf : JetAt r f x A) (hg : JetAt r g x B) (hh : JetAt r h x C)
    (hf' : JetAt r f' x A) (hg' : JetAt r g' x B)
    (hdf : JetAt r (fun z => f z-f' z) x a)
    (hdg : JetAt r (fun z => g z-g' z) x b)
    (hdh : JetAt r (fun z => h z-h' z) x c) :
    JetAt r (fun z => f z*g z*h z-f' z*g' z*h' z) x
      ((2:ℝ)^(2*r)*(a*B*C+A*b*C+A*B*c)) := by
  have h₁ := (hdf.mul hg).mul hh
  have h₂ := (hf'.mul hdg).mul hh
  have h₃ := (hf'.mul hg').mul hdh
  have hd := (h₁.add h₂).add h₃
  have hb := hd.mono (show _ ≤ (2:ℝ)^(2*r)*(a*B*C+A*b*C+A*B*c) by
    rw [show 2*r = r*2 by omega, pow_mul, pow_two]
    ring_nf
    exact le_rfl)
  apply hb.congr
  exact Filter.Eventually.of_forall fun z => by ring

/-- The difference in two log-density jets, including a common chart Jacobian which cancels.
All hypotheses are pointwise jet bounds for the finite vectors and coefficient matrices. -/
theorem quadratic_log_difference {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (D D' : E → Matrix ι ι ℝ) (y y' : E → ι → ℝ) (l l' q : E → ℝ)
    (x : E) (B M b m d : ℝ)
    (hl : JetAt r (fun z => l z-l' z) x d)
    (hD : ∀ i j, JetAt r (fun z => D z i j) x B)
    (hD' : ∀ i j, JetAt r (fun z => D' z i j) x B)
    (hd : ∀ i j, JetAt r (fun z => D z i j-D' z i j) x b)
    (hy : ∀ i, JetAt r (fun z => y z i) x M)
    (hy' : ∀ i, JetAt r (fun z => y' z i) x M)
    (hm : ∀ i, JetAt r (fun z => y z i-y' z i) x m) :
    JetAt r (fun z => (-(1/2:ℝ)*(l z + y z ⬝ᵥ (D z *ᵥ y z))+q z) -
      (-(1/2:ℝ)*(l' z + y' z ⬝ᵥ (D' z *ᵥ y' z))+q z)) x
      ((d+(Fintype.card ι : ℝ)^2*(2:ℝ)^(2*r)*(m*B*M+M*b*M+M*B*m))/2) := by
  let A := (2:ℝ)^(2*r)*(m*B*M+M*b*M+M*B*m)
  have h₁ (i j : ι) : JetAt r
      (fun z => y z i * D z i j * y z j - y' z i * D' z i j * y' z j) x A :=
    triple_jet_difference (hy i) (hD i j) (hy j) (hy' i) (hD' i j) (hm i) (hd i j) (hm j)
  have h₂ (i : ι) := JetAt.sum Finset.univ (fun j _ => h₁ i j)
  have h₃ := JetAt.sum Finset.univ (fun i _ => h₂ i)
  have h := (hl.add h₃).smul (-(1/2:ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at h
  apply (h.mono (by dsimp [A]; ring_nf; exact le_rfl)).congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    ring

end SigmaModel.WeightLaw
