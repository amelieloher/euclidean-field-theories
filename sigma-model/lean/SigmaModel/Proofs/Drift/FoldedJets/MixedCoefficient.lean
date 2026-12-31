module

public import SigmaModel.Proofs.Drift.MapRegularity.GaussianCorrection
public import SigmaModel.Proofs.Drift.FiniteConditional.Calculus

/-!
# Commuting a finite polynomial coefficient with an external derivative,
L2264–2271. The monomial separation adapts sigma-model,
SigmaModel/Proofs/Drift/MapRegularity/GaussianCorrection.lean.

-/

public section

namespace SigmaModel.DriftFoldedJets

open MvPolynomial Finset DriftFiniteConditionalAux

theorem polynomial_mixed_coeff {ι η E : Type} [Fintype ι] [Fintype η]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {j m : ℕ}
    (p : MvPolynomial (ι ⊕ η) ℝ) (a : ℝ → ι → ℝ) (b : E → η → ℝ)
    (x : E) (w : Fin m → E)
    (ha : ∀ i, ContDiffAt ℝ j (fun t => a t i) 0)
    (hb : ∀ i, ContDiffAt ℝ m (fun v => b v i) x) :
    driftFiniteCoeff j
      (fun t => iteratedFDeriv ℝ m (fun v => p.eval (Sum.elim (a t) (b v))) x w) =
      iteratedFDeriv ℝ m
        (fun v => driftFiniteCoeff j (fun t => p.eval (Sum.elim (a t) (b v)))) x w := by
  classical
  let A (e : (ι ⊕ η) →₀ ℕ) (t : ℝ) := p.coeff e * ∏ i : ι, a t i ^ e (.inl i)
  let B (e : (ι ⊕ η) →₀ ℕ) (v : E) := ∏ i : η, b v i ^ e (.inr i)
  have hA (e : (ι ⊕ η) →₀ ℕ) : ContDiffAt ℝ j (A e) 0 :=
    contDiffAt_const.mul (contDiffAt_prod fun i _ => (ha i).pow _)
  have hB (e : (ι ⊕ η) →₀ ℕ) : ContDiffAt ℝ m (B e) x :=
    contDiffAt_prod fun i _ => (hb i).pow _
  have he (t : ℝ) (v : E) : p.eval (Sum.elim (a t) (b v)) =
      ∑ e ∈ p.support, A e t * B e v := by
    conv_lhs => rw [p.as_sum]
    simp only [eval_sum,eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,A,B,mul_assoc]
  have houter (t : ℝ) :
      iteratedFDeriv ℝ m (fun v => p.eval (Sum.elim (a t) (b v))) x w =
        ∑ e ∈ p.support, A e t * iteratedFDeriv ℝ m (B e) x w := by
    rw [funext (he t), iteratedFDeriv_fun_sum_apply
      (fun e _ => (contDiffAt_const (c := A e t)).mul (hB e)), _root_.sum_apply]
    apply sum_congr rfl
    intro e _
    change iteratedFDeriv ℝ m (fun v => A e t • B e v) x w = _
    rw [iteratedFDeriv_const_smul_apply' (hB e)]
    rfl
  have htime (v : E) :
      driftFiniteCoeff j (fun t => p.eval (Sum.elim (a t) (b v))) =
        ∑ e ∈ p.support, driftFiniteCoeff j (A e) * B e v := by
    simp_rw [he]
    unfold driftFiniteCoeff
    rw [iteratedDeriv_fun_sum (fun e _ => (hA e).mul contDiffAt_const), Finset.sum_div]
    apply sum_congr rfl
    intro e _
    rw [iteratedDeriv_mul_const_field]
    ring
  simp_rw [houter,htime]
  rw [iteratedFDeriv_fun_sum_apply (fun e _ => contDiffAt_const.mul (hB e)),
    _root_.sum_apply]
  unfold driftFiniteCoeff
  rw [iteratedDeriv_fun_sum (fun e _ => (hA e).mul contDiffAt_const), Finset.sum_div]
  apply sum_congr rfl
  intro e _
  rw [iteratedDeriv_mul_const_field]
  change _ = iteratedFDeriv ℝ m
    (fun v => (iteratedDeriv j (A e) 0 / j.factorial) • B e v) x w
  rw [iteratedFDeriv_const_smul_apply' (hB e)]
  simp only [smul_apply,smul_eq_mul]
  ring

end SigmaModel.DriftFoldedJets
