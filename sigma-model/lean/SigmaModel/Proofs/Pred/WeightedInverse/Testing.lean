module

public import SigmaModel.Proofs.Pred.WeightedInverse.Weight

/-! Testing the equation against a square-summable weighted field, P2:L2415–2418. -/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred ObsFold

private theorem abs_product_summable {X : Type} {f g : X → ℝ}
    (hf : Summable (fun x => f x^2)) (hg : Summable (fun x => g x^2)) :
    Summable (fun x => f x * g x) :=
  (by simpa [Real.norm_eq_abs] using (square_cauchy hf hg).1 :
    Summable (fun x => ‖f x * g x‖)).of_norm

/-- Discrete summation by parts for square-summable fields. -/
theorem divergence_pair {u : Lattice → ℝ} {g : Edge → ℝ}
    (hu : Summable (fun x => u x^2)) (hg : Summable (fun e => g e^2)) :
    Summable (fun x => u x * div g x) ∧
      (∑' x, u x * div g x) = ∑' e : Edge, grad u e * g e := by
  have hg' (j : Fin 2) : Summable (fun x => g (x,j)^2) :=
    hg.comp_injective (fun _ _ h => congrArg Prod.fst h)
  have h₁ (j : Fin 2) : Summable (fun x => u (x + unitStep j) * g (x,j)) :=
    abs_product_summable ((Equiv.addRight (unitStep j)).summable_iff.mpr hu) (hg' j)
  have h₂ (j : Fin 2) : Summable (fun x => u x * g (x,j)) :=
    abs_product_summable hu (hg' j)
  have h₃ (j : Fin 2) : Summable (fun x => u x * g (x - unitStep j,j)) := by
    simpa [Function.comp_def] using
      (Equiv.subRight (unitStep j)).summable_iff.mpr (h₁ j)
  have h₄ (j : Fin 2) :
      (∑' x, u x * g (x - unitStep j,j)) =
        ∑' x, u (x + unitStep j) * g (x,j) := by
    simpa using (Equiv.subRight (unitStep j)).tsum_eq
      (fun x => u (x + unitStep j) * g (x,j))
  have h₅ (j : Fin 2) : Summable (fun x => u x * (g (x-unitStep j,j) - g (x,j))) := by
    simpa [mul_sub] using (h₃ j).sub (h₂ j)
  refine ⟨?_, ?_⟩
  · simp only [div, Finset.mul_sum]
    exact summable_sum fun j _ => h₅ j
  · simp only [div, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun j _ => h₅ j)]
    have h := abs_product_summable (square_grad hu) hg
    rw [← (Equiv.prodComm (Fin 2) Lattice).tsum_eq (fun e : Edge => grad u e * g e)]
    have hh : Summable (fun p : Fin 2 × Lattice => grad u (p.2,p.1) * g (p.2,p.1)) :=
      (Equiv.prodComm (Fin 2) Lattice).summable_iff.mpr h
    change _ = ∑' p : Fin 2 × Lattice, grad u (p.2,p.1) * g (p.2,p.1)
    rw [hh.tsum_prod, tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    change (∑' x, u x * (g (x-unitStep j,j)-g (x,j))) =
      ∑' x, (u (x+unitStep j)-u x) * g (x,j)
    simp only [mul_sub, sub_mul]
    rw [(h₃ j).tsum_sub (h₂ j), (h₁ j).tsum_sub (h₂ j), h₄ j]

/-- The weighted quadratic test in double-series form. -/
theorem test_equation {A : Lattice → Lattice → ℝ} {u f : Lattice → ℝ}
    {g : Edge → ℝ} (ha : AbsBound A) (hsol : Solves A u f g)
    {W : Lattice → ℝ} (hW : Summable (fun x => W x^2))
    (hf : Summable (fun x => f x^2)) (hg : Summable (fun e => g e^2)) :
    (∑' p : Lattice × Lattice, W p.1 * A p.1 p.2 * u p.2) =
      (∑' x, W x * f x) + ∑' e : Edge, grad W e * g e := by
  rw [(bilinear_summable ha hW hsol.1).of_norm.tsum_prod]
  simp only [mul_assoc, tsum_mul_left, (hsol.2 _).tsum_eq, mul_add]
  rw [(abs_product_summable hW hf).tsum_add (divergence_pair hW hg).1,
    (divergence_pair hW hg).2]

/-- Symmetrizing the test with the exponential weight gives the unweighted
quadratic form plus the cosh error. -/
theorem symmetrize_test {A : Lattice → Lattice → ℝ} (ha : AbsBound A)
    (hsym : ∀ x y, A x y = A y x)
    {u w : Lattice → ℝ}
    (hu : Summable (fun x => u x^2))
    (hv : Summable (fun x => (Real.exp (w x) * u x)^2))
    (hW : Summable (fun x => (Real.exp (w x) * (Real.exp (w x) * u x))^2))
    (hE : Summable (fun p : Lattice × Lattice =>
      |(Real.exp (w p.1) * u p.1) *
        (A p.1 p.2 * (Real.cosh (w p.1-w p.2)-1)) *
        (Real.exp (w p.2) * u p.2)|)) :
    let v x := Real.exp (w x) * u x
    let W x := Real.exp (w x) * v x
    (∑' p : Lattice × Lattice, W p.1 * A p.1 p.2 * u p.2) =
      planeQuadratic A v + ∑' p : Lattice × Lattice,
        v p.1 * (A p.1 p.2 * (Real.cosh (w p.1-w p.2)-1)) * v p.2 := by
  intro v W
  let F (p : Lattice × Lattice) := W p.1 * A p.1 p.2 * u p.2
  let J (p : Lattice × Lattice) := F (p.2,p.1)
  let K (p : Lattice × Lattice) := v p.1 * A p.1 p.2 * v p.2
  let E (p : Lattice × Lattice) :=
    v p.1 * (A p.1 p.2 * (Real.cosh (w p.1-w p.2)-1)) * v p.2
  have hF : Summable F := (bilinear_summable ha hW hu).of_norm
  have hJ : Summable J := (Equiv.prodComm Lattice Lattice).summable_iff.mpr hF
  have hK : Summable K := (bilinear_summable ha hv hv).of_norm
  have hE' : Summable E := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hE
  have he (p : Lattice × Lattice) : (F p + J p)/2 = K p + E p := by
    dsimp [F, J, K, E, W, v]
    rw [hsym p.2 p.1, Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub]
    field_simp
    ring
  have hsum : (∑' p, (F p + J p)/2) = ∑' p, (K p + E p) := tsum_congr he
  rw [tsum_div_const, hF.tsum_add hJ, hK.tsum_add hE'] at hsum
  have hswap : (∑' p, J p) = ∑' p, F p := (Equiv.prodComm Lattice Lattice).tsum_eq F
  rw [hswap] at hsum
  rw [quadratic_pair ha hv]
  linarith

end SigmaModel.CutInverse

