module

public import SigmaModel.Proofs.Spin.Covariance.NearLeading
public import SigmaModel.Proofs.Spin.Covariance.LevelGeometry

/-! L3688–L3691 and L3699. Compare the auxiliary bilinear form with
the periodically folded leading covariance, with uniform tail errors. -/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus SpinSource SpinContraction
open scoped Matrix

/-- The leading term in the chart is bounded by the row masses and
the uniformly bounded kernel entries. -/
theorem near_leading_bound {I : Type} [Fintype I] (p q : I → ℝ) (C : I → I → ℝ)
    (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hp : ∑ u, |p u| ≤ B) (hq : ∑ u, |q u| ≤ B)
    (hC : ∀ u v, |C u v| ≤ K) :
    |∑ u, ∑ v, p u*C u v*q v| ≤ K*B^2 := by
  calc
    _ ≤ ∑ u, ∑ v, |p u*C u v*q v| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ u, ∑ v, |p u| * K * |q v| := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      simp only [abs_mul]
      gcongr
      exact hC u v
    _ = K*(∑ u, |p u|)*(∑ v, |q v|) := by
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
      ring
    _ ≤ _ := by rw [pow_two,← mul_assoc]; gcongr

/-- The absolute mass budget follows from the same weighted budget used in
the chart computation. -/
theorem exp_row_abs {I : Type} [Fintype I] (d p : I → ℝ) (η B : ℝ)
    (hη : 0 ≤ η) (hd : ∀ u, 0 ≤ d u) (hp : ∑ u, Real.exp (η*d u)*|p u| ≤ B) :
    ∑ u, |p u| ≤ B :=
  (Finset.sum_le_sum fun u _ => le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hη (hd u)))).trans hp

/-- Two truncations and the near kernel comparison contribute only tails at
the input-window radius. -/
theorem near_leading_compare {L r : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
    {Γ : Type} [AddGroup Γ] (T : Periods G) (P : PeriodQuotient Γ Lattice G)
    (hproj : P.proj = T.proj) (hlift : P.lift = T.lift) (hLong : T.Long (24*r))
    (g : StepGrid) (hg : g.IsLawful) (hside : g.side = L) (hr : L ≤ r)
    (o o' : Lattice) (x : spinWindow o r) (y : spinWindow o' r)
    (hx : x.1 = o) (hy : y.1 = o') (p q : Lattice → ℝ)
    (η B K : ℝ) (hη : 0 < η) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : StarLe η o p B) (hq : StarLe η o' q B) (hpm : HasSum p 1)
    (A : NearPairRows (L := L) T g o o' x y p q η (1+2*B))
    (hnear : T.dist (T.proj o) (T.proj o') ≤ (r:ℝ)/2)
    (C : Lattice → Lattice → ℝ)
    (hC : KernelLe (fun x y => euclNorm (x-y)) η C K K)
    (hCi : P.Invariant P C)
    (hblock : ∀ x y Z, C (x+g.mat *ᵥ Z) (y+g.mat *ᵥ Z) = C x y)
    (τ : ℝ) (ht : Real.exp (-η*((r:ℝ)/10)) ≤ τ) :
    let U := (spinAux L r).per 0
    let C₀ := foldKernel U.lift U.proj C
    let C₁ := foldKernel T.lift T.proj C
    |(∑ u, ∑ v, A.fineFirst u*C₀ u v*A.fineSecond v) -
      ∑ u : G, ∑ v : G, (∑' i : {i // T.proj i = u}, p i.1)*C₁ u v*
        (∑' j : {j // T.proj j = v}, q j.1)| ≤
      (2*K*(1+2*B)^2+2*K*(1+3*B)*B)*τ := by
  intro U C₀ C₁
  let l := ∑ u : spinWindow o r, ∑ v : spinWindow o' r,
    spinSharp x r p u*C₁ (T.proj u.1) (T.proj v.1)*spinSharp y r q v
  let a := ∑ u, ∑ v, A.fineFirst u*C₀ u v*A.fineSecond v
  let b := ∑ u : G, ∑ v : G, (∑' i : {i // T.proj i = u}, p i.1)*C₁ u v*
    (∑' j : {j // T.proj j = v}, q j.1)
  have h₁ := near_pair_leading T P hproj hlift hLong g hg hside hr o o' x y hx
    p q η B K hη hB hK hp hpm A hnear C hC hCi hblock
  have h₂ := period_sharp_mixed T x y hx hy p q η B K hη hB hK hp hq hpm C₁
    (folded_entry_bound T η K hη.le C hC)
  have he : Real.exp (-η*r) ≤ τ := (Real.exp_le_exp.mpr (by
    nlinarith only [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) r)])).trans ht
  change |a-l| ≤ _ at h₁
  change |l-b| ≤ _ at h₂
  change |a-b| ≤ _
  rw [show a-b = (a-l)+(l-b) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*K by positivity)) (sq_nonneg (1+2*B))
  have h₄ := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*K*(1+3*B)*B by positivity)
  linarith only [h₃,h₄]

end SigmaModel.SpinCovarianceProof
