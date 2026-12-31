module

public import YMFlow.M2.Proofs.NormEquiv.Slots

/-!
# x.normequiv, `PartLocal`: from kernels to a local polynomial

`polyOf P d = Σ_{k ≤ d} Σ_s P_k(s) Π_i X_{s_i}`; a kernel vanishing at the slots of the tree only
sees the free slots, which are variables. The locality sum `lsum` of M1 `IsLocalAt` is subadditive.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.NormEquiv

open YMFlow YMFlow.M2

variable {N b : ℕ} {Lc Lf : ℕ+}

/-- The polynomial in the variables of M1 of kernels on the mixed slots. -/
private def polyOf (b : ℕ) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) :
    MvPolynomial (LocalVar b Lc Lf N) ℝ :=
  ∑ k ∈ Finset.range (d + 1), ∑ s : Fin k → Slot Lc Lf N,
    MvPolynomial.C (P k s) * ∏ i, MvPolynomial.X (varOf b (s i))

private theorem totalDegree_polyOf (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) :
    (polyOf b P d).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk =>
    MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp only [MvPolynomial.totalDegree_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- The hypothesis of `PartLocal` on the tree. -/
private def TreeZero (b : ℕ) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) : Prop :=
  ∀ (d' : ℕ) (s : Fin d' → (Link (Torus Lf) ⊕ Link (Torus Lc)) × LieIdx N),
    (∃ (k : Fin d') (e : Link (Torus Lf)), (s k).1 = Sum.inl e ∧ inTreeT b e) → P d' s = 0

private theorem free_of_ne {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} (hT : TreeZero b P) {k : ℕ}
    {s : Fin k → Slot Lc Lf N} (h0 : P k s ≠ 0) (i : Fin k) : SlotFree b (s i) :=
  fun e he ht => h0 (hT k s ⟨i, e, he, ht⟩)

private theorem eval_polyOf {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} (d : ℕ) (hT : TreeZero b P)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    localEval (polyOf b P d) A B = polyEvalT P d (Sum.elim A B) := by
  simp only [localEval, polyOf, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    polyEvalT, kernEvalT]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h0 : P k s = 0
  · simp [h0]
  · congr 1
    exact Finset.prod_congr rfl fun i _ => val_varOf A B (free_of_ne hT h0 i)

/-! ### The locality sum -/

/-- The sum of M1 `IsLocalAt`. -/
private def lsum (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ)
    (g : MvPolynomial (LocalVar b Lc Lf N) ℝ) : ℝ :=
  ∑ s ∈ g.support, Real.exp (ν * (s.support.sup fun v => LocalVar.dist h 𝒴 v : ℕ)) *
    |MvPolynomial.coeff s g|

private theorem lsum_eq (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ)
    {g : MvPolynomial (LocalVar b Lc Lf N) ℝ} {S : Finset (LocalVar b Lc Lf N →₀ ℕ)} (hS : g.support ⊆ S) :
    lsum h 𝒴 ν g = ∑ s ∈ S, Real.exp (ν * (s.support.sup fun v => LocalVar.dist h 𝒴 v : ℕ)) *
      |MvPolynomial.coeff s g| := by
  refine Finset.sum_subset hS fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs, abs_zero, mul_zero]

private theorem lsum_add (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ)
    (g₁ g₂ : MvPolynomial (LocalVar b Lc Lf N) ℝ) : lsum h 𝒴 ν (g₁ + g₂) ≤ lsum h 𝒴 ν g₁ + lsum h 𝒴 ν g₂ := by
  classical
  rw [lsum_eq h 𝒴 ν MvPolynomial.support_add, lsum_eq h 𝒴 ν Finset.subset_union_left,
    lsum_eq h 𝒴 ν Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [MvPolynomial.coeff_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le

private theorem lsum_zero (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ) :
    lsum h 𝒴 ν (0 : MvPolynomial (LocalVar b Lc Lf N) ℝ) = 0 := by
  simp [lsum]

private theorem mem_support_sum_single {α ι : Type} [Fintype ι] [DecidableEq α] (v : ι → α) (x : α) :
    x ∈ (∑ i, Finsupp.single (v i) (1 : ℕ)).support ↔ ∃ i, v i = x := by
  simp [Finsupp.single_apply]

private theorem lsum_term (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} (hT : TreeZero b P) (k : ℕ) (s : Fin k → Slot Lc Lf N) :
    lsum h 𝒴 ν (MvPolynomial.C (P k s) * ∏ i, MvPolynomial.X (varOf b (s i))) ≤
      Real.exp (ν * posRadius (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) (fun i => (s i).1)) * |P k s| := by
  classical
  by_cases h0 : P k s = 0
  · simp [h0, lsum_zero]
  have hm : MvPolynomial.C (P k s) * ∏ i, MvPolynomial.X (varOf b (s i)) =
      MvPolynomial.monomial (∑ i, Finsupp.single (varOf b (s i)) 1) (P k s) := by
    rw [MvPolynomial.monomial_sum_index]
    rfl
  rw [hm, lsum_eq h 𝒴 ν (MvPolynomial.support_monomial_subset), Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]
  refine le_of_eq (congrArg₂ _ (congrArg Real.exp (congrArg (ν * ·) (congrArg Nat.cast ?_))) rfl)
  rw [← univ_sup_eq _ (fun i => varOf b (s i)) _ (fun i => (mem_support_sum_single _ _).mpr ⟨i, rfl⟩)
    fun x hx => (mem_support_sum_single _ _).mp hx]
  unfold posRadius
  exact Finset.sup_congr rfl fun i _ => dist_varOf h 𝒴 (free_of_ne hT h0 i)

private theorem isLocal_polyOf (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ) (d : ℕ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} (hT : TreeZero b P)
    (hP : polyLocNorm (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) ν P ≤ 1) :
    IsLocalAt h (polyOf b P d) 𝒴 ν := by
  let ρ : (k : ℕ) → (Fin k → Slot Lc Lf N) → ℝ := fun k s =>
    Real.exp (ν * posRadius (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) (fun i => (s i).1))
  have h1 : lsum h 𝒴 ν (polyOf b P d) ≤ ∑ k ∈ Finset.range (d + 1), ∑ s, ρ k s * |P k s| :=
    (Finset.le_sum_of_subadditive (lsum h 𝒴 ν) (lsum_zero h 𝒴 ν).le (lsum_add h 𝒴 ν) _ _).trans
      (Finset.sum_le_sum fun k _ =>
        (Finset.le_sum_of_subadditive (lsum h 𝒴 ν) (lsum_zero h 𝒴 ν).le (lsum_add h 𝒴 ν) _ _).trans
          (Finset.sum_le_sum fun s _ => lsum_term h 𝒴 ν hT k s))
  have h2 : ENNReal.ofReal (∑ k ∈ Finset.range (d + 1), ∑ s, ρ k s * |P k s|) ≤ 1 := by
    refine le_trans ?_ hP
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun s _ => by positivity]
    refine (Finset.sum_le_sum fun k _ => le_of_eq ?_).trans (ENNReal.sum_le_tsum _)
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => by positivity, tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ← Real.enorm_eq_ofReal_abs]
    rfl
  exact h1.trans (ENNReal.ofReal_le_one.mp h2)

/-- `PartLocal`, second half: kernels vanishing on the tree with locality norm at most one give a local
polynomial. -/
theorem partLocal_reverse (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ) (d : ℕ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
    (hT : ∀ (d' : ℕ) (s : Fin d' → (Link (Torus Lf) ⊕ Link (Torus Lc)) × LieIdx N),
      (∃ (k : Fin d') (e : Link (Torus Lf)), (s k).1 = Sum.inl e ∧ inTreeT b e) → P d' s = 0)
    (hP : polyLocNorm (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) ν P ≤ 1) :
    ∃ f : MvPolynomial (LocalVar b Lc Lf N) ℝ, f.totalDegree ≤ d ∧ IsLocalAt h f 𝒴 ν ∧
      ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        localEval f A B = polyEvalT P d (Sum.elim A B) :=
  ⟨polyOf b P d, totalDegree_polyOf P d, isLocal_polyOf h 𝒴 ν d hT hP, eval_polyOf d hT⟩

end YMFlow.M2.Proofs.NormEquiv
