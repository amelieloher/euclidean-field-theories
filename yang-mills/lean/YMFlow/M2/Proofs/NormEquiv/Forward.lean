module

public import YMFlow.M2.Proofs.NormEquiv.Slots

/-!
# x.normequiv, `PartLocal`: from a local polynomial to kernels

A monomial `m` of the variables of M1 is the tuple of slots `tupleOf m` (its variables with multiplicity,
in the order of `Multiset.toList`); the kernel `kernOf f` puts the coefficient of `m` at this tuple.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.NormEquiv

open YMFlow YMFlow.M2

variable {N b : ℕ} {Lc Lf : ℕ+}

/-- The list of slots of a monomial. -/
private def listOf (m : LocalVar b Lc Lf N →₀ ℕ) : List (Slot Lc Lf N) :=
  (Finsupp.toMultiset m).toList.map slotOf

/-- The tuple of slots of a monomial. -/
private def tupleOf (m : LocalVar b Lc Lf N →₀ ℕ) : Σ n, Fin n → Slot Lc Lf N :=
  List.equivSigmaTuple (listOf m)

open Classical in
/-- The kernels of a polynomial in the variables of M1. -/
private def kernOf (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) : MFam (Link (Torus Lf)) (Link (Torus Lc)) N :=
  fun k s => ∑ m ∈ f.support,
    if (⟨k, s⟩ : Σ n, Fin n → Slot Lc Lf N) = tupleOf m then MvPolynomial.coeff m f else 0

private theorem tupleOf_fst (m : LocalVar b Lc Lf N →₀ ℕ) : (tupleOf m).1 = m.sum fun _ e => e := by
  simp only [tupleOf, listOf, List.equivSigmaTuple, Equiv.coe_fn_mk, List.length_map,
    Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

private theorem mem_listOf {m : LocalVar b Lc Lf N →₀ ℕ} {x : Slot Lc Lf N} :
    x ∈ listOf m ↔ x ∈ m.support.image slotOf := by
  simp [listOf, Finsupp.mem_toMultiset]

/-- The product over the tuple of a monomial is the value of the monomial. -/
private theorem prod_tupleOf (g : Slot Lc Lf N → ℝ) (m : LocalVar b Lc Lf N →₀ ℕ) :
    ∏ i, g ((tupleOf m).2 i) = m.prod fun v n => g (slotOf v) ^ n := by
  have h1 : ∏ i, g ((tupleOf m).2 i) = ((listOf m).map g).prod := by
    rw [← List.prod_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (listOf m) g
  rw [h1, listOf, List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

/-- The radius of the tuple of a monomial is the largest distance of its variables. -/
private theorem radius_tupleOf (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc)))
    (m : LocalVar b Lc Lf N →₀ ℕ) :
    posRadius (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) (fun i => ((tupleOf m).2 i).1) =
      m.support.sup fun v => LocalVar.dist h 𝒴 v := by
  unfold posRadius
  have hs : (m.support.sup fun v => LocalVar.dist h 𝒴 v) = (m.support.image slotOf).sup
      (fun x => posDistTo (𝒴.image (coarsePosT b Lf)) (posAllT b Lc Lf x.1)) := by
    rw [Finset.sup_image]
    exact Finset.sup_congr rfl fun v _ => dist_slotOf h 𝒴 v
  rw [hs]
  refine univ_sup_eq _ (fun i => (tupleOf m).2 i)
    (fun x => posDistTo (𝒴.image (coarsePosT b Lf)) (posAllT b Lc Lf x.1))
    (fun i => mem_listOf.mp (List.get_mem _ _)) fun x hx => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_listOf.mpr hx)
  exact ⟨i, hi⟩

private theorem deg_le {f : MvPolynomial (LocalVar b Lc Lf N) ℝ} {d : ℕ} (hf : f.totalDegree ≤ d)
    {m : LocalVar b Lc Lf N →₀ ℕ} (hm : m ∈ f.support) : (tupleOf m).1 ≤ d := by
  rw [tupleOf_fst]
  exact (MvPolynomial.le_totalDegree hm).trans hf

private theorem kernOf_degLE {f : MvPolynomial (LocalVar b Lc Lf N) ℝ} {d : ℕ} (hf : f.totalDegree ≤ d) :
    (kernOf f).DegLE d := by
  intro k hk
  funext s
  refine Finset.sum_eq_zero fun m hm => if_neg fun he => ?_
  have h1 : k = (tupleOf m).1 := congrArg Sigma.fst he
  have := deg_le hf hm
  omega

private theorem eval_kernOf {f : MvPolynomial (LocalVar b Lc Lf N) ℝ} {d : ℕ} (hf : f.totalDegree ≤ d)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    polyEvalT (kernOf f) d (Sum.elim A B) = localEval f A B := by
  classical
  let W : (Σ n, Fin n → Slot Lc Lf N) → ℝ := fun x =>
    ∏ i, inner ℝ (lieBasis N (x.2 i).2) (Sum.elim A B (x.2 i).1)
  have h1 : polyEvalT (kernOf f) d (Sum.elim A B) =
      ∑ x ∈ (Finset.range (d + 1)).sigma (fun _ => Finset.univ),
        (∑ m ∈ f.support, if x = tupleOf m then MvPolynomial.coeff m f else 0) * W x := by
    rw [Finset.sum_sigma]
    rfl
  rw [h1]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, localEval, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (deg_le hf hm)), Finset.mem_univ _⟩)]
  congr 1
  simp only [W]
  rw [prod_tupleOf (fun x => inner ℝ (lieBasis N x.2) (Sum.elim A B x.1)) m]
  simp only [← val_slotOf]
  rfl

private theorem norm_kernOf (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (hl : IsLocalAt h f 𝒴 ν) :
    polyLocNorm (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) ν (kernOf f) ≤ 1 := by
  classical
  let R : (Σ n, Fin n → Slot Lc Lf N) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp
    (ν * posRadius (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) (fun i => (x.2 i).1)))
  have h1 : ∀ x : Σ n, Fin n → Slot Lc Lf N, (‖kernOf f x.1 x.2‖₊ : ℝ≥0∞) ≤
      ∑ m ∈ f.support, if x = tupleOf m then (‖MvPolynomial.coeff m f‖₊ : ℝ≥0∞) else 0 := by
    intro x
    refine (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)).trans_eq ?_
    rw [ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  calc polyLocNorm (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) ν (kernOf f)
        = ∑' x : Σ n, Fin n → Slot Lc Lf N, R x * ‖kernOf f x.1 x.2‖₊ := by
        rw [ENNReal.tsum_sigma']
        rfl
    _ ≤ ∑' x, R x * ∑ m ∈ f.support, if x = tupleOf m then (‖MvPolynomial.coeff m f‖₊ : ℝ≥0∞) else 0 :=
        ENNReal.tsum_le_tsum fun x => by gcongr; exact h1 x
    _ = ∑ m ∈ f.support, R (tupleOf m) * ‖MvPolynomial.coeff m f‖₊ := by
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [tsum_eq_single (tupleOf m) (fun x hx => if_neg hx), if_pos rfl]
    _ = ENNReal.ofReal (∑ m ∈ f.support, Real.exp (ν * (m.support.sup fun v => LocalVar.dist h 𝒴 v : ℕ)) *
          |MvPolynomial.coeff m f|) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [ENNReal.ofReal_mul (by positivity), ← radius_tupleOf h 𝒴 m, ← Real.enorm_eq_ofReal_abs]
        rfl
    _ ≤ 1 := ENNReal.ofReal_le_one.mpr hl

/-- `PartLocal`, first half: a local polynomial is given by kernels with locality norm at most one. -/
theorem partLocal_forward (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ) (d : ℕ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (hf : f.totalDegree ≤ d) (hl : IsLocalAt h f 𝒴 ν) :
    ∃ P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N, P.DegLE d ∧
      polyLocNorm (posAllT b Lc Lf) (𝒴.image (coarsePosT b Lf)) ν P ≤ 1 ∧
      ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        polyEvalT P d (Sum.elim A B) = localEval f A B :=
  ⟨kernOf f, kernOf_degLE hf, norm_kernOf h 𝒴 ν f hl, eval_kernOf hf⟩

end YMFlow.M2.Proofs.NormEquiv
