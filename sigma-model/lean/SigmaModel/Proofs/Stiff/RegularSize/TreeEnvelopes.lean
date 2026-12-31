module

public import SigmaModel.Proofs.Euclid.TreeSums.Counting
public import SigmaModel.Proofs.Euclid.TreeSums.Summation

/-! # Edged response terms in RegularSizeEstimate (P2:L2637–2652). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Finset

private theorem leaf_degree {n m : ℕ} {parent : Fin n → Fin n} {loc : Fin m → Fin n}
    {v : Fin n} (h : EuclidTreeLeaf parent v) :
    euclidTreeDegree parent loc v = (univ.filter fun i => loc i = v).card + 1 := by
  unfold euclidTreeDegree EuclidTreeLeaf at *
  split_ifs at * <;> omega

/-- A tree through order four has a leaf of order at most three. At higher orders,
a tree that attains the full derivative order has another leaf of order two. -/
theorem exists_small_leaf_or_lower {n m : ℕ} {parent : Fin n → Fin n}
    {loc : Fin m → Fin n} (hn : 2 ≤ n) (hm : 2 ≤ m) (h : EuclidTreeValid parent loc) :
    (∃ v, EuclidTreeLeaf parent v ∧ euclidTreeDegree parent loc v ≤ 3) ∨
      (4 < m ∧ ∀ v, euclidTreeDegree parent loc v < m) := by
  classical
  have hc := EuclidTreeCounting.proof n m parent loc hn (by omega) h
  by_cases hlow : m ≤ 4
  · obtain ⟨v, hl, _, he⟩ := hc.2.2.2.2.1 hlow
    exact Or.inl ⟨v, hl, (leaf_degree hl).trans_le (by omega)⟩
  · by_cases hfull : ∃ v, euclidTreeDegree parent loc v = m
    · obtain ⟨v, hv⟩ := hfull
      obtain ⟨l, _, hl, he⟩ := hc.2.2.2.2.2 v hv
      exact Or.inl ⟨l, hl, by rw [leaf_degree hl, he]; decide⟩
    · exact Or.inr ⟨by omega, fun v =>
        lt_of_le_of_ne (hc.2.1 v).2 (fun hv => hfull ⟨v, hv⟩)⟩

private theorem product_le_small {n : ℕ} {D : Fin n → ℝ} {R ε : ℝ} {v : Fin n}
    (hD : ∀ k, 0 ≤ D k) (hR : ∀ k, D k ≤ R) (hε : D v ≤ ε) :
    (∏ k, D k) ≤ ε * R ^ (n - 1) := by
  classical
  have hv : v ∈ (univ : Finset (Fin n)) := mem_univ _
  rw [← mul_prod_erase _ _ hv]
  have hprod : (∏ k ∈ (univ : Finset (Fin n)).erase v, D k) ≤ R ^ (n - 1) := by
    calc
      _ ≤ ∏ _k ∈ (univ : Finset (Fin n)).erase v, R :=
        prod_le_prod₀ (fun k _ => hD k) (fun k _ => hR k)
      _ = _ := by rw [prod_const, card_erase_of_mem hv, card_fin]
  exact mul_le_mul hε hprod (prod_nonneg fun k _ => hD k) ((hD v).trans hε)

/-- The budget of an edged tree depends only on the lower derivatives unless
a mixed leaf supplies the small factor. -/
theorem tree_envelope_product {n m : ℕ} {parent : Fin n → Fin n}
    {loc : Fin m → Fin n} (hn : 2 ≤ n) (hm : 2 ≤ m) (h : EuclidTreeValid parent loc)
    {D : Fin n → ℝ} {R S ε : ℝ} (hD : ∀ v, 0 ≤ D v) (hR : ∀ v, D v ≤ R)
    (hS : ∀ v, 4 < m → euclidTreeDegree parent loc v < m → D v ≤ S)
    (hε : ∀ v, EuclidTreeLeaf parent v → euclidTreeDegree parent loc v ≤ 3 → D v ≤ ε)
    (hSn : 0 ≤ S) (hεn : 0 ≤ ε) :
    (∏ v, D v) ≤ S ^ n + ε * R ^ (n - 1) := by
  classical
  have hRn : 0 ≤ R := (hD ⟨0, by omega⟩).trans (hR _)
  rcases exists_small_leaf_or_lower hn hm h with ⟨v, hl, hd⟩ | ⟨hlarge, hlow⟩
  · exact (product_le_small hD hR (hε v hl hd)).trans
      (le_add_of_nonneg_left (pow_nonneg hSn _))
  · calc
      _ ≤ ∏ _v : Fin n, S := prod_le_prod₀ (fun v _ => hD v)
        (fun v _ => hS v hlarge (hlow v))
      _ = S ^ n := by rw [prod_const, card_fin]
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hεn (pow_nonneg hRn _))


private theorem label_count_le_degree {n m : ℕ} (parent : Fin n → Fin n) (loc : Fin m → Fin n)
    (v : Fin n) : (univ.filter fun i => loc i = v).card ≤ euclidTreeDegree parent loc v := by
  classical
  unfold euclidTreeDegree
  omega

/-- An edged topology retains a lower-order budget or a small leaf budget after
spatial summation. `sizes j k` is the envelope for j external and k coordinate slots. -/
theorem tree_weight_bound
    {ι κ S : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] [PseudoMetricSpace S]
    {d n m : ℕ} {γ a M η offset scale Q : ℝ} (fine : ι → S) (site : κ → S)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hγ : 0 < γ) (ha : 0 < a) (hM : 0 ≤ M) (hη : 0 < η)
    (hoff : 0 ≤ offset) (hscale : 0 < scale) (hQ : 1 ≤ Q)
    (hmetric : ∀ x y, dist (fine x) (fine y) ≤ offset + scale * dist x y)
    (parent : Fin n → Fin n) (loc : Fin m → Fin n) (label : Fin m → κ)
    (htree : EuclidTreeValid parent loc)
    (A : List κ → List ι → ℝ) (sizes : ℕ → ℕ → ℝ) (R B ε : ℝ)
    (hA : ∀ J C, 0 ≤ A J C) (hs : ∀ j k, 0 ≤ sizes j k)
    (hbudget : ∀ J C, 2 ≤ J.length + C.length → J.length + C.length ≤ m →
      A J C ≤ sizes J.length C.length *
        Real.exp (-η * euclidDiameter (J.map site ++ C.map fine)))
    (hR : ∀ j k, 2 ≤ j+k → j+k ≤ m → sizes j k ≤ R)
    (hB : ∀ j k, 4 < m → 2 ≤ j+k → j+k < m → sizes j k ≤ B)
    (hε : ∀ j, 1 ≤ j → j ≤ 2 → sizes j 1 ≤ ε)
    (hBn : 0 ≤ B) (hεn : 0 ≤ ε) :
    let r := min η (euclidRate γ a M / scale)
    let ρ := r / (4 * m)
    (∀ x : S, ∑ y : ι, Real.exp (-ρ * dist x (fine y)) ≤ Q) →
    euclidTreeWeight d parent loc label (euclidKernel γ a M) A ≤
      ((d : ℝ)^2 * (2/γ) * Real.exp (r * offset) * Q^2)^(n-1) *
        (B^n + ε * R^(n-1)) * Real.exp (-ρ * euclidDiameter ((List.ofFn label).map site)) := by
  classical
  intro r ρ hmass
  let j (v : Fin n) := (univ.filter fun i => loc i = v).card
  let k (v : Fin n) := euclidTreeDegree parent loc v - j v
  let D (v : Fin n) := sizes (j v) (k v)
  have hdeg (v : Fin n) : j v + k v = euclidTreeDegree parent loc v :=
    Nat.add_sub_of_le (label_count_le_degree parent loc v)
  have hc := (EuclidTreeCounting.proof n m parent loc hn (by omega) htree).2.1
  have hW := EuclidTreeSummation.proof d n m γ a M η offset scale Q fine site hm hn
    hγ ha hM hη hoff hscale hQ hmetric hmass parent loc label htree A D
    (fun _ => hs _ _) hA (by
      intro v J C hJ hJC
      change J.length = j v at hJ
      have hv := hdeg v
      have hC : C.length = k v := by omega
      rw [show D v = sizes J.length C.length by rw [hC, hJ]]
      exact hbudget J C (hJC ▸ (hc v).1) (hJC ▸ (hc v).2))
  refine hW.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.exp_nonneg _))
  apply tree_envelope_product hn hm htree (fun _ => hs _ _) _ _ _ hBn hεn
  · intro v
    apply hR <;> rw [hdeg]
    exacts [(hc v).1, (hc v).2]
  · intro v hlarge hv
    apply hB _ _ hlarge <;> rw [hdeg]
    exacts [(hc v).1, hv]
  · intro v hl hv
    have hd : euclidTreeDegree parent loc v = j v + 1 := leaf_degree hl
    have hk : k v = 1 := by dsimp only [k]; omega
    have hlow := (hc v).1
    change sizes (j v) (k v) ≤ ε
    rw [hk]
    exact hε _ (by omega) (by omega)


/-- Summing the edged terms preserves separate dependence on the lower-order
envelopes and on the small mixed derivative. -/
theorem edged_response_bound
    {ι κ S : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    [Fintype κ] [DecidableEq κ] [PseudoMetricSpace S]
    {d m : ℕ} {γ a M η offset scale Q : ℝ} (fine : ι → S) (site : κ → S)
    (hm : 2 ≤ m) (hγ : 0 < γ) (ha : 0 < a) (hM : 0 ≤ M) (hη : 0 < η)
    (hoff : 0 ≤ offset) (hscale : 0 < scale) (hQ : 1 ≤ Q)
    (hmetric : ∀ x y, dist (fine x) (fine y) ≤ offset + scale * dist x y)
    (label : Fin m → κ) (A : List κ → List ι → ℝ) (sizes : ℕ → ℕ → ℝ) (R B ε : ℝ)
    (hA : ∀ J C, 0 ≤ A J C) (hs : ∀ j k, 0 ≤ sizes j k)
    (hbudget : ∀ J C, 2 ≤ J.length + C.length → J.length + C.length ≤ m →
      A J C ≤ sizes J.length C.length *
        Real.exp (-η * euclidDiameter (J.map site ++ C.map fine)))
    (hR : ∀ j k, 2 ≤ j+k → j+k ≤ m → sizes j k ≤ R)
    (hB : ∀ j k, 4 < m → 2 ≤ j+k → j+k < m → sizes j k ≤ B)
    (hε : ∀ j, 1 ≤ j → j ≤ 2 → sizes j 1 ≤ ε)
    (hRn : 0 ≤ R) (hBn : 0 ≤ B) (hεn : 0 ≤ ε) :
    let r := min η (euclidRate γ a M / scale)
    let ρ := r / (4 * m)
    let C (n : ℕ) := (n : ℝ)^(n+m) *
      ((d : ℝ)^2 * (2/γ) * Real.exp (r * offset) * Q^2)^(n-1)
    (∀ x : S, ∑ y : ι, Real.exp (-ρ * dist x (fine y)) ≤ Q) →
    euclidTreeMajorant d label (euclidKernel γ a M) A ≤
      ((∑ n ∈ Icc 2 (2*m), C n * B^n) +
        (∑ n ∈ Icc 2 (2*m), C n * R^(n-1)) * ε) *
        Real.exp (-ρ * euclidDiameter ((List.ofFn label).map site)) := by
  classical
  intro r ρ C hmass
  let P := (d : ℝ)^2 * (2/γ) * Real.exp (r * offset) * Q^2
  let e := Real.exp (-ρ * euclidDiameter ((List.ofFn label).map site))
  have he : 0 ≤ e := Real.exp_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  unfold euclidTreeMajorant
  calc
    _ ≤ ∑ n ∈ Icc 2 (2*m), ∑ _parent : Fin n → Fin n, ∑ _loc : Fin m → Fin n,
        P^(n-1) * (B^n + ε*R^(n-1)) * e := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro parent _
      apply sum_le_sum
      intro loc _
      by_cases ht : EuclidTreeValid parent loc
      · rw [ite_eq_left ht]
        exact tree_weight_bound fine site hm (mem_Icc.mp hn).1 hγ ha hM hη hoff hscale hQ
          hmetric parent loc label ht A sizes R B ε hA hs hbudget hR hB hε hBn hεn hmass
      · rw [ite_eq_right ht]
        positivity
    _ = ∑ n ∈ Icc 2 (2*m), C n * (B^n + ε*R^(n-1)) * e := by
      apply sum_congr rfl
      intro n _
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, C, pow_add, P]
      ring
    _ = _ := by
      rw [← sum_mul]
      change (∑ n ∈ Icc 2 (2*m), C n * (B^n + ε*R^(n-1))) * e = _
      congr 1
      simp only [mul_add, sum_add_distrib, sum_mul]
      congr 1
      apply sum_congr rfl
      intro n _
      ring


end SigmaModel.RegularSizeEstimate
