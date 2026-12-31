module

public import SigmaModel.Statements.Euclid.Trees

/-! # EuclidTreeCounting, P2:L2637–2641 and L2652. -/

public section

open Finset
namespace SigmaModel
namespace EuclidTreeSums

/-- Number of non-root vertices. -/
theorem edge_card (v : ℕ) : Fintype.card (EuclidTreeEdge v) = v - 1 := by
  have hcard := Fintype.card_subtype_compl (fun k : Fin v => k.val = 0)
  have he : EuclidTreeEdge v ≃ {k : Fin v // ¬ k.val = 0} :=
    { toFun := fun k => ⟨k.1, by have := k.2; omega⟩
      invFun := fun k => ⟨k.1, by have := k.2; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr he, hcard, Fintype.card_fin]
  cases v with
  | zero => simp
  | succ v =>
    have h : (univ.filter (fun k : Fin (v+1) => k.val = 0)) = {0} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hk => Fin.ext hk, fun hk => congrArg Fin.val hk⟩
    rw [Fintype.card_subtype, h]
    simp

private theorem fiber_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) :
    (∑ k, (univ.filter (fun i => f i = k)).card) = Fintype.card α := by
  simpa using (sum_fiberwise univ f (fun _ => (1 : ℕ)))

private theorem incoming_sum (v : ℕ) :
    (∑ k : Fin v, if k.val = 0 then 0 else 1) = v - 1 := by
  rw [← edge_card]
  simp only [Fintype.card_subtype, card_filter]
  apply sum_congr rfl
  intro k _
  split <;> split <;> omega

private theorem incident_pos {v m : ℕ} {parent : Fin v → Fin v} {loc : Fin m → Fin v}
    (hv : 2 ≤ v) (ht : EuclidTreeValid parent loc) (k : Fin v) :
    1 ≤ (univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k)).card +
      (if k.val = 0 then 0 else 1) := by
  split
  next hk =>
    let e : EuclidTreeEdge v := ⟨⟨1, by omega⟩, Nat.zero_lt_one⟩
    have hp := ht.2.1 e
    have he : parent e.1 = k := by
      apply Fin.ext
      change (parent e.1).val < 1 at hp
      omega
    have hm : e ∈ univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k) :=
      mem_filter.mpr ⟨mem_univ _, he⟩
    have := card_pos.mpr ⟨e, hm⟩
    omega
  next => omega

private theorem root_label {v m : ℕ} {parent : Fin v → Fin v} {loc : Fin m → Fin v}
    (hm : 1 ≤ m) (ht : EuclidTreeValid parent loc) (k : Fin v) (hk : k.val = 0) :
    1 ≤ (univ.filter (fun i => loc i = k)).card := by
  let i : Fin m := ⟨m-1, by omega⟩
  have hi := ht.2.2.1 i rfl
  have he : loc i = k := Fin.ext (hi.trans hk.symm)
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩

private theorem sum_excess {v m : ℕ} (hv : 2 ≤ v)
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) :
    (∑ k, ((euclidTreeDegree parent loc k : ℤ) - 2)) = (m : ℤ) - 2 := by
  have h : (∑ k, euclidTreeDegree parent loc k) = m + 2 * (v-1) := by
    simp only [euclidTreeDegree, sum_add_distrib, fiber_sum, Fintype.card_fin,
      edge_card, incoming_sum]
    omega
  have hz := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at hz
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  omega

private theorem two_leaves {v m : ℕ} (hv : 2 ≤ v)
    {parent : Fin v → Fin v} {loc : Fin m → Fin v} (ht : EuclidTreeValid parent loc) :
    ∃ x y, x ≠ y ∧ EuclidTreeLeaf parent x ∧ EuclidTreeLeaf parent y := by
  let I (k : Fin v) :=
    (univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k)).card +
      (if k.val = 0 then 0 else 1)
  have hi (k : Fin v) : 1 ≤ I k := incident_pos hv ht k
  have hs : ∑ k, I k = 2 * (v-1) := by
    simp [I, sum_add_distrib, fiber_sum, edge_card, incoming_sum]
    omega
  let x : Fin v := ⟨v-1, by omega⟩
  have hx : I x = 1 := by
    have he : (univ.filter (fun e : EuclidTreeEdge v => parent e.1 = x)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hh := (mem_filter.mp he).2
      have hlt := ht.2.1 e
      have hval := e.1.isLt
      rw [hh] at hlt
      change v-1 < e.1.val at hlt
      omega
    have hn : x.val ≠ 0 := by dsimp [x]; omega
    simp [I, he, hn]
  by_contra! hn
  have hy (y : Fin v) (hy : y ≠ x) : 2 ≤ I y := by
    have hh : ¬ EuclidTreeLeaf parent y := fun h =>
      hn x y (Ne.symm hy) hx h
    change I y ≠ 1 at hh
    have := hi y
    omega
  have hb : ∑ k ∈ univ.erase x, 2 ≤ ∑ k ∈ univ.erase x, I k :=
    sum_le_sum fun k hk => hy k (ne_of_mem_erase hk)
  rw [sum_const, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hb
  change (v-1) * 2 ≤ ∑ k ∈ univ.erase x, I k at hb
  have he := sum_erase_add univ I (mem_univ x)
  omega

private theorem pair_le_sum {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℤ) (hf : ∀ k, 0 ≤ f k) {x y : α} (hne : x ≠ y) :
    f x + f y ≤ ∑ k, f k := by
  have h := single_le_sum (s := univ.erase x) (fun k _ => hf k)
    (mem_erase.mpr ⟨hne.symm, mem_univ y⟩)
  have he := sum_erase_add univ f (mem_univ x)
  omega

private theorem counting : EuclidTreeCounting.Stmt := by
  intro v m parent loc hv hm ht
  classical
  let L (k : Fin v) := (univ.filter (fun i => loc i = k)).card
  let E (k : Fin v) : ℤ := (euclidTreeDegree parent loc k : ℤ) - 2
  have hl : ∑ k, (L k : ℤ) = m := by
    exact_mod_cast (show ∑ k, L k = m by simp [L, fiber_sum])
  have hd (k : Fin v) : 2 ≤ euclidTreeDegree parent loc k ∧
      1 ≤ (L k : ℤ) + E k := by
    have hi := incident_pos hv ht k
    by_cases hk : k.val = 0
    · have h := root_label hm ht k hk
      unfold E euclidTreeDegree
      dsimp [L]
      omega
    · by_cases hL : L k = 0
      · have hc : 2 ≤ (univ.filter (fun e : EuclidTreeEdge v =>
            parent e.1 = k)).card := by
          apply ht.2.2.2 k (by omega)
          intro i hi
          have hh : 0 < L k :=
            card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
          omega
        unfold E euclidTreeDegree
        simp only [hk, ite_false]
        dsimp [L] at hL ⊢
        omega
      · unfold E euclidTreeDegree
        have hpos : 1 ≤ L k := by omega
        simp only [hk, ite_false]
        dsimp [L] at hpos ⊢
        omega
  have he : ∑ k, E k = (m : ℤ) - 2 := sum_excess hv parent loc
  have he0 (k : Fin v) : 0 ≤ E k := by
    have := (hd k).1
    dsimp [E]
    omega
  have hvb : v ≤ 2*m := by
    have h := sum_le_sum (fun k (_ : k ∈ univ) => (hd k).2)
    rw [sum_add_distrib, hl, he, sum_const, card_univ, Fintype.card_fin] at h
    simp only [nsmul_eq_mul, mul_one] at h
    omega
  obtain ⟨x,y,hxy,hx,hy⟩ := two_leaves hv ht
  have hleaf (k : Fin v) (hk : EuclidTreeLeaf parent k) :
      euclidTreeDegree parent loc k = L k + 1 := by
    unfold EuclidTreeLeaf at hk
    unfold euclidTreeDegree L
    omega
  refine ⟨hvb, fun k => ⟨(hd k).1, ?_⟩, he, ⟨x,y,hxy,hx,hy⟩, ?_, ?_⟩
  · have h := single_le_sum (fun k _ => he0 k) (mem_univ k)
    rw [he] at h
    dsimp [E] at h
    omega
  · intro hm4
    have h1 := hleaf x hx
    have h2 := hleaf y hy
    have hdx := (hd x).1
    have hdy := (hd y).1
    have hh := pair_le_sum (fun k => (L k : ℤ)) (fun _ => Int.natCast_nonneg _) hxy
    rw [hl] at hh
    by_cases h : L x ≤ 2
    · refine ⟨x, hx, ?_, h⟩
      change 1 ≤ L x
      omega
    · refine ⟨y, hy, ?_, ?_⟩
      · change 1 ≤ L y
        omega
      · change L y ≤ 2
        omega
  · intro k hk
    have aux (l : Fin v) (hlk : l ≠ k) (hleaf' : EuclidTreeLeaf parent l) :
        L l = 1 := by
      have h := pair_le_sum E he0 hlk
      rw [he] at h
      have hh := hleaf l hleaf'
      have h0 := he0 l
      dsimp [E] at h h0
      omega
    by_cases h : x = k
    · have hh : y ≠ k := by omega
      exact ⟨y, hh, hy, aux y hh hy⟩
    · exact ⟨x, h, hx, aux x h hx⟩

end EuclidTreeSums

theorem EuclidTreeCounting.proof : EuclidTreeCounting.Stmt := EuclidTreeSums.counting

end SigmaModel
