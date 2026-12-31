module

public import YMFlow.M2.Proofs.TaylorRules.AE
public import YMFlow.M2.Proofs.TaylorRules.Sums

/-!
# x.taylorrules (c), part 3: the bound of the derivatives of a product `F G`

`F` with anchors `(a, z)`, `G` with anchors `(z, b)`: by Leibniz (`dD_mul`) over the `2^n` splittings of the
directions, and the triangle inequality through `z`, `|D^n(FG)(0)[(f,Y)]|` is at most
`2^n C² e^{-c|a-z|/2} e^{-c diam{a,b,f}/2} Π|Y_i|`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The diameter of `{a, b} ∪ l` is at most that of `{a, z} ∪ p` plus that of `{z, b} ∪ q`, if `l` is
a permutation of `p ++ q`. -/
theorem ptDiam_split {α : Type} (π : α → Pt ℤ) (a b z : Pt ℤ) (p q l : List α)
    (h : (p ++ q).Perm l) :
    ptDiam (Fin.append ![a, b] fun i => π (l.get i)) ≤
      ptDiam (Fin.append ![a, z] fun i => π (p.get i)) +
        ptDiam (Fin.append ![z, b] fun i => π (q.get i)) := by
  set u := Fin.append ![a, z] fun i => π (p.get i)
  set v := Fin.append ![z, b] fun i => π (q.get i)
  have hP : ∀ i j, pdist (u i) (u j) ≤ ptDiam u := le_ptDiam u
  have hQ : ∀ i j, pdist (v i) (v j) ≤ ptDiam v := le_ptDiam v
  have hzu : u (Fin.castAdd _ 1) = z := by simp [u]
  have hzv : v (Fin.castAdd _ 0) = z := by simp [v]
  have hcov : ∀ i, (∃ k, u k = Fin.append ![a, b] (fun i => π (l.get i)) i) ∨
      (∃ k, v k = Fin.append ![a, b] (fun i => π (l.get i)) i) := by
    intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · fin_cases k
      · exact Or.inl ⟨Fin.castAdd _ 0, by simp [u]⟩
      · exact Or.inr ⟨Fin.castAdd _ 1, by simp [v]⟩
    · have hm : l.get k ∈ p ++ q := h.mem_iff.2 (List.get_mem _ _)
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨m, hm⟩ := List.get_of_mem hm
        exact Or.inl ⟨Fin.natAdd _ m, by
          simp only [u, Fin.append_right]; rw [hm]⟩
      · obtain ⟨m, hm⟩ := List.get_of_mem hm
        exact Or.inr ⟨Fin.natAdd _ m, by
          simp only [v, Fin.append_right]; rw [hm]⟩
  refine ptDiam_le _ fun i j => ?_
  rcases hcov i with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hcov j with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
    rw [← hk, ← hk']
  · exact (hP k k').trans (Nat.le_add_right _ _)
  · refine (pdist_triangle _ z _).trans (Nat.add_le_add ?_ ?_)
    · exact hzu ▸ hP k _
    · exact hzv ▸ hQ _ k'
  · refine (pdist_triangle _ z _).trans ?_
    have h1 := hzv ▸ hQ k (Fin.castAdd _ 0)
    have h2 := hzu ▸ hP (Fin.castAdd _ 1) k'
    omega
  · exact (hQ k k').trans (Nat.le_add_left _ _)

theorem pdist_le_ptDiam_anchor {k : ℕ} (a z : Pt ℤ) (g : Fin k → Pt ℤ) :
    pdist a z ≤ ptDiam (Fin.append ![a, z] g) := by
  have := le_ptDiam (Fin.append ![a, z] g) (Fin.castAdd k 0) (Fin.castAdd k 1)
  simpa using this

theorem abs_list_sum_le {ι : Type} (L : List ι) (f : ι → ℝ) (b : ℝ) (h : ∀ x ∈ L, |f x| ≤ b) :
    |(L.map f).sum| ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    calc |f x + (L.map f).sum| ≤ |f x| + |(L.map f).sum| := abs_add_le _ _
      _ ≤ b + L.length * b := add_le_add h1 h2
      _ = (L.length + 1) * b := by ring

theorem length_split {α : Type} : ∀ l : List α, (split l).length = 2 ^ l.length
  | [] => by simp [split]
  | a :: l => by simp [split, length_split l, pow_succ, mul_two]

theorem prod_norm_get (l : List (Link ℤ × Lie N)) :
    ∏ i, ‖(l.get i).2‖ = (l.map fun x => ‖x.2‖).prod :=
  Fin.prod_univ_fun_getElem l fun x => ‖x.2‖

/-- The bound of one term of Leibniz. -/
theorem split_term_bound {F G : Field ℤ (Lie N) → ℝ} {a b z : Pt ℤ} {c C : ℝ} (hc : 0 ≤ c)
    (p q l : List (Link ℤ × Lie N)) (h : (p ++ q).Perm l)
    (hF : CoeffBound F 0 ![a, z] p.length c C) (hG : CoeffBound G 0 ![z, b] q.length c C) :
    |dD F 0 p * dD G 0 q| ≤ C ^ 2 * Real.exp (-(c / 2 * (pdist a z : ℝ))) *
      Real.exp (-(c / 2 * (ptDiam (Fin.append ![a, b] fun i => (l.get i).1.1) : ℝ))) *
      (l.map fun x => ‖x.2‖).prod := by
  set g : Link ℤ × Lie N → ℝ := fun x => ‖x.2‖
  set Dp := ptDiam (Fin.append ![a, z] fun i => (p.get i).1.1)
  set Dq := ptDiam (Fin.append ![z, b] fun i => (q.get i).1.1)
  set D := ptDiam (Fin.append ![a, b] fun i => (l.get i).1.1)
  have h1 : |dD F 0 p| ≤ C * Real.exp (-(c * (Dp : ℝ))) * (p.map g).prod := by
    rw [← prod_norm_get]; exact hF.2 _ _
  have h2 : |dD G 0 q| ≤ C * Real.exp (-(c * (Dq : ℝ))) * (q.map g).prod := by
    rw [← prod_norm_get]; exact hG.2 _ _
  have hD : D ≤ Dp + Dq := ptDiam_split (fun x : Link ℤ × Lie N => x.1.1) a b z p q l h
  have hd : pdist a z ≤ Dp := pdist_le_ptDiam_anchor a z _
  have hprod : (p.map g).prod * (q.map g).prod = (l.map g).prod := by
    rw [← List.prod_append, ← List.map_append]; exact (h.map _).prod_eq
  have hP0 : 0 ≤ (p.map g).prod * (q.map g).prod := by
    rw [hprod]; exact List.prod_nonneg fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
  have hexp : Real.exp (-(c * (Dp : ℝ))) * Real.exp (-(c * (Dq : ℝ))) ≤
      Real.exp (-(c / 2 * (pdist a z : ℝ))) * Real.exp (-(c / 2 * (D : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hd' : (pdist a z : ℝ) ≤ Dp := by exact_mod_cast hd
    have hD' : (D : ℝ) ≤ Dp + Dq := by exact_mod_cast hD
    have hq : (0 : ℝ) ≤ Dq := Nat.cast_nonneg _
    nlinarith
  calc |dD F 0 p * dD G 0 q| = |dD F 0 p| * |dD G 0 q| := abs_mul _ _
    _ ≤ (C * Real.exp (-(c * (Dp : ℝ))) * (p.map g).prod) *
          (C * Real.exp (-(c * (Dq : ℝ))) * (q.map g).prod) :=
        mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = C ^ 2 * (Real.exp (-(c * (Dp : ℝ))) * Real.exp (-(c * (Dq : ℝ)))) *
          ((p.map g).prod * (q.map g).prod) := by ring
    _ ≤ C ^ 2 * (Real.exp (-(c / 2 * (pdist a z : ℝ))) * Real.exp (-(c / 2 * (D : ℝ)))) *
          ((p.map g).prod * (q.map g).prod) := by gcongr
    _ = _ := by rw [hprod]; ring

/-- **The bound of the derivatives of a product.** -/
theorem dirDeriv_mul_bound {F G : Field ℤ (Lie N) → ℝ} {a b z : Pt ℤ} {c C : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hF : ∀ k ≤ n, CoeffBound F 0 ![a, z] k c C) (hG : ∀ k ≤ n, CoeffBound G 0 ![z, b] k c C)
    (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    |dirDeriv (fun B => F B * G B) 0 fs Ys| ≤ 2 ^ n * (C ^ 2 * Real.exp (-(c / 2 * (pdist a z : ℝ))) *
      Real.exp (-(c / 2 * (ptDiam (Fin.append ![a, b] fun i => (fs i).1) : ℝ))) * ∏ i, ‖Ys i‖) := by
  set l := List.ofFn fun i => (fs i, Ys i) with hl
  have hlen : l.length = n := List.length_ofFn
  have hPl : (l.map fun x => ‖x.2‖).prod = ∏ i, ‖Ys i‖ := by simp [l, List.map_ofFn, List.prod_ofFn]
  have hmono : ptDiam (Fin.append ![a, b] fun i => (fs i).1) ≤
      ptDiam (Fin.append ![a, b] fun i => (l.get i).1.1) := by
    refine ptDiam_mono _ _ fun i => ?_
    refine Fin.addCases (fun k => ⟨Fin.castAdd _ k, by simp⟩)
      (fun k => ⟨Fin.natAdd _ (Fin.cast hlen.symm k), by simp [l]⟩) i
  rw [← dD_ofFn, dD_mul F G l 0 (SmL_of_smoothSlicesAt (hF _ hlen.le).1 l)
    (SmL_of_smoothSlicesAt (hG _ hlen.le).1 l)]
  refine (abs_list_sum_le _ _ (C ^ 2 * Real.exp (-(c / 2 * (pdist a z : ℝ))) *
      Real.exp (-(c / 2 * (ptDiam (Fin.append ![a, b] fun i => (l.get i).1.1) : ℝ))) *
      (l.map fun x => ‖x.2‖).prod) fun pq hpq => ?_).trans ?_
  · have hp := perm_of_mem_split l hpq
    have hlen' : pq.1.length + pq.2.length = n := by
      rw [← hlen, ← hp.length_eq, List.length_append]
    exact split_term_bound hc pq.1 pq.2 l hp (hF _ (by omega)) (hG _ (by omega))
  · have h2 : ((2 ^ l.length : ℕ) : ℝ) = 2 ^ n := by rw [hlen]; push_cast; rfl
    rw [length_split, hPl, h2]
    have hm : (ptDiam (Fin.append ![a, b] fun i => (fs i).1) : ℝ) ≤
        ptDiam (Fin.append ![a, b] fun i => (l.get i).1.1) := by exact_mod_cast hmono
    gcongr

end YMFlow.M2.Proofs.TaylorRules
