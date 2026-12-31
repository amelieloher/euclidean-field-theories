module

public import YMFlow.M2.Proofs.FormalZ.Lim1
public import YMFlow.M1.Defs.Lemmas

/-!
# x.formalz, helper (`PartWick`): the covariance `Γ_{m'}` is symmetric and positive semidefinite

`Γ = Kern.gamma` is symmetric by its definition (a polarisation), vanishes on the tree, and on the free links
`c‖g‖² ≤ ⟨g, Γ g⟩` (l.fluctuation (i)); so every gathered matrix `(Γ(e_i, e_j))_{ij}` is positive semidefinite.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

theorem gamma_tree (p : BlockParams) (K : Kern) (e e' : Link ℤ) (h : inTree p.b e ∨ inTree p.b e') :
    K.gamma p e e' = 0 := by
  unfold Kern.gamma
  rw [if_pos h]

theorem jmap_tree (p : BlockParams) (K : Kern) (e f : Link ℤ) (h : inTree p.b e) : K.jmap p e f = 0 := by
  unfold Kern.jmap
  simp [gamma_tree p K e _ (Or.inl h)]

/-- The decay of `Γ[K_m]`, `J[K_m]` and the lower bound `c‖g‖² ≤ ⟨g, Γ[K_m] g⟩` with constants for all `m`. -/
theorem wick_facts (K : Construction N ε) (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ m : ℕ,
      (∀ e e', |(Kseq K.params m).gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e'))) ∧
      (∀ e f, |(Kseq K.params m).jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1)))) ∧
      ∀ g, FreeL2 K.params.b g → c * l2sq g ≤ ((Kseq K.params m).gamma K.params).pair g g := by
  obtain ⟨-, -, c₀, ν₀, C₀, hc₀, hc₀1, hν₀, -, hB, -⟩ := hKm
  obtain ⟨cF, CF, hcF, hF⟩ := hFl c₀ ν₀ hc₀ hc₀1 hν₀
  refine ⟨cF, max CF 0, hcF, le_max_right _ _, fun m => ?_⟩
  have hI := (hF _ (hB m 0).1.2.1).1
  have hmono : ∀ x : ℝ, CF * Real.exp x ≤ max CF 0 * Real.exp x := fun x =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact ⟨fun e e' => (hI.2.2.2.1 e e').trans (hmono _), fun e f => (hI.2.2.2.2.1 e f).trans (hmono _),
    fun g hg => (hI.2.2.1 g hg).1⟩

/-- The quadratic form of a finite combination of unit fields. -/
theorem quad_sum {ι : Type} [Fintype ι] (Γ : Kern) (φ : ι → Link ℤ) (x : ι → ℝ) :
    Γ.quad (∑ i, Finsupp.single (φ i) (x i)) = ∑ i, ∑ j, x i * Γ (φ i) (φ j) * x j := by
  classical
  have e1 : ∀ G : Link ℤ →₀ ℝ, Γ.quad G = G.sum fun e a => G.sum fun e' a' => a * Γ e e' * a' := fun G => rfl
  rw [e1, ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_single_index (by simp), ← Finsupp.sum_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by ring)]
  exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.sum_single_index (by simp)]

/-- **Gram matrices of `Γ` are positive semidefinite.** -/
theorem gram_psd {b : ℕ} (Γ : Kern) {c : ℝ} (hc : 0 ≤ c) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (htree : ∀ e e', inTree b e ∨ inTree b e' → Γ e e' = 0)
    (hcoer : ∀ g, FreeL2 b g → c * l2sq g ≤ Γ.pair g g) {ι : Type} [Fintype ι] (φ : ι → Link ℤ) :
    (Matrix.of fun i j => Γ (φ i) (φ j)).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym]
  set x' : ι → ℝ := fun i => if inTree b (φ i) then 0 else x i
  have h1 : star x ⬝ᵥ Matrix.mulVec (Matrix.of fun i j => Γ (φ i) (φ j)) x = ∑ i, ∑ j, x' i * Γ (φ i) (φ j) * x' j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : inTree b (φ i)
    · simp [htree _ _ (Or.inl hi)]
    by_cases hj : inTree b (φ j)
    · simp [htree _ _ (Or.inr hj)]
    simp only [x', if_neg hi, if_neg hj]
    ring
  set G : Link ℤ →₀ ℝ := ∑ i, Finsupp.single (φ i) (x' i)
  have hfree : FreeL2 b G := by
    refine ⟨summable_of_ne_finset_zero (s := G.support) fun e he => ?_, fun e he => ?_⟩
    · simp [Finsupp.notMem_support_iff.1 he]
    · simp only [G, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · simp [x', h, he]
      · rfl
  rw [h1, ← quad_sum, ← Kern.pair_eq_quad]
  have h0 : 0 ≤ c * l2sq G := mul_nonneg hc (tsum_nonneg fun e => sq_nonneg _)
  linarith [hcoer G hfree]

/-- The covariance of the coordinates `(x, a)` of a finite family of links: `Γ(φ x, φ y) δ_{ab}`. -/
def covK {ι : Type} (Γ : Kern) (φ : ι → Link ℤ) : Matrix (ι × LieIdx N) (ι × LieIdx N) ℝ :=
  fun p q => if p.2 = q.2 then Γ (φ p.1) (φ q.1) else 0

theorem covK_psd {ι : Type} [Fintype ι] [DecidableEq ι] (Γ : Kern) (φ : ι → Link ℤ)
    (h : (Matrix.of fun i j => Γ (φ i) (φ j)).PosSemidef) : (covK (N := N) Γ φ).PosSemidef := by
  classical
  have he : covK (N := N) Γ φ =
      Matrix.kroneckerMap (· * ·) (Matrix.of fun i j => Γ (φ i) (φ j))
        (1 : Matrix (LieIdx N) (LieIdx N) ℝ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b <;> simp [covK, Matrix.kroneckerMap, Matrix.one_apply, hab]
  rw [he]
  exact h.kronecker Matrix.PosSemidef.one

end YMFlow.M2.Proofs.FormalZ
