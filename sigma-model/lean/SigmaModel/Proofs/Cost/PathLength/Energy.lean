module

public import SigmaModel.Proofs.Cost.PathLength.History
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Squared length of successive projections (L5074–L5079)
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Classical

namespace SigmaModel.CostPathLength.HistoryPath

open FormCalc

variable {n J : ℕ} {X : TorusChain} (D : HistoryPath X n J)

/-- The child fibre of the ancestor of a microscopic point. -/
@[expose] noncomputable def children (l h : ℕ) (x : X.Grp 0) : Finset (X.Grp l) :=
  Finset.univ.filter (fun y => X.liftAncestor D.g l h y = ancestorAt X D.g (l + h) x)

/-- The uniform (in the incoming rotation) directional error on a parent cell. -/
@[expose] noncomputable def cellError (l h : ℕ) (hk : l + h ≤ J)
    (x : X.Grp 0) (ω : X.LocHistory J n) : ℝ :=
  directionError (D.spin ω x (l + h))
    (fun y : D.children l h x => ω ⟨l, by omega⟩ y.val) (D.B (l + h) / D.B l)

theorem cellError_nonneg (l h : ℕ) (hk : l + h ≤ J)
    (x : X.Grp 0) (ω : X.LocHistory J n) : 0 ≤ D.cellError l h hk x ω :=
  directionError_nonneg ..

/-- The horizontal projection is a polynomial in its spin and matrix. -/
theorem continuous_horizontal {Ω : Type*} [TopologicalSpace Ω]
    (s : Ω → Sph n) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hs : Continuous s) (hA : Continuous A) :
    Continuous (fun q => horizontalPart (s q : Amb n) (A q)) := by
  apply continuous_matrix
  intro i j
  simp only [horizontalPart, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct]
  have hspin (k : Fin n) : Continuous (fun q => (s q : Amb n) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp (continuous_subtype_val.comp hs)
  have hmat (i j : Fin n) : Continuous (fun q => A q i j) := (continuous_apply j).comp
    ((continuous_apply i).comp hA)
  fun_prop

theorem R_continuous (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (x : X.Grp 0) :
    Continuous (D.R A i x) := by
  have hs (k : ℕ) : Continuous (fun ω => D.spin ω x k) := by
    unfold spin costAncestorSpin
    exact (continuous_apply _).comp (continuous_apply _)
  have hr (ks : List ℕ) (a : X.LocHistory J n → Matrix (Fin n) (Fin n) ℝ)
      (ha : Continuous a) : Continuous (fun ω => retain (fun k => D.spin ω x k) (a ω) ks) := by
    induction ks generalizing a with
    | nil => exact ha
    | cons k ks ih =>
      exact ih _ (continuous_horizontal _ _ (hs k) ha)
  apply hr
  exact continuous_const

theorem soNormSq_continuous {Ω : Type*} [TopologicalSpace Ω]
    (f : Ω → Matrix (Fin n) (Fin n) ℝ) (hf : Continuous f) :
    Continuous (fun ω => soNormSq (f ω)) := by
  simp only [soNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have hmat (i j : Fin n) : Continuous (fun ω => f ω i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hf)
  fun_prop

theorem size_continuous (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (x : X.Grp 0) :
    Continuous (D.size A i x) := by
  by_cases hx : x ∈ D.S
  · unfold size
    simp only [hx, ite_true]
    exact continuous_const.mul ((soNormSq_continuous _ (D.R_continuous A i x)).sqrt)
  · unfold size
    simp only [hx, ite_false]
    exact continuous_const

theorem energy_continuous (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    Continuous (D.energy A i) := by
  unfold energy
  exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_const.mul (soNormSq_continuous _ (D.R_continuous A i x)))

/-- One step changes the random energy by the weighted spatial mean of the
directional error, before taking the history norm. -/
theorem energy_step_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (C : ℝ) (hC : 0 ≤ C)
    (hspeed : ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      ∀ (e : Sph n) (v : ι → Sph n) (α : ℝ), 1 / 2 ≤ α → α ≤ 1 →
      ∀ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = -M → horizontalPart e M = M →
      |(Fintype.card ι : ℝ)⁻¹ * (∑ x, soNormSq (horizontalPart (v x) M) / α) -
        soNormSq M| ≤ soNormSq M * (C * directionError e v α))
    {i l h : ℕ} (hi : i + 1 < D.levels.length) (hl : l = D.k (i + 1))
    (hk : l + h = D.k i) (hJ : l + h ≤ J)
    (hα : 1 / 2 ≤ D.B (l + h) / D.B l) (hα' : D.B (l + h) / D.B l ≤ 1)
    (ω : X.LocHistory J n) :
    |D.energy A (i + 1) ω - D.energy A i ω| ≤
      (D.Q.card : ℝ)⁻¹ * ∑ x ∈ D.Q,
        D.size A i x ω ^ 2 * (C * D.cellError l h hJ x ω) := by
  have hi' : i < D.levels.length := by omega
  let α := D.B (l + h) / D.B l
  let F : X.Grp l → ℝ := fun y =>
    let M := D.coarseR A hi' (cast (congrArg X.Grp hk) (X.liftAncestor D.g l h y)) ω
    let v := ω ⟨l, by omega⟩ y
    (D.B (l + h) / D.B D.m) * (soNormSq (horizontalPart v M) / α - soNormSq M)
  have hb := D.stiffness_pos _ (D.k_le hi')
  have hb' := D.stiffness_pos _ (D.k_le hi)
  have hcast (a b : ℕ) (hab : a = b) (x : X.Grp 0) :
      cast (congrArg X.Grp hab) (ancestorAt X D.g a x) = ancestorAt X D.g b x := by
    subst b
    rfl
  have hf (x : X.Grp 0) : F (ancestorAt X D.g l x) =
      (D.B (D.k (i + 1)) / D.B D.m) * soNormSq (D.R A (i + 1) x ω) -
        (D.B (D.k i) / D.B D.m) * soNormSq (D.R A i x ω) := by
    unfold F
    have he : cast (congrArg X.Grp hk) (X.liftAncestor D.g l h (ancestorAt X D.g l x)) =
        ancestorAt X D.g (D.k i) x := by
      rw [← ancestorAt_add D.Lpos D.compatible l h hJ]
      exact hcast _ _ hk x
    rw [he, D.coarseR_read A hi', ← ancestorSpin_eq ω (by omega), ← show
      D.spin ω x l = costAncestorSpin D.g ω l x from rfl, D.R_succ A hi]
    dsimp [α]
    rw [hk, hl]
    field_simp
  have hsum : D.energy A (i + 1) ω - D.energy A i ω =
      (D.Q.card : ℝ)⁻¹ * ∑ x ∈ D.S, F (ancestorAt X D.g l x) := by
    unfold energy
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => (hf x).symm
  rw [hsum, microscopic_parent_average D.Lpos D.compatible l h hJ D.S
    (fun x y he hx => D.saturated _ (hk ▸ D.k_le hi') x y he hx) F,
    abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ D.S, D.size A i x ω ^ 2 * (C * D.cellError l h hJ x ω) := by
      apply Finset.sum_le_sum
      intro x hx
      let T := D.children l h x
      have hcard : (T.card : ℝ) = (D.L : ℝ) ^ (2 * h) :=
        fibre_card D.Lpos D.compatible l h hJ _
      have hne : T.Nonempty := fibre_nonempty D.Lpos D.compatible l h hJ _
      let _ : Nonempty T := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have he (y : T) : F y.val =
          (D.B (l + h) / D.B D.m) *
            (soNormSq (horizontalPart (ω ⟨l, by omega⟩ y.val) (D.R A i x ω)) / α -
              soNormSq (D.R A i x ω)) := by
        dsimp [F]
        have hpar := (Finset.mem_filter.mp y.property).2
        rw [hpar]
        rw [hcast _ _ hk x, D.coarseR_read A hi']
      have hC' := hspeed T (D.spin ω x (l + h)) (fun y => ω ⟨l, by omega⟩ y.val)
        α hα hα' (D.R A i x ω) (D.R_skew A hA i x ω)
        (by rw [hk]; exact D.R_horizontal A hA hi' x ω)
      have hfib : (D.L : ℝ) ^ (2 * h) = (Fintype.card T : ℝ) := by
        simpa [Fintype.card_coe] using hcard.symm
      change |((D.L : ℝ) ^ (2 * h))⁻¹ * ∑ y ∈ T, F y| ≤ _
      rw [← Finset.sum_coe_sort T F, Finset.sum_congr rfl (fun y _ => he y),
        hfib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hpos : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
      have hfac : 0 ≤ D.B (l + h) / D.B D.m := by
        rw [hk]
        exact div_nonneg hb.le (D.stiffness_pos _ le_rfl).le
      rw [show (Fintype.card T : ℝ)⁻¹ * (D.B (l + h) / D.B D.m *
        ((∑ y : T, soNormSq (horizontalPart (ω ⟨l, by omega⟩ y.val) (D.R A i x ω)) / α) -
          (Fintype.card T : ℝ) * soNormSq (D.R A i x ω))) =
        D.B (l + h) / D.B D.m * ((Fintype.card T : ℝ)⁻¹ *
          (∑ y : T, soNormSq (horizontalPart (ω ⟨l, by omega⟩ y.val) (D.R A i x ω)) / α) -
          soNormSq (D.R A i x ω)) by field_simp]
      rw [abs_mul, abs_of_nonneg hfac, D.size_sq A hi' hx, ← hk]
      exact (mul_le_mul_of_nonneg_left hC' hfac).trans_eq (by
        rw [cellError]
        ring)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg D.subset_Q fun x _ _ => by
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hC (D.cellError_nonneg l h hJ x ω))

end SigmaModel.CostPathLength.HistoryPath
