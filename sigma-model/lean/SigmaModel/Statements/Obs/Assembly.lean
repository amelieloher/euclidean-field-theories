module

public import SigmaModel.Statements.Obs.Density
public import SigmaModel.Statements.Obs.Difference
public import SigmaModel.Statements.Obs.Edges
public import SigmaModel.Statements.Obs.Energy
public import SigmaModel.Statements.Obs.Grid
public import SigmaModel.Statements.Obs.Scalar

/-!
# Assembly of the free tower (paper, L778-L801, L929-L947, L6773-L6821)

These theorems are proved from the statements of this part.

* `exists_regularTower`: p.obs.scalar and l.obs.isometry "uniformly in `i ≥ 0` and large `L`", for
  every sequence of regular grids; the depth enters only through the induction. The mirror images of
  the grids carry the mirror images of all kernels, and two towers over the same grids approach each
  other geometrically in fixed exponential norms (u.s67.kernel-difference, l.count.common).
* `exists_stepGeometry`: the edge kernels which Theorem B asks for.
* `window_bounds`: the precision of a step satisfies l.obs.window; `selected_gram`: the selected
  rows give the same precision at the free sites.
* `isRegularPrefix_of_density`: the class of this part gives `IsRegularPrefix` of Theorem B.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

theorem latticeSymbol_nonneg (p : Fin 2 → ℝ) : 0 ≤ latticeSymbol p :=
  Finset.sum_nonneg fun μ _ => by linarith [Real.cos_le_one (p μ)]

theorem euclNorm_nonneg (x : Lattice) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

/-- A class which contains two given ones. -/
noncomputable def FormClass.join (F F' : FormClass) : FormClass where
  rate := min F.rate F'.rate
  lower := min F.lower F'.lower
  upper := max F.upper F'.upper
  rate_pos := lt_min F.rate_pos F'.rate_pos
  lower_pos := lt_min F.lower_pos F'.lower_pos

theorem IsForm.mono {F F' : FormClass} {κ : Lattice → ℝ} (h : IsForm F κ) (h1 : F'.rate ≤ F.rate)
    (h2 : F'.lower ≤ F.lower)
    (h3 : F.upper ≤ F'.upper) : IsForm F' κ where
  decay S := (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 (euclNorm_nonneg x))) (abs_nonneg _)).trans
        ((h.decay S).trans h3)
  turn := h.turn
  elliptic p hp := ⟨(mul_le_mul_of_nonneg_right h2 (latticeSymbol_nonneg p)).trans
      (h.elliptic p hp).1,
    (h.elliptic p hp).2.trans (mul_le_mul_of_nonneg_right h3 (latticeSymbol_nonneg p))⟩
  expand p hp := (h.expand p hp).trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))

theorem IsForm.narrow {F : FormClass} {κ : Lattice → ℝ} (h : IsForm F κ) : IsForm F.narrow κ :=
  h.mono (by have := F.rate_pos; simp only [FormClass.narrow]; linarith) le_rfl le_rfl

theorem IsForm.join_left {F F' : FormClass} {κ : Lattice → ℝ} (h : IsForm F κ) :
    IsForm (F.join F') κ :=
  h.mono (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)

theorem IsForm.join_right {F F' : FormClass} {κ : Lattice → ℝ} (h : IsForm F' κ) :
    IsForm (F.join F') κ :=
  h.mono (min_le_right _ _) (min_le_right _ _) (le_max_right _ _)

/-- A smaller rate and larger bounds. -/
theorem kernelLe_mono {X Y : Type*} {d : X → Y → ℝ} {a a' r r' c c' : ℝ} {A : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (ha : a' ≤ a) (hr : r ≤ r') (hc : c ≤ c') (h : KernelLe d a A r c) :
    KernelLe d a' A r' c' := by
  have key : ∀ x y, Real.exp (a' * d x y) * ‖A x y‖ ≤ Real.exp (a * d x y) * ‖A x y‖ := fun x y =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (hd x y)))
      (norm_nonneg _)
  have h0 : ∀ x y, 0 ≤ Real.exp (a' * d x y) * ‖A x y‖ := fun x y => by positivity
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have hs := Summable.of_nonneg_of_le (h0 x) (key x) (h.1 x).1
    exact ⟨hs, (hs.tsum_le_tsum (key x) (h.1 x).1).trans ((h.1 x).2.trans hr)⟩
  · have hs := Summable.of_nonneg_of_le (h0 · y) (key · y) (h.2 y).1
    exact ⟨hs, (hs.tsum_le_tsum (key · y) (h.2 y).1).trans ((h.2 y).2.trans hc)⟩

theorem edgeScalar_swap (t : ℝ) : (edgeScalar t).swap = edgeScalar t := by
  funext z μ ν
  have h2 : (1 - μ = 1 - ν) ↔ μ = ν := by fin_cases μ <;> fin_cases ν <;> decide
  simp only [EdgeCoef.swap, edgeScalar, swapAxes_eq_zero, h2]

theorem laplaceForm_swap (x : Lattice) : laplaceForm (swapAxes x) = laplaceForm x := by
  simp only [laplaceForm, swapAxes_eq_zero, stepNorm_swap]

/-- **Two towers of forms over the same grids approach each other** (L6779-L6788). The distance of
the inverse symbols contracts by `A 0 / ℓ² ≤ ρ²` in each step, without a loss. The exponential norm
is obtained from it afresh at each level, always at the rate `F.narrow.rate`. `B` does not depend on
the grids or on `ρ`. -/
theorem tower_difference (h1 : FreeDifferenceContract.Stmt) (h2 : InverseFormDifference.Stmt)
    (F : FormClass) : ∃ B : ℝ, 0 < B ∧ ∀ (A : ℕ → ℝ) (g : ℕ → StepGrid) (κ κ' : ℕ → Lattice → ℝ)
      (C C' : ℕ → Lattice → Lattice → ℝ) (ρ : ℝ), 0 ≤ ρ →
      (∀ i, (g i).IsRegular A ∧ A 0 ≤ ρ ^ 2 * ((g i).side : ℝ) ^ 2) →
      (∀ i, IsForm F (κ i) ∧ IsForm F (κ' i)) → IsFreeTower g κ C → IsFreeTower g κ' C' →
        ∀ i, InverseFormDiffLe (κ i) (κ' i) (B * (ρ ^ i) ^ 2) ∧
          FormDistLe (κ i) (κ' i) F.narrow.rate (B * ρ ^ i) := by
  obtain ⟨B, hB, h⟩ := h2 F
  refine ⟨max B (B * √B), lt_max_of_lt_left hB, fun A g κ κ' C C' ρ hρ hg hF hT hT' => ?_⟩
  have key : ∀ i, InverseFormDiffLe (κ i) (κ' i) (B * (ρ ^ i) ^ 2) := by
    intro i
    induction i with
    | zero => simpa using (h _ _ (hF 0).1 (hF 0).2).1
    | succ i ih =>
      have hs : (0 : ℝ) < ((g i).side : ℝ) ^ 2 := by
        have := (hg i).1.lawful.side_pos
        positivity
      have h3 := h1 A F (g i) (hg i).1 _ _ _ _ _ (by positivity) (hF i).1 (hF i).2
        (hT.cov i) (hT'.cov i) ih
      rw [hT.next, hT'.next]
      intro p hp
      refine (h3 p hp).trans ?_
      have h4 : A 0 / ((g i).side : ℝ) ^ 2 ≤ ρ ^ 2 := by
        rw [div_le_iff₀ hs]; exact (hg i).2
      calc A 0 / ((g i).side : ℝ) ^ 2 * (B * (ρ ^ i) ^ 2) ≤ ρ ^ 2 * (B * (ρ ^ i) ^ 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = B * (ρ ^ (i + 1)) ^ 2 := by ring
  intro i
  refine ⟨fun p hp => (key i p hp).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), fun S => ?_⟩
  refine ((h _ _ (hF i).1 (hF i).2).2 _ (key i) S).trans ?_
  rw [Real.sqrt_mul hB.le, Real.sqrt_sq (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **The free tower with its edge maps** (p.obs.scalar, l.obs.isometry). One class `F`, one set of
constants, and one choice of the functions `root` and `step` serve all levels and all sequences of
regular grids of large side, also a first inclined step followed by ordinary ones.

Last part (L6773-L6821, u.s67.kernel-difference): let two towers have the same grids, all of side
`ℓ`. At level `i` all kernels differ by at most `Bℓ ρ^i`, `ρ = √(A 0) / ℓ`, at a fixed rate. In
Section 16 the two towers are those of an inclined and of the ordinary grid, from level one on; in
Section 7 the ordinary tower from level one on, and the same tower from level two on. Each level
uses `Isometry` once at the rate `F.narrow.rate`, for forms whose difference is known at that rate.
-/
theorem exists_regularTower (h1 : LaplaceForm.Stmt) (h2 : FreeStep.Stmt) (h3 : Covariance.Stmt)
    (h4 : Isometry.Stmt) (h5 : FreeDifferenceContract.Stmt) (h6 : InverseFormDifference.Stmt)
    (h7 : CovarianceDifference.Stmt) (A : ℕ → ℝ) :
    ∃ (F : FormClass) (c₀ c B : ℝ) (ℓ₀ : ℕ) (root : (Lattice → ℝ) → EdgeCoef)
      (step : Bool → StepGrid → (Lattice → ℝ) → (Lattice → Lattice → ℝ) → StepOps Lattice Lattice),
      0 < c₀ ∧ c₀ < 1 ∧ 0 < c ∧ 0 < B ∧
      (∀ g : ℕ → StepGrid, (∀ i, (g i).IsRegular A ∧ ℓ₀ ≤ (g i).side) →
        ∃ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
          RegularTower A F c₀ c B root step g κ C) ∧
      ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ Bℓ : ℝ, 0 < Bℓ ∧
        ∀ (g : ℕ → StepGrid) (κ κ' : ℕ → Lattice → ℝ) (C C' : ℕ → Lattice → Lattice → ℝ) (ρ : ℝ),
          0 ≤ ρ → ρ ≤ 1 → A 0 ≤ ρ ^ 2 * (ℓ : ℝ) ^ 2 →
          (∀ i, (g i).IsRegular A ∧ (g i).side = ℓ) → (∀ i, IsForm F (κ i) ∧ IsForm F (κ' i)) →
          IsFreeTower g κ C → IsFreeTower g κ' C' → ∀ i,
            FormDistLe (κ i) (κ' i) F.narrow.rate (Bℓ * ρ ^ i) ∧
            (root (κ i)).DistLe (root (κ' i)) c (Bℓ * ρ ^ i) ∧
            (step false (g i) (κ i) (C i)).DistLe (step false (g i) (κ' i) (C' i)) (g i) Bℓ⁻¹
              (Bℓ * ρ ^ i) := by
  obtain ⟨F₀, hF₀⟩ := h1.1
  obtain ⟨F₁, hF₁⟩ := h2 A
  let F : FormClass := F₀.join F₁
  have hΔ : IsForm F laplaceForm := hF₀.join_left
  obtain ⟨ℓ₁, hstep⟩ := hF₁ F
  obtain ⟨c₀, c, B, ℓ₂, root, step, hc₀, hc₁, hc, hB, hroot, hroot₀, hO, hlip, hdiff⟩ :=
    h4 A F.narrow
  refine ⟨F, c₀, c, B, max ℓ₁ ℓ₂, root, step, hc₀, hc₁, hc, hB, fun g hg => ?_, fun ℓ hℓ => ?_⟩
  · -- the recursion on forms of the class, with a covariance chosen at each level
    have hex : ∀ (i : ℕ) (k : {k : Lattice → ℝ // IsForm F k}), ∃ C, (g i).IsCovariance k.1 C := by
      intro i k
      obtain ⟨_, _, _, _, h⟩ := h3 A F (g i).side
      obtain ⟨-, C, hC, -⟩ := h (g i) (hg i).1 rfl k.1 k.2
      exact ⟨C, hC⟩
    let good : ℕ → {k : Lattice → ℝ // IsForm F k} := fun i =>
      Nat.rec ⟨laplaceForm, hΔ⟩ (fun j k => ⟨(g j).nextForm (hex j k).choose,
        (hstep (g j) (hg j).1 ((le_max_left _ _).trans (hg j).2) k.1 _ k.2
          (hex j k).choose_spec).join_right⟩) i
    let κ : ℕ → Lattice → ℝ := fun i => (good i).1
    let C : ℕ → Lattice → Lattice → ℝ := fun i => (hex i (good i)).choose
    have hκ : ∀ i, IsForm F (κ i) := fun i => (good i).2
    have hcov : ∀ i, (g i).IsCovariance (κ i) (C i) := fun i => (hex i (good i)).choose_spec
    have hnext : ∀ i, κ (i + 1) = (g i).nextForm (C i) := fun i => rfl
    have hlev : ∀ i, (levelRoot c₀ root κ i).IsRoot (κ i) c₀ c B := by
      intro i
      unfold levelRoot
      split_ifs with hi
      · subst hi; exact hroot₀
      · exact (hroot _ (hκ i).narrow).1
    have hone := fun i => hO (g i) (i = 0) (κ i) (C i) (hg i).1 ((le_max_right _ _).trans (hg i).2)
      (hκ i).narrow (hκ (i + 1)).narrow (hcov i) fun h => by
        rw [of_decide_eq_true h]; rfl
    -- the same at the mirror image
    have hκ' : ∀ i, IsForm F fun x => κ i (swapAxes x) := fun i => (hκ i).swap
    have hcov' := fun i => (hcov i).swap
    have hnext' : ∀ i, (fun x => κ (i + 1) (swapAxes x)) = (g i).swapGrid.nextForm
        fun x y => C i (swapAxes x) (swapAxes y) := fun i => by
      rw [StepGrid.nextForm_swap, hnext]
    have hlev' : ∀ i, levelRoot c₀ root (fun i x => κ i (swapAxes x)) i =
        (levelRoot c₀ root κ i).swap := by
      intro i
      unfold levelRoot
      split_ifs with hi
      · exact (edgeScalar_swap _).symm
      · exact (hroot _ (hκ i).narrow).2
    have hrt' : ∀ i, (levelRoot c₀ root κ i).swap.IsRoot (fun x => κ i (swapAxes x)) c₀ c B := by
      intro i
      rw [← hlev' i]
      unfold levelRoot
      split_ifs with hi
      · subst hi
        have : (fun x => κ 0 (swapAxes x)) = laplaceForm := funext laplaceForm_swap
        rw [this]; exact hroot₀
      · exact (hroot _ (hκ' i).narrow).1
    have hone' := fun i => hO (g i).swapGrid (i = 0) (fun x => κ i (swapAxes x))
      (fun x y => C i (swapAxes x) (swapAxes y)) (hg i).1.swapGrid
      ((le_max_right _ _).trans (hg i).2) (hκ' i).narrow (hnext' i ▸ (hκ' (i + 1)).narrow)
      (hcov' i) fun h => by
        rw [of_decide_eq_true h]; exact funext laplaceForm_swap
    have hif : ∀ (κ : ℕ → Lattice → ℝ) i, (if decide (i = 0) = true then edgeScalar √(1 - c₀)
        else root (κ i)) = levelRoot c₀ root κ i := fun κ i => by simp [levelRoot]
    have hsucc : ∀ (κ : ℕ → Lattice → ℝ) i, root (κ (i + 1)) = levelRoot c₀ root κ (i + 1) :=
      fun κ i => by simp [levelRoot]
    refine ⟨κ, C, rfl, ⟨hcov, hnext⟩, hκ, fun i => ?_, ⟨hcov', hnext'⟩, fun i => ?_, fun i =>
      (hone i).2.2.2.2, fun hr => ?_⟩
    · obtain ⟨hs, he, hb, hv, -⟩ := hone i
      rw [hif, ← hnext, hsucc] at hs
      exact ⟨(hg i).1, (hκ i).narrow, (hκ (i + 1)).narrow, hcov i, hlev i, hlev (i + 1), hs, he, hb,
        hv⟩
    · obtain ⟨hs, he, hb, hv, -⟩ := hone' i
      have e1 := hif (fun i x => κ i (swapAxes x)) i
      have e2 := hsucc (fun i x => κ i (swapAxes x)) i
      rw [hlev'] at e1 e2
      rw [← hnext' i] at hs
      rw [e1, e2] at hs
      exact ⟨(hg i).1.swapGrid, (hκ' i).narrow, hnext' i ▸ (hκ' (i + 1)).narrow, hcov' i, hrt' i,
        hnext' i ▸ hrt' (i + 1), hs, he, hb, hv⟩
    · have hsw : ∀ i, ∀ x, κ i (swapAxes x) = κ i x := by
        intro i
        induction i with
        | zero => exact laplaceForm_swap
        | succ i ih =>
          have e : (fun x => κ i (swapAxes x)) = κ i := funext ih
          obtain ⟨_, _, _, _, h⟩ := h3 A F (g i).side
          obtain ⟨-, C', -, hu, -⟩ := h (g i) (hg i).1 rfl (κ i) (hκ i)
          have h5 := hcov' i
          rw [e, StepGrid.swapGrid_of_isReflective (hr i)] at h5
          have h6 := hnext' i
          rw [StepGrid.swapGrid_of_isReflective (hr i), hu _ h5, ← hu _ (hcov i), ← hnext] at h6
          exact congrFun h6
      intro i
      have e : (fun x => κ i (swapAxes x)) = κ i := funext (hsw i)
      refine ⟨hsw i, ?_, ?_⟩
      · rw [← hlev' i]
        exact congrArg (fun k => levelRoot c₀ root k i) (funext fun i => funext (hsw i))
      · obtain ⟨_, _, _, _, h⟩ := h3 A F (g i).side
        obtain ⟨-, C', -, hu, -⟩ := h (g i) (hg i).1 rfl (κ i) (hκ i)
        have h5 := hcov' i
        rw [e, StepGrid.swapGrid_of_isReflective (hr i)] at h5
        have h6 := (hone i).2.2.2.2
        rw [StepGrid.swapGrid_of_isReflective (hr i), e, hu _ h5, ← hu _ (hcov i)] at h6
        exact h6.isSwapCovariant
  · -- differences
    obtain ⟨B₁, hB₁, hform⟩ := tower_difference h5 h6 F
    obtain ⟨B₂, hB₂, hmaps⟩ := hdiff ℓ ((le_max_right _ _).trans hℓ)
    obtain ⟨B₃, hB₃, hcov⟩ := h7 A F.narrow ℓ
    -- one number for all bounds
    let K : ℝ := max (max B₂ B₃) 1 * max B₁ 1 + B * B₁
    have hm1 : 1 ≤ max B₁ 1 := le_max_right _ _
    have hm2 : B₁ ≤ max B₁ 1 := le_max_left _ _
    have hm3 : 1 ≤ max (max B₂ B₃) 1 := le_max_right _ _
    have hm4 : B₂ ≤ max (max B₂ B₃) 1 := (le_max_left _ _).trans (le_max_left _ _)
    have hm5 : B₃ ≤ max (max B₂ B₃) 1 := (le_max_right _ _).trans (le_max_left _ _)
    have hp : 0 < B * B₁ := mul_pos hB hB₁
    have hK : 0 < K := by positivity
    have hK1 : B₁ ≤ K := by
      have : 1 * max B₁ 1 ≤ max (max B₂ B₃) 1 * max B₁ 1 := by gcongr
      simp only [K]; linarith
    have hK2 : B * B₁ ≤ K := by
      have : 0 ≤ max (max B₂ B₃) 1 * max B₁ 1 := by positivity
      simp only [K]; linarith
    have hK3 : ∀ b, 0 < b → b ≤ max (max B₂ B₃) 1 → b * B₁ ≤ K ∧ K⁻¹ ≤ b⁻¹ := by
      intro b hb hbm
      have h1 : b * B₁ ≤ max (max B₂ B₃) 1 * max B₁ 1 := by gcongr
      have h2 : b * 1 ≤ max (max B₂ B₃) 1 * max B₁ 1 := by gcongr
      refine ⟨by simp only [K]; linarith, inv_anti₀ hb ?_⟩
      simp only [K]; linarith
    refine ⟨K, hK, fun g κ κ' C C' ρ hρ hρ1 hAρ hg hF hT hT' i => ?_⟩
    have hd := fun j => (hform A g κ κ' C C' ρ hρ (fun i => ⟨(hg i).1, by rw [(hg i).2]; exact hAρ⟩)
      hF hT hT' j).2
    have hρi : 0 ≤ ρ ^ i := pow_nonneg hρ i
    have hnx : FormDistLe ((g i).nextForm (C i)) ((g i).nextForm (C' i)) F.narrow.rate
        (B₁ * ρ ^ i) := by
      rw [← hT.next, ← hT'.next]
      refine fun S => (hd (i + 1) S).trans (mul_le_mul_of_nonneg_left ?_ hB₁.le)
      exact pow_le_pow_of_le_one hρ hρ1 (Nat.le_succ i)
    have hf := fun j => (hF j).1.narrow
    have hf' := fun j => (hF j).2.narrow
    obtain ⟨m1, m2⟩ := hmaps (g i) (hg i).1 (hg i).2 _ _ _ _ _ (hf i) (hf' i)
      (hT.next i ▸ hf (i + 1)) (hT'.next i ▸ hf' (i + 1)) (hT.cov i) (hT'.cov i) (hd i) hnx
    obtain ⟨n1, n2⟩ := hcov (g i) (hg i).1 (hg i).2 _ _ _ _ _ (hf i) (hf' i) (hT.cov i) (hT'.cov i)
      (hd i)
    have hs := (hO (g i) false (κ i) (C i) (hg i).1 ((hg i).2 ▸ (le_max_right _ _).trans hℓ) (hf i)
      (hT.next i ▸ hf (i + 1)) (hT.cov i) (by simp)).1
    have hs' := (hO (g i) false (κ' i) (C' i) (hg i).1 ((hg i).2 ▸ (le_max_right _ _).trans hℓ)
      (hf' i) (hT'.next i ▸ hf' (i + 1)) (hT'.cov i) (by simp)).1
    have q : ∀ b, b * B₁ ≤ K → b * (B₁ * ρ ^ i) ≤ K * ρ ^ i := fun b hb => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb hρi
    refine ⟨fun S => (hd i S).trans (mul_le_mul_of_nonneg_right hK1 hρi), fun S =>
      (hlip _ _ _ (hf i) (hf' i) (hd i) S).trans (q B hK2), ?_, ?_, ?_, ?_⟩
    · rw [hs.1, hs'.1]
      exact kernelLe_mono (fun x y => euclNorm_nonneg _) (hK3 B₃ hB₃ hm5).2 (q _ (hK3 B₃ hB₃ hm5).1)
        (q _ (hK3 B₃ hB₃ hm5).1) n1
    · rw [hs.2.1, hs'.2.1]
      exact kernelLe_mono (fun x y => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        (hK3 B₃ hB₃ hm5).2 (q _ (hK3 B₃ hB₃ hm5).1) (q _ (hK3 B₃ hB₃ hm5).1) n2
    · refine kernelLe_mono (fun x y => ?_) (hK3 B₂ hB₂ hm4).2 (q _ (hK3 B₂ hB₂ hm4).1)
        (q _ (hK3 B₂ hB₂ hm4).1) m1
      rcases x with x | x
      · exact Real.sqrt_nonneg _
      · exact euclNorm_nonneg _
    · exact kernelLe_mono (fun x y => euclNorm_nonneg _) (hK3 B₂ hB₂ hm4).2
        (q _ (hK3 B₂ hB₂ hm4).1) (q _ (hK3 B₂ hB₂ hm4).1) m2

/-- **The edge kernels of Theorem B exist**: for every bump and all large `L` there is a geometry
which satisfies `IsValid`. The constants `c₀, d_*, R_*` and the bound `B` are chosen before `L`. -/
theorem exists_stepGeometry (h0 : GridInstances.Stmt) (h1 : LaplaceForm.Stmt) (h2 : FreeStep.Stmt)
    (h3 : Covariance.Stmt)
    (h4 : Isometry.Stmt) (h5 : FreeDifferenceContract.Stmt) (h6 : InverseFormDifference.Stmt)
    (h7 : CovarianceDifference.Stmt) (h8 : GeometryValid.Stmt) {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ∃ (c₀ d R B : ℝ) (L₀ : ℕ), 0 < c₀ ∧ c₀ < 1 ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ ε : ℕ → EdgeCoef, (StepGeometry.ofRoots c₀ d R ε).IsValid φ L B := by
  obtain ⟨A, L₁, hA⟩ := h0 φ hφ
  obtain ⟨F, c₀, c, B, ℓ₀, root, step, hc₀, hc₁, hc, -, h, -⟩ :=
    exists_regularTower h1 h2 h3 h4 h5 h6 h7 A
  refine ⟨c₀, c₀ / 32, 2 * √2 / c, B, max L₁ ℓ₀, hc₀, hc₁, fun L _ hL => ?_⟩
  obtain ⟨hreg, hrefl, -⟩ := hA L ((le_max_left _ _).trans hL)
  obtain ⟨κ, C, hT⟩ := h (fun _ => ordinaryGrid φ L) fun _ => ⟨hreg, (le_max_right _ _).trans hL⟩
  exact ⟨levelRoot c₀ root κ, h8 φ A F c₀ c B (c₀ / 32) (2 * √2 / c) (by linarith)
    (by linarith) hc (by field_simp; exact le_rfl) L κ C _ hreg hT.form hT.start hT.tower
    (fun i => ⟨(hT.regular i).root, (hT.reflective (fun _ => hrefl) i).2.1⟩) (ite_eq_left rfl)⟩

/-- **The windows of a step**: the precision of every regular step of side `ℓ` satisfies the bounds
of l.obs.window on every torus, for all `v ≥ 0` and with the spectral bounds. The constants depend
on the classes and on `ℓ` only. -/
theorem window_bounds (h1 : PrecisionBounds.Stmt) (h2 : TorusSiteDist.Stmt) (h3 : WindowBounds.Stmt)
    (A : ℕ → ℝ) (F : FormClass)
    {c₀ c B : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c) (ℓ : ℕ) : ∃ a c₁ C₁ r₀ : ℝ, 0 < a ∧ 0 < c₁ ∧ 0 < C₁ ∧
      ∀ (O : StepOps Lattice Lattice) (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
          (ε ε' : EdgeCoef),
        O.IsRegularStep g A F c₀ c B κ C ε ε' → g.side = ℓ →
          ∀ (G G' : Type) [AddCommGroup G] [DecidableEq G] [AddCommGroup G'] (T : Periods G)
              (T' : Periods G'),
            Periods.IsCoarse g T T' → ∀ r : ℕ, r₀ ≤ r → ∀ E : Finset G,
              let A₀ := ((O.trunc g (r / 10 : ℕ)).fold T T').gram T.step c₀
              (∀ v : ℝ, 0 ≤ v →
                Bg.KernelBound T.dist (2 * a) (windowCov A₀ T.dist E r v) (C₁ / (1 + v))
                  (C₁ / (1 + v)) ∧
                Bg.KernelBound T.dist (2 * a) (windowDefect A₀ T.dist E r v)
                  (C₁ * Real.exp (-c₁ * r) / (1 + v)) (C₁ * Real.exp (-c₁ * r) / (1 + v))) ∧
              ∀ f : G → ℝ, let q := ∑ x ∈ E, ∑ y ∈ E, f x * windowCov A₀ T.dist E r 0 x y * f y
                c₁ * ∑ x ∈ E, f x ^ 2 ≤ q ∧ q ≤ C₁ * ∑ x ∈ E, f x ^ 2 := by
  obtain ⟨a, c₁, B₁, r₀, ha, hc₁, hB₁, hp⟩ := h1 A F c₀ c B ℓ hc₀ hc
  obtain ⟨K, hK, hd⟩ := h2
  obtain ⟨a', c', C', r', ha', hc', hC', hw⟩ := h3 c₁ B₁ a K hc₁ hB₁ ha hK
  refine ⟨a', c', C', max r₀ r', ha', hc', hC',
      fun O g κ C ε ε' hO hg G G' _ _ _ T T' hT r hr E => ?_⟩
  exact hw G _ T.dist r (hd G T) ((le_max_right _ _).trans hr)
    (hp O g κ C ε ε' hO hg G G' T T' hT r (by exact_mod_cast (le_max_left _ _).trans hr)) E

/-- **The selected rows give the full precision at the free sites** (L1235-L1248): `S` contains all
rows within `5M/2` of the marks which are not omitted; the omitted ones are near the marks, and the
sites of `E` are at least `3M` away. So `window_bounds` applies to the selected precision, and it is
positive definite. -/
theorem selected_gram (h1 : OmittedRowsZero.Stmt) (h2 : SelectedGram.Stmt) {g : StepGrid}
    {O : StepOps Lattice Lattice} {c₀ : ℝ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] {T : Periods G} {T' : Periods G'} {M : ℕ} {m : Finset (Mark G G')}
    (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') (hO : O.avg = g.avg)
    (hM : 100 * (g.side + 2) ≤ M) (S : Finset (RowOf G ⊕ G')) (E : Finset G)
    (hS : ∀ ρ, ρ ∉ S → NearMarks g T T' m (5 * M / 2) (Sum.elim rowSite (T.blockBase g T') ρ))
    (hE : ∀ x ∈ E, ¬ NearMarks g T T' m (3 * M) x) :
    let U := (O.trunc g (cutRange M)).fold T T'
    let D := fun (ρ : RowOf G ⊕ G') (x : G) =>
      Sum.elim (fun r => rowKer T.step c₀ U.root r x) (fun Y => -U.avg Y x) ρ
    ∀ x ∈ E, ∀ y ∈ E, ∑ ρ ∈ S, D ρ x * D ρ y = U.gram T.step c₀ x y := by
  intro U D x hx y hy
  have hs : (4 : ℝ) * (cutRange M : ℕ) ≤ M := by
    have : 4 * cutRange M ≤ M := by unfold cutRange; omega
    exact_mod_cast this
  have hr : ∀ e f : EdgeOf Lattice, (O.trunc g (cutRange M)).root e f ≠ 0 →
      euclNorm (e.1 - f.1) ≤ (cutRange M : ℕ) := fun e f h => by
    by_contra hh
    exact h (ite_eq_right hh)
  rw [h2 E S D (fun ρ hρ z hz => h1 g (O.trunc g (cutRange M)) c₀ (cutRange M : ℕ) G G' T T' M m hg
    hT hO hr hs hM ρ z (hS ρ hρ) (hE z hz)) x hx y hy, Fintype.sum_sum_type]
  simp only [D, StepOps.gram, kerMul, kerT, tsum_fintype, Sum.elim_inl, Sum.elim_inr, neg_mul_neg]

/-- **From the class of this part to the prefix of Theorem B** (L339, L349-L353): if the bulk data
of all levels are regular and the outputs of the observations are regular densities on the square
tori, the prefix is available. The geometry and the polynomials are those of Theorem B. -/
theorem isRegularPrefix_of_density (h : SquareDensityClass.Stmt) {n L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {S : StepGeometry} {a : ℕ → PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (hS : S.IsValid φ L C)
    (ha : ∀ i, CoefBound (a i) σ C) {H P D β : ℝ} {N : ℕ} {b : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {j R : ℕ} (hj : j ≤ N) (hR : 3 * L ^ j ≤ R) (hd : L ^ j ∣ R) (hb : ∀ i ≤ j, 0 < b i)
    (hu : ∀ i ≤ j, 0 < stepU n L H P (N - i))
    (hY : ∀ i ≤ j, (Y i).IsRegular Finset.univ 8 (stepM n L H (N - i)) (stepU n L H P (N - i)) 64
      (stepDelta n L H D (N - i)) (stepW n L H P (N - i)))
    (hf : ∀ i ≤ j, ∀ (w : ℕ) [NeZero w], L ^ i * w = R →
      (Periods.square w w).IsRegularDensity S i Finset.univ (b i) (a i) (Y i) 8
        (stepM n L H (N - i)) (stepU n L H P (N - i)) 64 (stepDelta n L H D (N - i))
        (stepW n L H P (N - i)) w (obsIter φ L w i b fun q => Real.exp (-torusEnergy β q))) :
    IsRegularPrefix φ L S a H P D β N b (fun i => (Y i).toBulkData) j R := by
  have key := fun i (hi : i ≤ j) (w : ℕ) (_ : NeZero w) f => h n w i L φ S (a i) σ C C (Y i)
    (stepM n L H (N - i)) (b i) (stepU n L H P (N - i)) 64 (stepDelta n L H D (N - i))
      (stepW n L H P (N - i)) f hS (ha i) (hb i hi) (hu i hi)
  exact ⟨hj, hR, hd, fun i hi => ⟨(key i hi 1 inferInstance fun _ => 0).1.mp (hY i hi),
    fun w hw hwR => (key i hi w hw _).2.mp (hf i hi w hwR)⟩⟩

end SigmaModel
