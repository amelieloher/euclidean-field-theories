module

public import SigmaModel.Defs.Obs.Edges

/-!
# The mirror image of a grid (paper, L6654-L6658, L6699-L6704, L6936-L6944)

The exchange of the axes carries a grid to another grid, and the kernels of its step to the kernels
of the other one. The two inclined grids are exchanged; the ordinary grid is its own mirror image.
`StepOps.SwapPair` is the relation between the maps `𝖬, 𝖭` of the two steps.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

theorem swapAxes_swapAxes (x : Lattice) : swapAxes (swapAxes x) = x := by
  funext μ; fin_cases μ <;> rfl

theorem swapAxes_eq_zero {x : Lattice} : swapAxes x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← swapAxes_swapAxes x, h]; funext μ; fin_cases μ <;> rfl,
    fun h => by rw [h]; funext μ; fin_cases μ <;> rfl⟩

theorem swapAxes_injective : Function.Injective swapAxes := fun x y h => by
  rw [← swapAxes_swapAxes x, h, swapAxes_swapAxes]

theorem stepNorm_swap (x : Lattice) : stepNorm (swapAxes x) = stepNorm x := Nat.add_comm _ _

theorem latticeDiff_swap (ds : List (Fin 2)) : ∀ (f : Lattice → ℝ) (x : Lattice),
    latticeDiff ds (fun z => f (swapAxes z)) x = latticeDiff (ds.map (1 - ·)) f (swapAxes x) := by
  induction ds with
  | nil => intro f x; rfl
  | cons μ ds ih =>
    intro f x
    simp only [latticeDiff, List.map_cons]
    rw [← ih]
    refine congrArg (fun h => latticeDiff ds h x) (funext fun z => ?_)
    have : swapAxes (z + unitStep μ) = swapAxes z + unitStep (1 - μ) := by
      funext ν; fin_cases μ <;> fin_cases ν <;> simp [swapAxes, unitStep]
    rw [this]

namespace StepGrid

variable {g : StepGrid}

/-- The mirror image of a grid under the exchange of the axes (L6654-L6657): the site `swapAxes x`
has the weight and the block `swapAxes Y` which `x` and `Y` have in `g`. It exchanges the grids with
`O_+` and `O_-`. -/
def swapGrid (g : StepGrid) : StepGrid :=
  { g with im := -g.im, offset := ![g.offset 0, -g.offset 1] }

theorem swapGrid_of_isReflective (h : g.IsReflective) : g.swapGrid = g := by
  obtain ⟨h1, h2⟩ := h
  have e : ![g.offset 0, -g.offset 1] = g.offset := by
    funext μ; fin_cases μ <;> simp [h2]
  unfold swapGrid
  rw [e, h1, neg_zero, ← h1]

theorem slope_swap (g : StepGrid) (x : Lattice) :
    g.swapGrid.slope (swapAxes x) = swapAxes (g.slope x) := by
  obtain ⟨a0, a1⟩ := slope_apply g.swapGrid (swapAxes x)
  obtain ⟨b0, b1⟩ := slope_apply g x
  funext μ
  fin_cases μ
  · refine a0.trans (Eq.trans ?_ b1.symm); simp [swapGrid, swapAxes]; ring
  · refine a1.trans (Eq.trans ?_ b0.symm); simp [swapGrid, swapAxes]; ring

theorem index_swap (g : StepGrid) (x : Lattice) :
    g.swapGrid.index (swapAxes x) = swapAxes (g.index x) := by
  have h : ∀ μ, g.swapGrid.slope (swapAxes x) μ = g.slope x (1 - μ) := fun μ => by
    rw [slope_swap]; fin_cases μ <;> rfl
  funext μ
  simp only [index, h]
  fin_cases μ <;> rfl

theorem swapGrid_mulVec (g : StepGrid) (Y : Lattice) :
    g.swapGrid.mat *ᵥ swapAxes Y = swapAxes (g.mat *ᵥ Y) := by
  funext μ
  fin_cases μ <;>
    simp [swapGrid, mat, swapAxes, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem rawWeight_swap (g : StepGrid) (x : Lattice) :
    g.swapGrid.rawWeight (swapAxes x) = g.rawWeight x := by
  have h : ∀ μ, g.swapGrid.coord (swapAxes x) μ = g.coord x (1 - μ) := fun μ => by
    have : g.swapGrid.slope (swapAxes x) μ = g.slope x (1 - μ) := by
      rw [slope_swap]; fin_cases μ <;> rfl
    simp only [coord, this]; rfl
  simp only [rawWeight, index_swap, swapAxes_eq_zero, h]
  split_ifs
  · exact mul_comm _ _
  · rfl

theorem IsLawful.swapGrid (h : g.IsLawful) : g.swapGrid.IsLawful where
  side_pos := h.side_pos
  norm_sq := by simpa [StepGrid.swapGrid] using h.norm_sq
  no_tie x μ := by
    have := h.no_tie (swapAxes x) (1 - μ)
    have e : g.swapGrid.slope x μ = g.slope (swapAxes x) (1 - μ) := by
      conv_lhs => rw [← swapAxes_swapAxes x, slope_swap]
      fin_cases μ <;> rfl
    rw [e]; exact this
  origin := by
    have := index_swap g 0
    rw [h.origin] at this
    have e : swapAxes (0 : Lattice) = 0 := swapAxes_eq_zero.mpr rfl
    rwa [e] at this
  neighbour x μ := by
    have hx : x + unitStep μ = swapAxes (swapAxes x + unitStep (1 - μ)) := by
      funext ν; fin_cases μ <;> fin_cases ν <;> simp [swapAxes, unitStep]
    have e : g.swapGrid.index x = swapAxes (g.index (swapAxes x)) := by
      rw [← index_swap, swapAxes_swapAxes]
    rw [hx, index_swap, e]
    refine le_trans (le_of_eq ?_) (h.neighbour (swapAxes x) (1 - μ))
    simp [stepNorm, swapAxes, Nat.add_comm]

theorem twiceCentre_swap (g : StepGrid) (μ : Fin 2) :
    g.swapGrid.twiceCentre μ = g.twiceCentre (1 - μ) := by
  fin_cases μ <;> simp [swapGrid, twiceCentre, sub_eq_add_neg]

theorem mem_block_swap (g : StepGrid) (x : Lattice) :
    swapAxes x ∈ g.swapGrid.block ↔ x ∈ g.block := by
  simp only [block, Finset.mem_filter, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two, index_swap,
    swapAxes_eq_zero, twiceCentre_swap]
  have e : g.swapGrid.side = g.side := rfl
  simp only [e, swapAxes, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_self]
  tauto

theorem block_swap (g : StepGrid) : g.swapGrid.block = g.block.image swapAxes := by
  ext x
  rw [Finset.mem_image]
  refine ⟨fun h => ⟨swapAxes x, (mem_block_swap g _).mp (by rwa [swapAxes_swapAxes]),
    swapAxes_swapAxes x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact (mem_block_swap g y).mpr hy

theorem mass_swap (g : StepGrid) :
    ∑ z ∈ g.swapGrid.block, g.swapGrid.rawWeight z = ∑ z ∈ g.block, g.rawWeight z := by
  rw [block_swap, Finset.sum_image fun x _ y _ h => swapAxes_injective h]
  exact Finset.sum_congr rfl fun x _ => rawWeight_swap g x

theorem weight_swap (g : StepGrid) (x : Lattice) : g.swapGrid.weight (swapAxes x) = g.weight x := by
  rw [weight, weight, mass_swap, rawWeight_swap]

/-- The mirror image of a regular grid is regular with the same constants. -/
theorem IsRegular.swapGrid {A : ℕ → ℝ} (h : g.IsRegular A) : g.swapGrid.IsRegular A where
  lawful := h.lawful.swapGrid
  bump := h.bump
  mass_pos := by rw [mass_swap]; exact h.mass_pos
  weight_le x := by
    rw [← swapAxes_swapAxes x, weight_swap]; exact h.weight_le _
  diff_le ds S := by
    have e : g.swapGrid.weight = fun z => g.weight (swapAxes z) := funext fun z => by
      conv_lhs => rw [← swapAxes_swapAxes z, weight_swap]
    have h1 := h.diff_le (ds.map (1 - ·)) (S.image swapAxes)
    rw [List.length_map, Finset.sum_image fun x _ y _ h => swapAxes_injective h] at h1
    simp only [e, latticeDiff_swap]
    exact h1
  path x hx y hy := by
    obtain ⟨k, v, hk, h0, h1, h2, h3⟩ := h.path (swapAxes x)
      ((mem_block_swap g _).mp (by rwa [swapAxes_swapAxes])) (swapAxes y)
      ((mem_block_swap g _).mp (by rwa [swapAxes_swapAxes]))
    refine ⟨k, fun j => swapAxes (v j), hk, ?_, ?_, fun j hj => (mem_block_swap g _).mpr (h2 j hj),
      fun j hj => ?_⟩
    · simp only [h0, swapAxes_swapAxes]
    · simp only [h1, swapAxes_swapAxes]
    · have h4 := stepNorm_swap (v (j + 1) - v j)
      rw [h3 j hj] at h4
      exact h4

end StepGrid

/-! ### Mirror images of forms and covariances -/

/-- The exchange of the axes as a permutation of the plane. -/
def swapEquiv : Lattice ≃ Lattice := ⟨swapAxes, swapAxes, swapAxes_swapAxes, swapAxes_swapAxes⟩

theorem swapAxes_sub (x y : Lattice) : swapAxes (x - y) = swapAxes x - swapAxes y := by
  funext μ; fin_cases μ <;> rfl

theorem euclNorm_swap (x : Lattice) : euclNorm (swapAxes x) = euclNorm x := by
  simp only [euclNorm, swapAxes, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]

theorem formSymbol_swap (κ : Lattice → ℝ) (p : Fin 2 → ℝ) :
    formSymbol (fun x => κ (swapAxes x)) p = formSymbol κ fun μ => p (1 - μ) := by
  unfold formSymbol
  rw [← swapEquiv.tsum_eq]
  refine tsum_congr fun x => ?_
  change κ (swapAxes (swapAxes x)) * Real.cos (∑ μ, p μ * swapAxes x μ) = _
  rw [swapAxes_swapAxes]
  simp [Fin.sum_univ_two, swapAxes, add_comm]

theorem latticeSymbol_swap (p : Fin 2 → ℝ) :
    latticeSymbol (fun μ => p (1 - μ)) = latticeSymbol p := by
  simp [latticeSymbol, Fin.sum_univ_two, add_comm]

/-- The class of forms is invariant under the exchange of the axes. -/
theorem IsForm.swap {F : FormClass} {κ : Lattice → ℝ} (h : IsForm F κ) :
    IsForm F fun x => κ (swapAxes x) where
  decay S := by
    have := h.decay (S.image swapAxes)
    rw [Finset.sum_image fun x _ y _ h => swapAxes_injective h] at this
    simpa only [euclNorm_swap] using this
  turn x := by
    have e : swapAxes (quarterTurn x) = quarterTurn (quarterTurn (quarterTurn (swapAxes x))) := by
      funext μ; fin_cases μ <;> simp [swapAxes, quarterTurn]
    rw [e, h.turn, h.turn, h.turn]
  elliptic p hp := by
    have := h.elliptic (fun μ => p (1 - μ)) fun μ => hp _
    rwa [latticeSymbol_swap, ← formSymbol_swap] at this
  expand p hp := by
    have := h.expand (fun μ => p (1 - μ)) fun μ => hp _
    rw [latticeSymbol_swap, ← formSymbol_swap] at this
    refine this.trans (le_of_eq ?_)
    simp [Fin.sum_univ_two, add_comm]

theorem kerMul_swap (A B : Lattice → Lattice → ℝ) (x z : Lattice) :
    kerMul (fun x y => A (swapAxes x) (swapAxes y)) (fun x y => B (swapAxes x) (swapAxes y)) x z =
      kerMul A B (swapAxes x) (swapAxes z) :=
  swapEquiv.tsum_eq fun y => A (swapAxes x) y * B y (swapAxes z)

theorem kernelLe_swap {A : Lattice → Lattice → ℝ} {a r c : ℝ}
    (h : KernelLe (fun x y => euclNorm (x - y)) a A r c) :
    KernelLe (fun x y => euclNorm (x - y)) a (fun x y => A (swapAxes x) (swapAxes y)) r c := by
  have e : ∀ x y, euclNorm (x - y) = euclNorm (swapAxes x - swapAxes y) := fun x y => by
    rw [← swapAxes_sub, euclNorm_swap]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 (swapAxes x)
    simp only [e x]
    exact ⟨(swapEquiv.summable_iff (f := fun y => Real.exp (a * euclNorm (swapAxes x - y)) *
      ‖A (swapAxes x) y‖)).mpr h1, (swapEquiv.tsum_eq fun y =>
        Real.exp (a * euclNorm (swapAxes x - y)) * ‖A (swapAxes x) y‖).trans_le h2⟩
  · obtain ⟨h1, h2⟩ := h.2 (swapAxes y)
    simp only [e _ y]
    exact ⟨(swapEquiv.summable_iff (f := fun x => Real.exp (a * euclNorm (x - swapAxes y)) *
      ‖A x (swapAxes y)‖)).mpr h1, (swapEquiv.tsum_eq fun x =>
        Real.exp (a * euclNorm (x - swapAxes y)) * ‖A x (swapAxes y)‖).trans_le h2⟩

namespace StepGrid

variable {g : StepGrid}

theorem precision_swap (g : StepGrid) (κ : Lattice → ℝ) (x y : Lattice) :
    g.swapGrid.precision (fun x => κ (swapAxes x)) x y =
      g.precision κ (swapAxes x) (swapAxes y) := by
  have hi : ∀ z, g.swapGrid.index z = swapAxes (g.index (swapAxes z)) := fun z => by
    rw [← index_swap, swapAxes_swapAxes]
  have ha : ∀ Y z, g.swapGrid.avg (swapAxes Y) z = g.avg Y (swapAxes z) := fun Y z => by
    unfold avg
    rw [swapGrid_mulVec, ← weight_swap g, swapAxes_sub, swapAxes_swapAxes]
  have hj : swapAxes (g.index (swapAxes x)) = swapAxes (g.index (swapAxes y)) ↔
      g.index (swapAxes x) = g.index (swapAxes y) := swapAxes_injective.eq_iff
  simp only [precision, convKer, hi, ha, hj, swapAxes_sub]

/-- The mirror image of a covariance (L6657). -/
theorem IsCovariance.swap {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (h : g.IsCovariance κ C) :
    g.swapGrid.IsCovariance (fun x => κ (swapAxes x)) fun x y => C (swapAxes x) (swapAxes y) := by
  have hp : g.swapGrid.precision (fun x => κ (swapAxes x)) =
      fun x y => g.precision κ (swapAxes x) (swapAxes y) :=
    funext fun x => funext fun y => precision_swap g κ x y
  have h1 : ∀ x y : Lattice, kerOne (swapAxes x) (swapAxes y) = kerOne x y := fun x y => by
    unfold kerOne
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left (congrArg _ e)]
    · rw [ite_eq_right e, ite_eq_right fun h => e (swapAxes_injective h)]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, B, ha, hB⟩ := h.decay
    exact ⟨a, B, ha, kernelLe_swap hB⟩
  · funext x y
    rw [hp, kerMul_swap, h.left, h1]
  · funext x y
    rw [hp, kerMul_swap, h.right, h1]

/-- The mirror image of the prediction. -/
theorem pred_swap (g : StepGrid) (C : Lattice → Lattice → ℝ) (x Y : Lattice) :
    g.swapGrid.pred (fun x y => C (swapAxes x) (swapAxes y)) x Y =
      g.pred C (swapAxes x) (swapAxes Y) := by
  unfold pred
  rw [block_swap, Finset.sum_image fun x _ y _ h => swapAxes_injective h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : swapAxes (g.swapGrid.mat *ᵥ Y + swapAxes k) = g.mat *ᵥ swapAxes Y + k := by
    rw [← swapAxes_swapAxes (g.mat *ᵥ swapAxes Y + k)]
    congr 1
    conv_lhs => rw [← swapAxes_swapAxes Y, swapGrid_mulVec]
    funext μ; fin_cases μ <;> rfl
  change C (swapAxes x) (swapAxes (g.swapGrid.mat *ᵥ Y + swapAxes k)) * _ = _
  rw [e, weight_swap]

/-- The mirror image of the output form. -/
theorem nextForm_swap (g : StepGrid) (C : Lattice → Lattice → ℝ) :
    g.swapGrid.nextForm (fun x y => C (swapAxes x) (swapAxes y)) =
      fun Z => g.nextForm C (swapAxes Z) := by
  funext Z
  unfold nextForm
  rw [block_swap, Finset.sum_image fun x _ y _ h => swapAxes_injective h]
  simp only [swapAxes_eq_zero, weight_swap, pred_swap, swapAxes_swapAxes]

end StepGrid

/-- `U` holds the maps of `O` seen after the exchange of the axes. For `U = O` this is
`StepOps.IsSwapCovariant`. The exchange reverses the orientation of plaquettes. -/
structure StepOps.SwapPair (O U : StepOps Lattice Lattice) : Prop where
  /-- fine part of `𝖬` -/
  isoM : ∀ (i : Fin 2) (e : EdgeOf Lattice) (f : RowOf Lattice),
    U.isoM (Sum.inl (i, swapEdge e)) (f.1, swapEdge f.2) = O.isoM (Sum.inl (i, e)) f
  /-- edge rows of `𝖭` -/
  isoN : ∀ h f : RowOf Lattice,
    U.isoN (Sum.inl (h.1, swapEdge h.2)) (f.1, swapEdge f.2) = O.isoN (Sum.inl h) f
  /-- plaquette rows of `𝖭` -/
  isoN' : ∀ (Y : Lattice) (f : RowOf Lattice),
    U.isoN (Sum.inr (swapAxes Y)) (f.1, swapEdge f.2) = -O.isoN (Sum.inr Y) f

theorem StepOps.SwapPair.isSwapCovariant {O : StepOps Lattice Lattice} (h : O.SwapPair O) :
    O.IsSwapCovariant := ⟨h.isoM, h.isoN, h.isoN'⟩

end SigmaModel
