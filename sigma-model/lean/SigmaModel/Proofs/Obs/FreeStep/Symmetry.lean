module

public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-! Quarter-turn symmetry of the output kernel in `FreeStep` (L780, L6654–L6657). -/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

variable {g : StepGrid} {A : ℕ → ℝ} {F : FormClass} {κ : Lattice → ℝ}
  {C : Lattice → Lattice → ℝ}

private def turnEquiv : Lattice ≃ Lattice where
  toFun := quarterTurn
  invFun x := -quarterTurn x
  left_inv x := by change -quarterTurn (quarterTurn x) = x; rw [quarterTurn_twice, neg_neg]
  right_inv x := by funext i; fin_cases i <;> simp [quarterTurn]

private def siteTurn (g : StepGrid) : Lattice ≃ Lattice := turnEquiv.trans (Equiv.addRight g.offset)

private theorem quarterTurn_sub (x y : Lattice) :
    quarterTurn (x - y) = quarterTurn x - quarterTurn y := by
  funext i
  fin_cases i <;> simp [quarterTurn, sub_eq_add_neg, add_comm]

private theorem quarterTurn_add (x y : Lattice) :
    quarterTurn (x + y) = quarterTurn x + quarterTurn y := by
  funext i
  fin_cases i <;> simp [quarterTurn, add_comm]

private theorem quarterTurn_mat (g : StepGrid) (Y : Lattice) :
    quarterTurn (g.mat *ᵥ Y) = g.mat *ᵥ quarterTurn Y := by
  funext i
  fin_cases i <;> simp [quarterTurn, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    add_comm]

private theorem quarterTurn_zero : quarterTurn 0 = 0 := by
  funext i
  fin_cases i <;> simp [quarterTurn]

private theorem quarterTurn_inj {x y : Lattice} :
    quarterTurn x = quarterTurn y ↔ x = y := turnEquiv.injective.eq_iff

private theorem turn_add_mat (g : StepGrid) (x Y : Lattice) :
    g.turn (g.mat *ᵥ Y + x) = g.mat *ᵥ quarterTurn Y + g.turn x := by
  simp [StepGrid.turn, quarterTurn_add, quarterTurn_mat, add_assoc]

private theorem weight_turn (hg : g.IsRegular A) (x : Lattice) :
    g.weight (g.turn x) = g.weight x := by
  simp [StepGrid.weight, hg.lawful.rawWeight_turn hg.bump]

private theorem precision_turn (hg : g.IsRegular A) (hκ : IsForm F κ) (x y : Lattice) :
    g.precision κ (g.turn x) (g.turn y) = g.precision κ x y := by
  have havg (Y z : Lattice) : g.avg (quarterTurn Y) (g.turn z) = g.avg Y z := by
    have h : g.turn z - g.mat *ᵥ quarterTurn Y = g.turn (z - g.mat *ᵥ Y) := by
      simp only [StepGrid.turn, quarterTurn_sub, quarterTurn_mat]
      abel
    rw [StepGrid.avg, h, weight_turn hg]
    rfl
  have hd : g.turn y - g.turn x = quarterTurn (y - x) := by
    simp [StepGrid.turn, quarterTurn_sub]
  simp only [StepGrid.precision, convKer, hd, hκ.turn, hg.lawful.index_turn,
    quarterTurn_inj, havg]

private theorem reindex_kerMul (e : Lattice ≃ Lattice) (K J : Lattice → Lattice → ℝ)
    (x y : Lattice) :
    kerMul (fun z w => K (e z) (e w)) (fun z w => J (e z) (e w)) x y =
      kerMul K J (e x) (e y) :=
  e.tsum_eq (fun z => K (e x) z * J z (e y))

private theorem absBound_reindex (e : Lattice ≃ Lattice) (hC : ObsFold.AbsBound C) :
    ObsFold.AbsBound (fun x y => C (e x) (e y)) := by
  obtain ⟨r, c, hr, hc, h⟩ := hC
  refine ⟨r, c, hr, hc, ?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at h ⊢
  constructor
  · intro z
    let f w := ‖C (e z) w‖
    have hz : Summable f ∧ (∑' w, f w) ≤ r := h.1 (e z)
    exact ⟨e.summable_iff.mpr hz.1, (e.tsum_eq f).le.trans hz.2⟩
  · intro z
    let f w := ‖C w (e z)‖
    have hz : Summable f ∧ (∑' w, f w) ≤ c := h.2 (e z)
    exact ⟨e.summable_iff.mpr hz.1, (e.tsum_eq f).le.trans hz.2⟩

private theorem covariance_turn (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hC : g.IsCovariance κ C) (x y : Lattice) :
    C (g.turn x) (g.turn y) = C x y := by
  classical
  let e := siteTurn g
  let D (z w : Lattice) := C (e z) (e w)
  have hD : ObsFold.AbsBound D := absBound_reindex e (ObsFold.cov_abs hC)
  have hl : kerMul D (g.precision κ) = kerOne := by
    funext z w
    have hP : (fun u v => g.precision κ (e u) (e v)) = g.precision κ :=
      funext fun u => funext fun v => precision_turn hg hκ u v
    rw [← hP]
    change kerMul (fun u v => C (e u) (e v))
      (fun u v => g.precision κ (e u) (e v)) z w = _
    rw [reindex_kerMul, hC.left]
    simp [kerOne, e.injective.eq_iff]
  have h : D = C := calc
    D = kerMul D kerOne := (ObsFold.kerMul_one_right D).symm
    _ = kerMul D (kerMul (g.precision κ) C) := by rw [hC.right]
    _ = kerMul (kerMul D (g.precision κ)) C :=
      (ObsFold.kerMul_assoc hD (ObsFold.precision_abs hg hκ) (ObsFold.cov_abs hC)).symm
    _ = C := by rw [hl, ObsFold.kerMul_one_left]
  exact congrFun (congrFun h x) y

private theorem block_turn (hg : g.IsLawful) :
    g.block.map (siteTurn g).toEmbedding = g.block := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    change g.turn z ∈ g.block
    rw [ObsGrid.mem_block_iff_index hg, hg.index_turn, (ObsGrid.mem_block_iff_index hg z).mp hz]
    exact quarterTurn_zero
  · intro hx
    let z := (siteTurn g).symm x
    have hz : g.turn z = x := (siteTurn g).apply_symm_apply x
    refine Finset.mem_map.mpr ⟨z, ?_, hz⟩
    apply (ObsGrid.mem_block_iff_index hg z).mpr
    have hi : quarterTurn (g.index z) = 0 := by
      rw [← hg.index_turn, hz, (ObsGrid.mem_block_iff_index hg x).mp hx]
    exact quarterTurn_inj.mp (hi.trans quarterTurn_zero.symm)

theorem nextForm_turn (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (Z : Lattice) : g.nextForm C (quarterTurn Z) = g.nextForm C Z := by
  classical
  have h0 : quarterTurn Z = 0 ↔ Z = 0 := by
    simpa only [quarterTurn_zero] using (quarterTurn_inj (x := Z) (y := 0))
  have hp (x : Lattice) : g.pred C (g.turn x) (quarterTurn Z) = g.pred C x Z := by
    unfold StepGrid.pred
    conv_lhs => rw [← block_turn hg.lawful, Finset.sum_map]
    simp only [Equiv.toEmbedding_apply]
    change (∑ k ∈ g.block,
      C (g.turn x) (g.mat *ᵥ quarterTurn Z + g.turn k) * g.weight (g.turn k)) = _
    simp only [← turn_add_mat, covariance_turn hg hκ hC, weight_turn hg]
  unfold StepGrid.nextForm
  rw [if_congr h0 rfl rfl]
  congr 1
  conv_lhs => rw [← block_turn hg.lawful, Finset.sum_map]
  change (∑ k ∈ g.block, g.weight (g.turn k) * g.pred C (g.turn k) (quarterTurn Z)) = _
  simp only [weight_turn hg, hp]

end SigmaModel.FreeStep
