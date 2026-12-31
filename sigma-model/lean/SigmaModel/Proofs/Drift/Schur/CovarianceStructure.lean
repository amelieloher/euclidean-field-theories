module

public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Defs.Obs.Mirror
public import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# Uniqueness and equivariance of the drift covariance

The kernel identities at L2250 and L2310–L2340 use the same covariance at
every translate of a block, and are equivariant under the symmetries of the
square. These reductions require only absolute summability of the input.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open ObsFold

private theorem convolution_abs {κ : Lattice → ℝ} (hκ : Summable (fun x => |κ x|)) :
    AbsBound (convKer κ) := by
  let w (x : Lattice) := |κ x|
  have hn : 0 ≤ ∑' x, w x := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨∑' x, w x, ∑' x, w x, hn, hn, ?_, ?_⟩
  · intro x
    let e := Equiv.subRight x
    have h : Summable (fun y => w (e y)) := e.summable_iff.mpr hκ
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Real.norm_eq_abs, e, w,
      Equiv.subRight_apply] using And.intro h (e.tsum_eq w).le
  · intro y
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : e x = y - x := by simp [e, sub_eq_add_neg]
    have h : Summable (fun x => w (e x)) := e.summable_iff.mpr hκ
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Real.norm_eq_abs, he, w] using
      And.intro h (e.tsum_eq w).le

theorem precision_abs_of_summable {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : Summable (fun x => |κ x|)) : AbsBound (g.precision κ) := by
  rw [precision_eq hg.lawful]
  exact (convolution_abs hκ).add ((avg_abs hg).transpose.mul (avg_abs hg)).2

theorem covariance_unique {g : StepGrid} {κ : Lattice → ℝ} {C C' : Lattice → Lattice → ℝ}
    (hP : AbsBound (g.precision κ)) (hC : g.IsCovariance κ C) (hC' : g.IsCovariance κ C') :
    C = C' := calc
  C = kerMul C kerOne := (kerMul_one_right C).symm
  _ = kerMul C (kerMul (g.precision κ) C') := by rw [hC'.right]
  _ = kerMul (kerMul C (g.precision κ)) C' := (kerMul_assoc (cov_abs hC) hP (cov_abs hC')).symm
  _ = C' := by rw [hC.left, kerMul_one_left]

private theorem abs_reindex {K : Lattice → Lattice → ℝ} (e : Lattice ≃ Lattice)
    (hK : AbsBound K) : AbsBound (fun x y => K (e x) (e y)) := by
  obtain ⟨r, c, hr, hc, h⟩ := hK
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at h
  refine ⟨r, c, hr, hc, ?_, ?_⟩
  · intro x
    obtain ⟨hs, hb⟩ := h.1 (e x)
    have h' : Summable (fun y => ‖K (e x) (e y)‖) := e.summable_iff.mpr hs
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      And.intro h' ((e.tsum_eq (fun z => ‖K (e x) z‖)).le.trans hb)
  · intro y
    obtain ⟨hs, hb⟩ := h.2 (e y)
    have h' : Summable (fun x => ‖K (e x) (e y)‖) := e.summable_iff.mpr hs
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      And.intro h' ((e.tsum_eq (fun z => ‖K z (e y)‖)).le.trans hb)

theorem covariance_invariant {g : StepGrid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hP : AbsBound (g.precision κ)) (hC : g.IsCovariance κ C) (e : Lattice ≃ Lattice)
    (he : ∀ x y, g.precision κ (e x) (e y) = g.precision κ x y) :
    ∀ x y, C (e x) (e y) = C x y := by
  classical
  let C' x y := C (e x) (e y)
  have hC' := abs_reindex e (cov_abs hC)
  have hl : kerMul C' (g.precision κ) = kerOne := by
    funext x z
    simp only [kerMul, C']
    have h : (∑' y, C (e x) (e y) * g.precision κ (e y) (e z)) =
        kerMul C (g.precision κ) (e x) (e z) :=
      e.tsum_eq (fun y => C (e x) y * g.precision κ y (e z))
    by_cases hx : x = z <;> simpa [he, hC.left, kerOne, hx, e.injective.eq_iff] using h
  have hEq : C' = C := calc
    C' = kerMul C' kerOne := (kerMul_one_right C').symm
    _ = kerMul C' (kerMul (g.precision κ) C) := by rw [hC.right]
    _ = kerMul (kerMul C' (g.precision κ)) C := (kerMul_assoc hC' hP (cov_abs hC)).symm
    _ = C := by rw [hl, kerMul_one_left]
  exact fun x y => congrFun (congrFun hEq x) y

theorem covariance_translate {g : StepGrid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsLawful) (hP : AbsBound (g.precision κ)) (hC : g.IsCovariance κ C)
    (Z x y : Lattice) : C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y :=
  covariance_invariant hP hC (Equiv.addRight (g.mat *ᵥ Z)) (fun u v => by
    change g.precision κ (u + g.mat *ᵥ Z) (v + g.mat *ᵥ Z) = _
    simp only [StepGrid.precision, convKer, add_sub_add_right_eq_sub, hg.index_add,
      add_left_inj, avg_translate]) x y

theorem prediction_translate {g : StepGrid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsLawful) (hP : AbsBound (g.precision κ)) (hC : g.IsCovariance κ C)
    (Z x Y : Lattice) : g.pred C (x + g.mat *ᵥ Z) (Y + Z) = g.pred C x Y := by
  unfold StepGrid.pred
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mulVec_add, show g.mat *ᵥ Y + g.mat *ᵥ Z + k =
      g.mat *ᵥ Y + k + g.mat *ᵥ Z by abel, covariance_translate hg hP hC]

private def quarterTurnPerm : Lattice ≃ Lattice where
  toFun := quarterTurn
  invFun x := ![x 1, -x 0]
  left_inv x := by ext i; fin_cases i <;> simp [quarterTurn]
  right_inv x := by ext i; fin_cases i <;> simp [quarterTurn]

private def gridTurn (g : StepGrid) : Lattice ≃ Lattice :=
  quarterTurnPerm.trans (Equiv.addRight g.offset)

private theorem quarterTurn_add (x y : Lattice) :
    quarterTurn (x + y) = quarterTurn x + quarterTurn y := by
  ext i
  fin_cases i <;> simp [quarterTurn, add_comm]

private theorem quarterTurn_sub (x y : Lattice) :
    quarterTurn (x - y) = quarterTurn x - quarterTurn y := by
  ext i
  fin_cases i
  · change -(x 1 - y 1) = -x 1 - -y 1
    abel
  · rfl

private theorem quarterTurn_mat (g : StepGrid) (Y : Lattice) :
    quarterTurn (g.mat *ᵥ Y) = g.mat *ᵥ quarterTurn Y := by
  ext i
  fin_cases i <;> simp [StepGrid.mat, quarterTurn, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, add_comm]

private theorem avg_turn {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (Y x : Lattice) : g.avg (quarterTurn Y) (g.turn x) = g.avg Y x := by
  have h : g.turn x - g.mat *ᵥ quarterTurn Y = g.turn (x - g.mat *ᵥ Y) := by
    rw [← quarterTurn_mat, StepGrid.turn, StepGrid.turn, quarterTurn_sub]
    abel
  rw [StepGrid.avg, h, StepGrid.weight, hg.lawful.rawWeight_turn hg.bump]
  rfl

private theorem precision_turn {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : ∀ x, κ (quarterTurn x) = κ x) (x y : Lattice) :
    g.precision κ (g.turn x) (g.turn y) = g.precision κ x y := by
  have hdiff : g.turn y - g.turn x = quarterTurn (y - x) := by
    simp only [StepGrid.turn, add_sub_add_right_eq_sub, quarterTurn_sub]
  have hinj : Function.Injective quarterTurn := fun u v h => by
    have ht := congrArg quarterTurn h
    simp only [FreeStep.quarterTurn_twice, neg_inj] at ht
    exact ht
  simp only [StepGrid.precision, convKer, hdiff, hκ, hg.lawful.index_turn,
    hinj.eq_iff, avg_turn hg]

private theorem gridTurn_block {g : StepGrid} (hg : g.IsLawful) :
    g.block.map (gridTurn g).toEmbedding = g.block := by
  classical
  ext x
  rw [Finset.mem_map]
  have hinj : Function.Injective quarterTurn := fun u v h => by
    have ht := congrArg quarterTurn h
    simp only [FreeStep.quarterTurn_twice, neg_inj] at ht
    exact ht
  have hz : quarterTurn (0 : Lattice) = 0 := by decide
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply (ObsGrid.mem_block_iff_index hg _).mpr
    change g.index (g.turn y) = 0
    rw [hg.index_turn, (ObsGrid.mem_block_iff_index hg y).mp hy, hz]
  · intro hx
    let y := (gridTurn g).symm x
    have h : g.turn y = x := (gridTurn g).apply_symm_apply x
    refine ⟨y, (ObsGrid.mem_block_iff_index hg y).mpr ?_, h⟩
    apply hinj
    rw [← hg.index_turn, h, (ObsGrid.mem_block_iff_index hg x).mp hx, hz]

theorem nextForm_turn_of_summable {g : StepGrid} {A : ℕ → ℝ}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A)
    (hs : Summable (fun x => |κ x|)) (hκ : ∀ x, κ (quarterTurn x) = κ x)
    (hC : g.IsCovariance κ C) (Y : Lattice) :
    g.nextForm C (quarterTurn Y) = g.nextForm C Y := by
  have hCo := covariance_invariant (precision_abs_of_summable hg hs) hC (gridTurn g)
    (precision_turn hg hκ)
  have hw (x : Lattice) : g.weight (g.turn x) = g.weight x := by
    unfold StepGrid.weight
    rw [hg.lawful.rawWeight_turn hg.bump]
  have hp (x : Lattice) : g.pred C (g.turn x) (quarterTurn Y) = g.pred C x Y := by
    unfold StepGrid.pred
    conv_lhs => rw [← gridTurn_block hg.lawful, Finset.sum_map]
    simp only [Equiv.toEmbedding_apply]
    change (∑ k ∈ g.block,
      C (g.turn x) (g.mat *ᵥ quarterTurn Y + g.turn k) * g.weight (g.turn k)) = _
    have he (k : Lattice) : g.mat *ᵥ quarterTurn Y + g.turn k =
        g.turn (g.mat *ᵥ Y + k) := by
      rw [← quarterTurn_mat, StepGrid.turn, StepGrid.turn, quarterTurn_add, add_assoc]
    simp only [he, hw]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * g.weight k) (hCo x _)
  have hz : quarterTurn Y = 0 ↔ Y = 0 := by
    have hz₀ : quarterTurn (0 : Lattice) = 0 := by decide
    constructor
    · intro h
      have he := congrArg quarterTurn h
      rwa [FreeStep.quarterTurn_twice, hz₀, neg_eq_zero] at he
    · rintro rfl
      exact hz₀
  unfold StepGrid.nextForm
  simp only [hz]
  congr 1
  conv_lhs => rw [← gridTurn_block hg.lawful, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply]
  change (∑ k ∈ g.block, g.weight (g.turn k) * g.pred C (g.turn k) (quarterTurn Y)) = _
  simp only [hw, hp]

theorem nextForm_swap_of_summable {g : StepGrid} {A : ℕ → ℝ}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hr : g.IsReflective)
    (hs : Summable (fun x => |κ x|)) (hκ : ∀ x, κ (swapAxes x) = κ x)
    (hC : g.IsCovariance κ C) (Y : Lattice) :
    g.nextForm C (swapAxes Y) = g.nextForm C Y := by
  have hC' := hC.swap
  rw [StepGrid.swapGrid_of_isReflective hr, show (fun x => κ (swapAxes x)) = κ from
    funext hκ] at hC'
  have he := covariance_unique (precision_abs_of_summable hg hs) hC' hC
  have h := congrFun (g.nextForm_swap C) Y
  rw [StepGrid.swapGrid_of_isReflective hr, he] at h
  exact h.symm

end SigmaModel.DriftSchur
