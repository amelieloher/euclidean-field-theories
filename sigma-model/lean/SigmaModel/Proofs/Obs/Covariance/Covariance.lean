module

public import SigmaModel.Proofs.Obs.Covariance.Coercivity
public import SigmaModel.Proofs.Obs.Covariance.Exponential
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Covariance (L795, L863–L867, L6663–L6670). -/

public section

open scoped Matrix

namespace SigmaModel.ObsCovariance

open ObsFold DriftSchur FreeStep ObsEnergy

private def turnEquiv : Lattice ≃ Lattice where
  toFun := quarterTurn
  invFun x := -quarterTurn x
  left_inv x := by change -quarterTurn (quarterTurn x) = x; rw [quarterTurn_twice, neg_neg]
  right_inv x := by funext i; fin_cases i <;> simp [quarterTurn]

private theorem quarterTurn_sub (x y : Lattice) :
    quarterTurn (x - y) = quarterTurn x - quarterTurn y := by
  funext i
  fin_cases i <;> simp [quarterTurn, sub_eq_add_neg, add_comm]

private theorem quarterTurn_mat (g : StepGrid) (Y : Lattice) :
    quarterTurn (g.mat *ᵥ Y) = g.mat *ᵥ quarterTurn Y := by
  funext i
  fin_cases i <;> simp [quarterTurn, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    add_comm]

private theorem precision_turn {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ) (x y : Lattice) :
    g.precision κ (g.turn x) (g.turn y) = g.precision κ x y := by
  have havg (Y z : Lattice) : g.avg (quarterTurn Y) (g.turn z) = g.avg Y z := by
    have h : g.turn z - g.mat *ᵥ quarterTurn Y = g.turn (z - g.mat *ᵥ Y) := by
      simp only [StepGrid.turn, quarterTurn_sub, quarterTurn_mat]
      abel
    rw [StepGrid.avg, h, StepGrid.weight, hg.lawful.rawWeight_turn hg.bump]
    rfl
  have hd : g.turn y - g.turn x = quarterTurn (y - x) := by
    simp [StepGrid.turn, quarterTurn_sub]
  have hinj (u v : Lattice) : quarterTurn u = quarterTurn v ↔ u = v :=
    turnEquiv.injective.eq_iff
  simp only [StepGrid.precision, convKer, hd, hκ.turn, hg.lawful.index_turn, hinj, havg]

private theorem covariance_symmetric {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A)
    (hκ : IsForm F κ) (hc : g.IsCovariance κ C) : kerT C = C := by
  have hl : kerMul (kerT C) (g.precision κ) = kerOne := by
    funext x y
    calc
      _ = kerMul (g.precision κ) C y x := by
        apply tsum_congr
        intro z
        change C z x * g.precision κ z y = g.precision κ y z * C z x
        rw [precision_symmetric g hκ z y, mul_comm]
      _ = kerOne x y := by rw [hc.right]; simp [kerOne, eq_comm]
  calc
    kerT C = kerMul (kerT C) kerOne := (kerMul_one_right _).symm
    _ = kerMul (kerT C) (kerMul (g.precision κ) C) := by rw [hc.right]
    _ = kerMul (kerMul (kerT C) (g.precision κ)) C :=
      (kerMul_assoc (cov_abs hc).transpose (precision_abs hg hκ) (cov_abs hc)).symm
    _ = C := by rw [hl, kerMul_one_left]

private theorem covariance_symmetries {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A)
    (hκ : IsForm F κ) (hc : g.IsCovariance κ C) :
    (∀ x y, C x y = C y x) ∧
    (∀ x y Z, C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y) ∧
    (∀ x y, C (g.turn x) (g.turn y) = C x y) ∧
    (g.IsReflective → (∀ x, κ (swapAxes x) = κ x) →
      (∀ x y, C (swapAxes x) (swapAxes y) = C x y) ∧
      ∀ Z, g.nextForm C (swapAxes Z) = g.nextForm C Z) := by
  have hp := precision_abs hg hκ
  refine ⟨fun x y => (congrFun (congrFun (covariance_symmetric hg hκ hc) x) y).symm,
    fun x y Z => cov_translate hg hκ hc Z x y, ?_, ?_⟩
  · exact covariance_invariant hp hc (turnEquiv.trans (Equiv.addRight g.offset))
      (precision_turn hg hκ)
  · intro hr hs
    have hc' := hc.swap
    rw [StepGrid.swapGrid_of_isReflective hr, funext hs] at hc'
    have he := covariance_unique hp hc' hc
    exact ⟨fun x y => congrFun (congrFun he x) y,
      nextForm_swap_of_summable hg hr (summable_abs_of_decay F.rate_pos.le hκ.decay) hs hc⟩

end SigmaModel.ObsCovariance

namespace SigmaModel

open ObsCovariance ObsEnergy ObsFold DriftSchur

theorem Covariance.proof : Covariance.Stmt := by
  intro A F ℓ
  let N : ℝ := (blockBox ℓ).card + 1
  let a := F.rate / 4
  let H := max F.upper 0 + Real.exp (F.rate * (4 * (ℓ : ℝ)))
  let M := (2 / a ^ 2) * (H * ∑' z : Lattice, Real.exp (-(F.rate / 2) * euclNorm z))
  let γ := min F.lower 1 / (2 * N ^ 2)
  let r := min a (Real.sqrt (γ / (2 * (M + 1))))
  let c := min γ (r / 2)
  let B := 2 * γ⁻¹ * (∑' z : Lattice, Real.exp (-c * euclNorm z)) + 1
  have hN : 1 ≤ N := by
    dsimp [N]
    linarith only [Nat.cast_nonneg (α := ℝ) (blockBox ℓ).card]
  have hγ : 0 < γ := div_pos (lt_min F.lower_pos zero_lt_one) (by positivity)
  have ha : 0 < a := div_pos F.rate_pos (by norm_num)
  have hM : 0 ≤ M := by
    dsimp [M, H]
    positivity
  have hr : 0 < r := lt_min ha (Real.sqrt_pos_of_pos (by positivity))
  have hc : 0 < c := lt_min hγ (half_pos hr)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨c, B, hc, hB, ?_⟩
  intro g hg hside κ hκ
  have hcard : (Fintype.card g.block : ℝ) ≤ N := by
    have hh := block_card_le hg.lawful
    rw [hside] at hh
    dsimp [N]
    exact (by exact_mod_cast hh : (Fintype.card g.block : ℝ) ≤ (blockBox ℓ).card).trans
      (by linarith)
  refine ⟨fun S f => (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (precision_coercive_real hg hκ hN hcard S f), ?_⟩
  have hm x S : ∑ y ∈ S, euclNorm (x - y) ^ 2 * Real.exp (a * euclNorm (x - y)) *
      |g.precision κ x y| ≤ M := by
    have h := precision_moment hg hκ x S
    simpa only [hside, a, H, M] using h
  obtain ⟨C, hC, hpoint⟩ := covarianceOfCoercivity ha hγ hM
    (fun x => by simpa only [Real.norm_eq_abs] using (precision_abs hg hκ).row x)
    (precision_symmetric g hκ) (precision_coercive hg hκ hN hcard) hm
  have hpoint' (x y : Lattice) : |C x y| ≤ 2 * γ⁻¹ *
      Real.exp (-(2 * c) * euclNorm (x - y)) := by
    refine (hpoint x y).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hh : 2 * c ≤ r := by
      have := min_le_right γ (r / 2)
      linarith
    exact mul_le_mul_of_nonneg_right (neg_le_neg hh) (Real.sqrt_nonneg _)
  have hker := kernelLe_of_pointwise_exp (show 0 < 2 * c by positivity) hpoint'
  rw [show 2 * c / 2 = c by ring] at hker
  have hker' : KernelLe (fun x y => euclNorm (x - y)) c C B B :=
    ⟨fun x => ⟨(hker.1 x).1, (hker.1 x).2.trans (by dsimp [B]; linarith)⟩,
      fun y => ⟨(hker.2 y).1, (hker.2 y).2.trans (by dsimp [B]; linarith)⟩⟩
  exact ⟨C, hC, fun C' hC' => covariance_unique (precision_abs hg hκ) hC' hC,
    hker', covariance_symmetries hg hκ hC⟩

end SigmaModel
