module

public import SigmaModel.Proofs.Spin.Prediction.Rows
public import SigmaModel.Proofs.Lift.BandFine.Plane
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds

/-!
# Uniform prediction row data
L3385 and L3542. The row and variance constants are fixed before the level.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open ObsFold ObsTrace

theorem tower_rows (Agrid : ℕ → ℝ) (F : FormClass) (c Cst : ℝ)
    (hc : 0 < c) (_hCst : 0 < Cst) :
    ∃ (a B : ℝ) (L₀ : ℕ), 0 < a ∧ 0 < B ∧ a ≤ c ∧ Cst ≤ B ∧
      ∀ (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
      (∀ i, (g i).IsRegular Agrid ∧ L₀ ≤ (g i).side ∧ IsForm F (κ i)) →
      IsFreeTower g κ C → ∀ k m : ℕ, ∀ x : Lattice,
      StarLe a (ancestor g k x m) (predChain g C k m x) B ∧
      HasSum (predChain g C k m x) 1 ∧
      predVar g C k m x =
        ∑' y, ∑' z, predChain g C k m x y * C (k + m) y z * predChain g C k m x z := by
  obtain ⟨a, B, Lr, ha, hB, _, hr⟩ := TraceRows.proof Agrid F
  obtain ⟨ap, Bp, Lp, hap, _, hp⟩ := Prediction.proof Agrid F
  refine ⟨min a c, max B Cst, max Lr Lp, lt_min ha hc,
    hB.trans_le (le_max_left _ _), min_le_right _ _, le_max_right _ _, ?_⟩
  intro g κ C hg ht k m x
  have hpred (i : ℕ) := hp (g i) (hg i).1 ((le_max_right _ _).trans (hg i).2.1)
    (κ i) (C i) (hg i).2.2 (ht.cov i)
  have hAbs (i : ℕ) : AbsBound ((g i).pred (C i)) := by
    apply AbsBound.of_weighted hap.le (d := fun x Y => (g i).centreDist x Y / (g i).side)
    · intro x Y
      unfold StepGrid.centreDist
      positivity
    · simpa only [latticeDiff, List.length_nil, pow_zero, div_one] using (hpred i).1 [] (by simp)
  obtain ⟨hT, hmass⟩ := chain_abs_mass hAbs (fun i => (hpred i).2.1) k m
  have hrow := hr g κ C
    (fun i => ⟨(hg i).1, (le_max_left _ _).trans (hg i).2.1, (hg i).2.2⟩) ht k m x
  obtain ⟨aC, BC, haC, hC⟩ := (ht.cov (k+m)).decay
  have hCov : AbsBound (C (k+m)) :=
    AbsBound.of_weighted haC.le (fun _ _ => Real.sqrt_nonneg _) hC
  refine ⟨star_mono (LiftBandFine.star_rate hrow (min_le_left _ _)) (le_max_left _ _),
    hmass x, variance_double_sum k m x hT hCov⟩

theorem kernel_bound_weaken {X Y : Type} {d : X → Y → ℝ} {a a' B B' D D' : ℝ}
    {K : X → Y → ℝ} (h : KernelLe d a K B D) (ha : a' ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (hB : B ≤ B') (hD : D ≤ D') : KernelLe d a' K B' D' := by
  have h' := FormalContraction.kernel_rate_mono h ha hd
  exact ⟨fun x => ⟨(h'.1 x).1, (h'.1 x).2.trans hB⟩,
    fun y => ⟨(h'.2 y).1, (h'.2 y).2.trans hD⟩⟩

theorem regular_weaken {O : StepOps Lattice Lattice} {g : StepGrid} {A : ℕ → ℝ}
    {F : FormClass} {c₀ a a' B B' : ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (ha : a' ≤ a) (hB : B ≤ B')
    (h : O.IsRegularStep g A F c₀ a B κ C ε ε') :
    O.IsRegularStep g A F c₀ a' B' κ C ε ε' := by
  have hside : 0 ≤ (g.side : ℝ) := by positivity
  have root {e : EdgeCoef} {κ : Lattice → ℝ} (h : e.IsRoot κ c₀ a B) :
      e.IsRoot κ c₀ a' B' := by
    refine ⟨h.symm, h.form, h.nonneg, ?_, h.turn⟩
    intro S
    refine (Finset.sum_le_sum fun x _ => ?_).trans ((h.bound S).trans hB)
    have : 0 ≤ euclNorm x := Real.sqrt_nonneg _
    gcongr
  refine ⟨h.grid, h.form, h.form', h.cov, root h.root, root h.root', h.step, h.exact,
    ?_, h.covariant⟩
  refine ⟨kernel_bound_weaken h.bounded.root ha (fun _ _ => Real.sqrt_nonneg _) hB hB,
    kernel_bound_weaken h.bounded.root' ha (fun _ _ => Real.sqrt_nonneg _) hB hB,
    kernel_bound_weaken h.bounded.isoM_fine ha (fun _ _ => ?_) (div_le_div_of_nonneg_right hB hside)
      (mul_le_mul_of_nonneg_right hB hside),
    kernel_bound_weaken h.bounded.isoM_coarse ha (fun _ _ => Real.sqrt_nonneg _) hB hB,
    kernel_bound_weaken h.bounded.isoN ha (fun _ _ => Real.sqrt_nonneg _) hB hB⟩
  unfold StepGrid.centreDist
  positivity

end SigmaModel.SpinPredictionBounds
