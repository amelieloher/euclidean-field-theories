module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.FreeStep.Grid
public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets

/-! The normalized block mean of a trimmed sample stays on a compact annulus.
Its derivatives have a uniform polynomial envelope (L2028–L2034). -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  {g : StepGrid}

/-- A weighted block mean inherits the common derivative bound since the weights
are nonnegative and sum to one. -/
theorem block_mean_path_jet {A : ℕ → ℝ} (hg : g.IsRegular A)
    (f : D → Lattice → Amb n) (a : D) (R : ℝ)
    (hf : ∀ k ∈ g.block, LiftFlatScore.JetAt 8 (fun t => f t k) a R) :
    LiftFlatScore.JetAt 8 (fun t => g.mean (f t)) a R := by
  have H := LiftFlatScore.JetAt.sum g.block (fun k hk => (hf k hk).smul (g.weight k))
  apply H.mono
  simp only [Real.norm_eq_abs, abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg _)]
  rw [← Finset.sum_mul, FreeStep.weight_sum hg, one_mul]

/-- Spins within chord distance two thirds of a common pole have an average
of norm between one third and one. -/
theorem block_mean_annulus {A : ℕ → ℝ} (hg : g.IsRegular A)
    (f : Lattice → Sph n) (p : Sph n)
    (hf : ∀ k ∈ g.block, ‖(f k : Amb n) - p‖ ≤ 2 / 3) :
    1 / 3 ≤ ‖g.mean (fun k => (f k : Amb n))‖ ∧
      ‖g.mean (fun k => (f k : Amb n))‖ ≤ 1 := by
  have hsub : g.mean (fun k => (f k : Amb n)) - p =
      ∑ k ∈ g.block, g.weight k • ((f k : Amb n) - p) := by
    unfold StepGrid.mean
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [FreeStep.weight_sum hg, one_smul]
  have hdist : ‖g.mean (fun k => (f k : Amb n)) - p‖ ≤ 2 / 3 := by
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ g.block, g.weight k * (2 / 3) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_smul, Real.norm_of_nonneg (ObsEnergy.grid_weight_nonneg hg k)]
        exact mul_le_mul_of_nonneg_left (hf k hk) (ObsEnergy.grid_weight_nonneg hg k)
      _ = 2 / 3 := by rw [← Finset.sum_mul, FreeStep.weight_sum hg, one_mul]
  constructor
  · have h := norm_sub_norm_le (p : Amb n) (g.mean (fun k => (f k : Amb n)))
    rw [norm_sub_rev, norm_eq_of_mem_sphere] at h
    linarith
  · unfold StepGrid.mean
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg _)]
    rw [FreeStep.weight_sum hg]

/-- Uniform normalized-mean jets for arbitrary bounded spin paths with a common pole
at the base point. -/
theorem chosen_mean_path_jet : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      {g : StepGrid} {A : ℕ → ℝ} (_hg : g.IsRegular A)
      (q : D → Config Lattice n) (a : D) (R : ℝ) (p : Sph n),
      1 ≤ R →
      (∀ k ∈ g.block, LiftFlatScore.JetAt 8 (fun t => (q t k : Amb n)) a R) →
      (∀ k ∈ g.block, ‖(q a k : Amb n) - p‖ ≤ 2 / 3) →
      LiftFlatScore.JetAt 8 (fun t =>
        ‖g.mean (fun k => (q t k : Amb n))‖⁻¹ • g.mean (fun k => (q t k : Amb n)))
        a (C * R ^ 17) := by
  obtain ⟨C,hC,h⟩ := Tools.jetAt_normalize_annulus 8
    (a := (1 / 3 : ℝ)) (b := 1) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro D _ _ n g A hg q a R p hR hq hdist
  obtain ⟨hl,hu⟩ := block_mean_annulus hg (q a) p hdist
  simpa only [max_eq_right hR, Nat.reduceMul, Nat.reduceAdd] using
    h (block_mean_path_jet hg (fun t k => (q t k : Amb n)) a R hq) hl hu

end SigmaModel.WindowRetained

