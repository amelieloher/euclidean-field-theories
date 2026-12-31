module

public import SigmaModel.Proofs.Step.LowExpansion.MeanReadout
public import SigmaModel.Proofs.Step.FormalContraction.Adapted
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Obs.Window.Finite
public import SigmaModel.Statements.Step.Low

/-! The short plane operator and complete covariance window (L2040–L2048). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} (X₀ : StepData)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

theorem short_ops_eq :
    (I).ops = X₀.shortO := by simp [StepData.shortIn,formalInput,StepOps.fold_plane]

theorem plane_ker_eq : (X).ker = X₀.cutO := by
  unfold StepOn.ker
  change X₀.cutO.fold Periods.plane Periods.plane = X₀.cutO
  exact StepOps.fold_plane _

theorem short_full_eq : (I).full = (X).rowK := by
  funext r x
  rw [SigmaModel.FormalInput.full, StepOn.rowK, plane_ker_eq, short_ops_eq]
  cases r with
  | inl r =>
    simp only [Sum.elim_inl, SigmaModel.FormalInput.rows, short_ops_eq]
    rfl
  | inr a => rfl

theorem short_prec_eq : (I).prec = (X).prec := by
  rw [SigmaModel.FormalInput.prec,short_ops_eq,StepOn.prec,plane_ker_eq]
  rfl

variable {X₀} {B : Finset Lattice}

theorem windowCov_zero_of_far {G : Type} [DecidableEq G]
    {A d : G → G → ℝ} {S : Finset G}
    {r v : ℝ} {x y : G} (hxy : ¬ d x y ≤ r) (hyx : ¬ d y x ≤ r) :
    windowCov A d S r v x y = 0 := by
  unfold windowCov
  rw [ObsWindow.windowInv_zero (by
    intro hh
    exact hxy (Finset.mem_filter.mp hh.1).2),
    ObsWindow.windowInv_zero (by
      intro hh
      exact hyx (Finset.mem_filter.mp hh.1).2)]
  ring

private theorem covK_zero {W : StepOn ℝ n Lattice Lattice} (x y : Lattice)
    (hxy : ¬ W.T.dist x y ≤ W.range) (hyx : ¬ W.T.dist y x ≤ W.range) :
    W.covK B ∅ x y = 0 := by
  unfold StepOn.covK
  exact @windowCov_zero_of_far Lattice (Classical.decEq _) W.prec W.T.dist
    (W.free B ∅) W.range 0 x y hxy hyx

private theorem plane_cov_zero (x y : Lattice)
    (hxy : ¬ Periods.plane.dist x y ≤ (X).range)
    (hyx : ¬ Periods.plane.dist y x ≤ (X).range) :
    (X).covK B ∅ x y = 0 :=
  covK_zero (B := B) (W := X) x y hxy hyx

theorem short_cov_zero (x y : Lattice)
    (hxy : ¬ Periods.plane.dist x y ≤ X₀.range)
    (hyx : ¬ Periods.plane.dist y x ≤ X₀.range) :
    X₀.shortO.cov x y = 0 := by
  unfold StepData.shortO
  exact windowCov_zero_of_far hxy hyx

/-- A complete local covariance window determines the whole covariance row at its anchor. -/
theorem covariance_read (hCov : ∀ x y : Lattice, planeBall x (3*(X).range+3) ⊆ (X).free B ∅ →
      y ∈ (X).free B ∅ → (X).covK B ∅ x y = (I).ops.cov x y)
    (x : Lattice) (hx : planeBall x (3*(X).range+3) ⊆ (X).free B ∅) (y : Lattice) :
    (X).covK B ∅ x y = (I).ops.cov x y := by
  by_cases hy : y ∈ (X).free B ∅
  · exact hCov x y hx hy
  · have hfar : ¬ Periods.plane.dist x y ≤ (X).range := by
      intro h
      apply hy
      apply hx
      exact (Tools.mem_plane_ball _ _ _).mpr (by
        rw [FormalContraction.plane_dist_eq] at h
        linarith [Nat.cast_nonneg (α := ℝ) (X).range])
    have hfar' : ¬ Periods.plane.dist y x ≤ (X).range := by
      rwa [Tools.dist_symm]
    rw [short_ops_eq]
    have h₁ := plane_cov_zero (B := B) x y hfar hfar'
    have h₂ := short_cov_zero (X₀ := X₀) x y hfar hfar'
    exact h₁.trans h₂.symm


end SigmaModel.LowExpansionAux
