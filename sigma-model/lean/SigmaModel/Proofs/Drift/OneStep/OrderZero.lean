module

public import SigmaModel.Proofs.Drift.OneStep.Scalar
public import SigmaModel.Proofs.Drift.OneStep.QuarticDifference
public import SigmaModel.Proofs.Drift.OneStep.SexticBounds

/-!
# The undifferentiated part of the triangular estimate

L2410–L2420. The scalar, quartic and sextic terms at time zero
satisfy the two inequalities in the six-component comparison.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

/-- The common leading scalar row is the form kernel. -/
theorem trajectory_leading_row {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {κ : ℕ → Lattice → ℝ} {a : ℕ → PolyCoef} {T : ℕ → DriftSeries d Lattice}
    {M : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (hTraj : IsDriftMapTrajectory φ L κ a T M α ζ) (i : ℕ) :
    (T i).K 0 0 = κ i := by
  rw [(hTraj i).2.1]
  funext x
  simp [convKer]

/-- All order-zero components satisfy the one-step estimates. -/
theorem order_zero_bounds (hSchur : DriftSchurBounds.Stmt)
    (hReg : DriftMapRegularity.Stmt) (hHigh : DriftHighPrediction.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
      ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
        (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
        (∀ i, IsForm F (κ i)) →
        IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
        IsDriftMapTrajectory φ L κ a T M α ζ →
        (∀ i, IsDriftJetLocal h (T i)) →
        ∀ (i : ℕ) (j : Fin 6), (j = 0 ∨ j = 1 ∨ j = 3) →
          let N := fun i k => driftJetPartDistance h (T i) ⟨0, 0, 0⟩ k
          let δ := fun i k => driftJetPartDistance h (T (i + 1)) (T i) k
          (∀ k < j, N i k ≤ ENNReal.ofReal U ∧ N (i + 1) k ≤ ENNReal.ofReal U) →
          N (i + 1) j ≤ ENNReal.ofReal (1 / 4) * N i j + ENNReal.ofReal C ∧
            (N i j ≤ ENNReal.ofReal U →
              δ (i + 1) j ≤ ENNReal.ofReal (1 / 4) * δ i j +
                ENNReal.ofReal C * ∑ k ∈ Finset.univ.filter (· < j), δ i k) := by
  obtain ⟨h₀, hh₀, b₀⟩ := leading_hessian_bounds hSchur φ hφ F
  obtain ⟨h₁, hh₁, b₁⟩ := leading_quartic_upper hReg hHigh d hd φ hφ F
  obtain ⟨h₁', hh₁', b₁'⟩ := leading_quartic_difference hReg hHigh d hd φ hφ F
  obtain ⟨h₃, hh₃, b₃⟩ := leading_sextic_bounds hReg hHigh d hd φ hφ F
  refine ⟨min h₀ (min h₁ (min h₁' h₃)), lt_min hh₀ (lt_min hh₁ (lt_min hh₁' hh₃)),
    fun h hh hr => ?_⟩
  obtain ⟨L₀, b₀⟩ := b₀ h hh (hr.trans (min_le_left _ _))
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₁, b₁⟩ := b₁ h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨L₁', b₁'⟩ := b₁' h hh (hr''.trans (min_le_left _ _))
  obtain ⟨L₃, b₃⟩ := b₃ h hh (hr''.trans (min_le_right _ _))
  refine ⟨max L₀ (max L₁ (max L₁' L₃)), fun L _ hL U hU => ?_⟩
  have hL' := (le_max_right L₀ (max L₁ (max L₁' L₃))).trans hL
  have hL'' := (le_max_right L₁ (max L₁' L₃)).trans hL'
  obtain ⟨C₁, hC₁, b₁⟩ := b₁ L ((le_max_left _ _).trans hL') U hU
  obtain ⟨C₁', hC₁', b₁'⟩ := b₁' L ((le_max_left _ _).trans hL'') U hU
  obtain ⟨C₃, hC₃, b₃⟩ := b₃ L ((le_max_right _ _).trans hL'') U hU
  let C := max F.upper (max C₁ (max C₁' C₃))
  have hC₀ : F.upper ≤ C := le_max_left _ _
  have hC₁le : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁'le : C₁' ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hC₃le : C₃ ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC₃.trans_le hC₃le, ?_⟩
  intro κ C₀ a T M α ζ hF hFree hTraj hLoc i j hj N δ hPrev
  have hRow := trajectory_leading_row hTraj
  have hN₀ (k : ℕ) : N k 0 = driftStripNorm (κ k) h := by
    simp [N, driftJetPartDistance, hRow]
  have hδ₀ (k : ℕ) : δ k 0 = driftStripNorm (κ (k + 1) - κ k) h := by
    simp [δ, driftJetPartDistance, hRow]
  let r := fun x y : Lattice => euclNorm (y - x)
  have hN₁ (k : ℕ) : N k 1 = driftTensorNorm r h ((T k).F 0) := by
    simp [N, r, driftJetPartDistance]
  have hδ₁ (k : ℕ) : δ k 1 = driftTensorNorm r h ((T (k + 1)).F 0 - (T k).F 0) := by
    simp [δ, r, driftJetPartDistance]
  have hN₃ (k : ℕ) : N k 3 = driftTensorNorm r h (T k).G := by
    simp [N, r, driftJetPartDistance]
  have hδ₃ (k : ℕ) : δ k 3 = driftTensorNorm r h ((T (k + 1)).G - (T k).G) := by
    simp [δ, r, driftJetPartDistance]
  rcases hj with rfl | rfl | rfl
  · have he := b₀ L ((le_max_left _ _).trans hL) κ C₀ a T M α ζ hF hFree hTraj hLoc i
    exact ⟨he.1.trans ((ENNReal.ofReal_le_ofReal hC₀).trans (le_add_of_nonneg_left zero_le)),
      fun _ => he.2.trans (le_add_of_nonneg_right zero_le)⟩
  · have hn := hPrev 0 (by decide)
    rw [hN₀, hN₀] at hn
    have hb := b₁ κ C₀ a T M α ζ hF hFree hTraj hLoc i hn.1
    constructor
    · rw [hN₁, hN₁]
      exact hb.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hC₁le))
    · intro hN
      rw [hN₁] at hN
      have hdif := b₁' κ C₀ a T M α ζ hF hFree hTraj hLoc i hN
      rw [hδ₁, hδ₁]
      refine hdif.trans (add_le_add le_rfl (mul_le_mul (ENNReal.ofReal_le_ofReal hC₁'le)
        ?_ zero_le zero_le))
      rw [← hδ₀]
      exact Finset.single_le_sum (fun _ _ => zero_le) (by decide)
  · obtain ⟨hk, hk'⟩ := hPrev 0 (by decide)
    obtain ⟨hf, hf'⟩ := hPrev 1 (by decide)
    rw [hN₀] at hk
    rw [hN₁] at hf hf'
    have hb := b₃ κ C₀ a T M α ζ hF hFree hTraj hLoc i hk hf hf'
    constructor
    · rw [hN₃, hN₃]
      exact hb.1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hC₃le))
    · intro hN
      rw [hN₃] at hN
      rw [hδ₃, hδ₃]
      refine (hb.2 hN).trans (add_le_add le_rfl
        (mul_le_mul (ENNReal.ofReal_le_ofReal hC₃le) ?_ zero_le zero_le))
      rw [← hδ₀, ← hδ₁]
      have he : ({0, 1} : Finset (Fin 6)) ⊆ Finset.univ.filter (· < (3 : Fin 6)) := by decide
      exact (by simp : δ i 0 + δ i 1 ≤ ∑ k ∈ ({0, 1} : Finset (Fin 6)), δ i k).trans
        (Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => zero_le))

end SigmaModel.DriftMapOneStepBounds
