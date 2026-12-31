module

public import SigmaModel.Proofs.Drift.OneStep.SchurLineTransfer
import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# Identifying the plane Schur derivatives

L2310–2348 and L2412. The exact Schur fold identifies the scalar
line derivatives from the finite inverse estimates.
-/

public section

open Filter Set
open scoped ENNReal Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard DriftMapRegularity

/-- Scalar plane line, including the parameter derivative limits from the squares. -/
theorem plane_schur_line (hSchur : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ M : ℝ, 0 < M ∧
      ∀ κ κ' : Lattice → ℝ, IsDriftScalar F h ε κ → IsDriftScalar F h ε κ' →
        ∃ r : ℝ, 0 < r ∧
        ∃ C : ℝ → Lattice → Lattice → ℝ,
          (∀ t ∈ Ioo (-r) (1+r),
            (ordinaryGrid φ L).IsCovariance (scalarMix κ κ' t) (C t)) ∧
          ∀ t ∈ Ioo (-r) (1+r), ∀ x,
            let f (v : ℝ) := (ordinaryGrid φ L).nextForm (C v) x
            DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
            ∀ j : ℕ, j ≤ 2 →
              Tendsto (fun s => iteratedDeriv j (fun v =>
                squareSchur φ L s (scalarMix κ κ' v) 0 ((squarePeriods s).proj x)) t)
                atTop (𝓝 (iteratedDeriv j f t)) ∧
              (0 < j → |iteratedDeriv j f t| ≤ M * Real.exp (-c * euclNorm x) *
                (driftStripNorm (κ' - κ) h).toReal ^ j) := by
  classical
  obtain ⟨c, hL₀, hc, hhL, line⟩ := square_schur_line_bounds φ hφ F
  obtain ⟨a, hS, ha, hhS, schur⟩ := hSchur φ hφ F
  obtain ⟨Ag, Lg, hg⟩ := GridInstances.proof φ hφ
  refine ⟨c, min hL₀ hS, hc, lt_min hhL hhS, fun h hh hSmall => ?_⟩
  obtain ⟨εL, hεL, LL, line⟩ := line h hh (hSmall.trans (min_le_left _ _))
  obtain ⟨εS, _, hεS, _, LS, schur⟩ := schur h hh (hSmall.trans (min_le_right _ _))
  refine ⟨min εL (εS / 2), lt_min hεL (half_pos hεS), max Lg (max LL LS),
    fun L _ hL => ?_⟩
  have hG := (hg L ((le_max_left _ _).trans hL)).1
  have hL' := (le_max_right Lg (max LL LS)).trans hL
  obtain ⟨M, hM, line⟩ := line L ((le_max_left _ _).trans hL')
  have hSch := (schur L ((le_max_right _ _).trans hL')).1
  refine ⟨M, hM, fun κ κ' hk hk' => ?_⟩
  obtain ⟨r₁, hr₁, hLine⟩ := line κ κ' (scalar_rate_mono (by linarith) (min_le_left _ _) hk)
    (scalar_rate_mono (by linarith) (min_le_left _ _) hk') hk.1 hk'.1
  obtain ⟨r₂, hr₂, hNeigh⟩ := scalar_mix_neighbourhood hh hεS
    (scalar_radius_mono (min_le_right _ _) hk) (scalar_radius_mono (min_le_right _ _) hk')
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hI₁ (t : ℝ) (ht : t ∈ Ioo (-r) (1+r)) : t ∈ Ioo (-r₁) (1+r₁) :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1,
      ht.2.trans_le (by dsimp [r]; gcongr; exact min_le_left _ _)⟩
  have hI₂ (t : ℝ) (ht : t ∈ Ioo (-r) (1+r)) : t ∈ Ioo (-r₂) (1+r₂) :=
    ⟨(neg_le_neg (min_le_right _ _)).trans_lt ht.1,
      ht.2.trans_le (by dsimp [r]; gcongr; exact min_le_right _ _)⟩
  have hExist (t : ℝ) (ht : t ∈ Ioo (-r) (1+r)) := hSch _ (hNeigh t (hI₂ t ht))
  choose C hC using hExist
  let C₀ (t : ℝ) := if ht : t ∈ Ioo (-r) (1+r) then C t ht else 0
  let g := ordinaryGrid φ L
  let S (t : ℝ) := g.nextForm (C₀ t)
  let S₀ (s : ℕ) (t : ℝ) := squareSchur φ L s (scalarMix κ κ' t)
  have hEq (t : ℝ) (ht : t ∈ Ioo (-r) (1+r)) : C₀ t = C t ht := by
    dsimp only [C₀]
    exact dite_eq_left ht
  have hCov (t : ℝ) (ht : t ∈ Ioo (-r) (1+r)) :
      g.IsCovariance (scalarMix κ κ' t) (C₀ t) := by
    rw [hEq t ht]
    exact (hC t ht).1
  have hFold (t : ℝ) (ht : t ∈ Ioo (-r) (1+r)) :
      Summable (fun x => |S t x|) ∧ ∀ s,
      S₀ s t = foldKernel (squarePeriods s).lift (squarePeriods s).proj (convKer (S t)) := by
    have hsum : Summable (fun x => |S t x| * Real.exp (2 * a * euclNorm x)) := by
      dsimp only [S, g]
      rw [hEq t ht]
      exact (hC t ht).2.2.1
    have hs : Summable (fun x => |S t x|) :=
      hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
        le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
          (mul_nonneg (by positivity : 0 ≤ 2 * a) (Real.sqrt_nonneg _)))
    exact ⟨hs, fun s => exact_square_schur_fold hG
      (scalar_abs_summable hh.le (hNeigh t (hI₂ t ht))) (hCov t ht) s⟩
  refine ⟨r, hr, C₀, hCov, ?_⟩
  exact line_jet_limit_scaled hc hM.le ENNReal.toReal_nonneg S S₀ hFold
    (fun s t ht => hLine s t (hI₁ t ht))

end SigmaModel.DriftMapOneStepBounds
