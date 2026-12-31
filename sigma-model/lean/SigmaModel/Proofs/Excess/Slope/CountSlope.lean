module

public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Excess.Slope.Bump
public import SigmaModel.Proofs.Excess.Slope.SlitData
public import SigmaModel.Proofs.Excess.RealTime.RealTime
public import SigmaModel.Proofs.Excess.Small.ExcessBound
public import SigmaModel.Proofs.Excess.Compactness.Compactness
public import SigmaModel.Proofs.Excess.Shape.CountShape
public import SigmaModel.Proofs.Excess.Shape.CountNormLimit
public import SigmaModel.Proofs.Excess.Small.SlopeDecay
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Statements.Excess.Assembly
public import SigmaModel.Statements.Excess.Slope

/-! CountSlope, l.count.slope (L7121–L7214).
-/

public section

open Filter
open scoped Topology

namespace SigmaModel

open CountSlopeAux in
theorem CountSlope.proof_of (hbw : CountBoundedWindow.Stmt) (hrot : CountRotation.Stmt) :
    CountSlope.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := exists_isBump
  obtain ⟨L₁, hrot⟩ := hrot n hn φ hφ
  refine ⟨max L₁ 2, le_max_right _ _, fun L hL hdy => ?_⟩
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨P₀, Clog, -, -, hrot⟩ := hrot L hL2 ((le_max_left _ _).trans hL) hdy
  obtain ⟨H₁, hH₁, hrot⟩ := hrot P₀ (Clog * P₀ + 3) le_rfl (by linarith)
  refine ⟨H₁, hH₁.le, fun H hH => ?_⟩
  obtain ⟨k₀, hrot⟩ := hrot H hH
  let h : ℝ → ℕ := fun β => L ^ gridTop n L H β
  obtain ⟨c₁, c₂, hc₁, hc₂, hgrid⟩ := grid_compare hn hL2 H
  have hh : Tendsto h atTop atTop := tendsto_gridLength hn hc₁ hgrid
  obtain ⟨C, b₂, hC, -, hbw⟩ := hbw n hn c₁ (max c₁ c₂) hc₁ (le_max_left _ _)
  obtain ⟨C', δ, hC', hδ, hδ1, hdecay⟩ := CountSlopeDecay.proof 1 C (k₀ + 9) one_pos hC
    (by have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
        push_cast; linarith)
  refine ⟨C, C', δ, hC, hC', hδ, hδ1, ?_⟩
  intro D p hp _ U hU
  have hmesh : ∀ᶠ β in atTop, CountMesh (D.g p β) := by
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact countMesh_assembly CountRealTime.proof LocRectanglePressure.proof hn hβ (hp β hβ) D
  have I : SlopeInput n h D p C := by
    refine ⟨hh, hp, hmesh, ?_⟩
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop b₂, hgrid,
      hh.eventually_ge_atTop 3, hmesh] with β hβ hβ₂ hg h3 hme t w ht hw hth hwh
    have : NeZero w := ⟨by omega⟩
    have : NeZero (h β) := ⟨by omega⟩
    have hr : 0 < rBeta n β := Real.exp_pos _
    have h3R : (3 : ℝ) ≤ h β := by exact_mod_cast h3
    have hg0 : 0 ≤ D.g p β t w := by
      rw [famG D p hβ hw]
      exact ((CountRealTime.proof n hn β (p β) hβ (hp β hβ) w hw (D β hβ w hw)).2.1 t ht).2.2
    obtain ⟨_, hle⟩ := CountExcessBound.proof (D.g p β) hme (h β) h3 t w (by linarith)
      (by exact_mod_cast (by linarith : (h β : ℝ) ≤ w)) hg0
    refine ⟨hg0, hle.trans ?_⟩
    have hsq : D.g p β (h β) (h β) ≤ C := by
      rw [famG D p hβ h3, (CountRealTime.proof n hn β (p β) hβ (hp β hβ) (h β) h3
        (D β hβ (h β) h3)).2.2.2.2.2.2 (h β) h3]
      refine (hbw β (p β) hβ₂ (hp β hβ) (h β) hg.1
        (hg.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)) (h β) (h β) h3 h3
        ?_ ?_ ?_ ?_).2
      · linarith
      · omega
      · linarith
      · omega
    calc _ ≤ (t * w / (h β : ℝ) ^ 2) * C := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C * t * w / (h β : ℝ) ^ 2 := by ring
  have hrot' : ∀ (k : ℕ), k₀ + 1 ≤ k → ∀ (m : ℕ), 0 < m → ∀ ε > (0 : ℝ), ∀ᶠ β in atTop,
      ∀ (hb : 0 < k * h β) (hm : 0 < m), |countShiftLogDiff n β (k * h β) m hb hm| < ε := by
    intro k hk m hm ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (hrot k hk m hm)) ε hε] with β hβ hb hm'
    simpa [Real.dist_eq] using hβ
  refine ⟨CountCompactness.proof h (D.g p) 1 C one_pos hC hh I.mesh I.bound U hU, fun G hG => ?_⟩
  have hS := CountShape.proof U h (D.g p) 1 C G one_pos hG
  have hN := CountNormLimit.proof h (D.g p) D.s (D.a p) 1 C one_pos hh (by
    filter_upwards [eventually_gt_atTop 0] with β hβ w hw
    have : NeZero w := ⟨by omega⟩
    have hr := CountRealTime.proof n hn β (p β) hβ (hp β hβ) w hw (D β hβ w hw)
    refine ⟨fun s hs t ht hst => ?_, fun t ht => ?_⟩
    · change D.s β t w ≤ D.s β s w
      rw [famS D hβ hw, famS D hβ hw]
      exact hr.2.2.1 hs ht hst
    · rw [famS D hβ hw, famG D p hβ hw, famA D p hβ hw]
      exact ⟨(hr.2.1 t ht).2.1, rfl⟩) U hU G hG hS
  refine ⟨hS, hN, fun X hX => hdecay G hS (fun k hk =>
    slitData_of_named CountRealTime.proof hn I hrot' U hU G hG hS hN k hk) X (by linarith)⟩

end SigmaModel
