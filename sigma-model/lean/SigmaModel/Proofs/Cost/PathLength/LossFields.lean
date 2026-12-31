module

public import SigmaModel.Proofs.Cost.PathLength.History
public import SigmaModel.Statements.Cost.Fixed
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm
public import SigmaModel.Proofs.Cost.LabelOne.Fields

/-!
# Discarded rotation fields along the path, L5081–L5085
-/

public section

open MeasureTheory
open scoped ENNReal Matrix
open Classical

namespace SigmaModel.CostPathLength.HistoryPath

open FormCalc

variable {n J : ℕ} {X : TorusChain} (D : HistoryPath X n J)

/-- Incoming matrix before the projection at an index. -/
@[expose] noncomputable def incoming (E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) :=
  retain (D.spin ω x) E (D.levels.take i)

/-- Discarded vertical rotation at a microscopic descendant. -/
@[expose] noncomputable def V (E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) :=
  verticalPart (D.spin ω x (D.k i)) (D.incoming E i x ω)

theorem V_skew (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (i : ℕ) (x : X.Grp 0) (ω : X.LocHistory J n) : (D.V E i x ω).transpose = -D.V E i x ω :=
  (PinProjections.proof n _ _ (retain_skew _ _ hE _)).2.1

theorem V_fixes (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (i : ℕ) (x : X.Grp 0) (ω : X.LocHistory J n) :
    Matrix.toEuclideanLin (D.V E i x ω) (D.spin ω x (D.k i) : Amb n) = 0 :=
  (PinProjections.proof n _ _ (retain_skew _ _ hE _)).2.2.2.1

theorem V_norm_le (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (i : ℕ) (x : X.Grp 0) (ω : X.LocHistory J n) : soNormSq (D.V E i x ω) ≤ soNormSq E :=
  ((projection_contract _ _ (retain_skew _ _ hE _)).2).trans (retain_norm_le _ _ hE _)

theorem V_zero (E : Matrix (Fin n) (Fin n) ℝ) (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.V E 0 x ω = E - D.R E 0 x ω := by
  simp [V, incoming, R, retain, retainedAt_zero, level_zero, verticalPart]

theorem V_succ (E : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (hi : i + 1 < D.levels.length)
    (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.V E (i + 1) x ω = D.R E i x ω - D.R E (i + 1) x ω := by
  rw [V, D.R_succ E hi, verticalPart]
  rfl

theorem V_chord (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (i : ℕ) (hi : i + 1 < D.levels.length) (x : X.Grp 0) (ω : X.LocHistory J n) :
    Real.sqrt (soNormSq (D.V E (i + 1) x ω)) ≤
      Real.sqrt (soNormSq (D.R E i x ω)) *
        ‖(D.spin ω x (D.k (i + 1)) : Amb n) - (D.spin ω x (D.k i) : Amb n)‖ := by
  have h := vertical_chord (D.spin ω x (D.k i)) (D.spin ω x (D.k (i + 1))) (D.R E i x ω)
    (D.R_skew E hE _ _ _) (D.R_horizontal E hE (by omega) _ _)
  change soNormSq (D.V E (i + 1) x ω) ≤ _ at h
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (soNormSq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h'

/-- The sum of all the discarded vertical rotations is the difference between
the initial plane and the final retained rotation. -/
theorem V_telescope (E : Matrix (Fin n) (Fin n) ℝ) (x : X.Grp 0)
    (ω : X.LocHistory J n) :
    (∑ i ∈ Finset.range D.levels.length, D.V E i x ω) =
      E - costPathFinal (D.spin ω x) D.B D.m E := by
  have h (i : ℕ) (hi : i < D.levels.length) :
      (∑ j ∈ Finset.range (i + 1), D.V E j x ω) = E - D.R E i x ω := by
    induction i with
    | zero => simp [D.V_zero]
    | succ i ih =>
      rw [Finset.sum_range_succ, ih (by omega), D.V_succ E i hi]
      abel
  have he : D.last + 1 = D.levels.length := by
    change (costLevels D.B D.m).length - 1 + 1 = (costLevels D.B D.m).length
    have := List.length_pos_iff.mpr (levels_ne_nil D.B D.m)
    omega
  rw [← he, h _ D.last_lt, R, retainedAt_final]

/-- Read the discarded field on its own level. -/
@[expose] noncomputable def coarseV (E : Matrix (Fin n) (Fin n) ℝ) {i : ℕ}
    (hi : i < D.levels.length) (y : X.Grp (D.k i)) (ω : X.LocHistory J n) :=
  let x := D.representative ((D.k_le hi).trans D.m_le) y
  if x ∈ D.S then D.V E i x ω else 0

theorem incoming_const (E : Matrix (Fin n) (Fin n) ℝ) {i : ℕ}
    (hi : i < D.levels.length) {x y : X.Grp 0}
    (hxy : ancestorAt X D.g (D.k i) x = ancestorAt X D.g (D.k i) y)
    (ω : X.LocHistory J n) : D.incoming E i x ω = D.incoming E i y ω := by
  cases i with
  | zero => rfl
  | succ i =>
    have hprev : D.k (i + 1) ≤ D.k i := level_antitone (by omega) hi
    have he' : ancestorAt X D.g (D.k i) x = ancestorAt X D.g (D.k i) y := by
      obtain ⟨h, hh⟩ := Nat.exists_eq_add_of_le hprev
      have hJ : D.k (i + 1) + h ≤ J := hh ▸ (D.k_le (by omega : i < D.levels.length)).trans D.m_le
      rw [hh, ancestorAt_add D.Lpos D.compatible _ _ hJ,
        ancestorAt_add D.Lpos D.compatible _ _ hJ, hxy]
    exact D.R_const E (by omega) he' ω

theorem coarseV_read (E : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i < D.levels.length)
    (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.coarseV E hi (ancestorAt X D.g (D.k i) x) ω = if x ∈ D.S then D.V E i x ω else 0 := by
  unfold coarseV
  let y := D.representative ((D.k_le hi).trans D.m_le) (ancestorAt X D.g (D.k i) x)
  have he := D.representative_ancestor ((D.k_le hi).trans D.m_le)
    (ancestorAt X D.g (D.k i) x)
  have hs : y ∈ D.S ↔ x ∈ D.S := ⟨D.saturated _ (D.k_le hi) y x he,
    D.saturated _ (D.k_le hi) x y he.symm⟩
  change (if y ∈ D.S then D.V E i y ω else 0) = _
  by_cases hx : x ∈ D.S
  · simp only [hx, hs.mpr hx, ite_true]
    unfold V
    rw [D.incoming_const E hi he ω, D.spin_const le_rfl ((D.k_le hi).trans D.m_le) he ω]
  · simp only [hx, mt hs.mp hx, ite_false]

end SigmaModel.CostPathLength.HistoryPath
