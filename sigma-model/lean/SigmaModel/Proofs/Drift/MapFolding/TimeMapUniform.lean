module

public import SigmaModel.Proofs.Drift.MapFolding.TimeCorrectionUniform
public import SigmaModel.Proofs.Drift.MapFolding.TimeMapAlgebra
import SigmaModel.Proofs.Drift.PlaneMap.Grid

/-!
# Uniform time jets of the entire finite map

L2430. A fixed coarse decay rate controls four time derivatives
of every degree-two, degree-four and degree-six entry.
-/

public section

open Filter
open scoped ENNReal Matrix Topology

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapRegularity

private theorem binary_diameter {Y : Type} (dist : Y → Y → ℝ)
    (hself : ∀ x, dist x x = 0) (hsym : ∀ x y, dist x y = dist y x)
    (hpos : ∀ x y, 0 ≤ dist x y) (I : Fin 2 → Y) :
    (⨆ i, ⨆ l, dist (I i) (I l)) = dist (I 0) (I 1) := by
  apply le_antisymm
  · refine ciSup_le fun i => ciSup_le fun l => ?_
    fin_cases i <;> fin_cases l
    · simpa only [hself] using hpos (I 0) (I 1)
    · exact le_rfl
    · exact (hsym _ _).le
    · simpa only [hself] using hpos (I 0) (I 1)
  · exact (Finite.le_ciSup (fun l : Fin 2 => dist (I 0) (I l)) 1).trans
      (Finite.le_ciSup (fun i : Fin 2 => ⨆ l : Fin 2, dist (I i) (I l)) 0)

theorem finite_time_map_uniform {d L q : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    (hq : q = 1 ∨ q = 3 ∨ q = 5)
    {F : FormClass} {h ε cs A B : ℝ} (hh : 0 < h) (hcs : 0 < cs)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hscale : cs / (4 * L) < h / 4)
    (hscale' : cs / 4 * 6 ≤ h / 4 * (L : ℝ))
    (hscalar : ∀ κ, IsDriftScalar F h ε κ →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
      ∀ x y, |C x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-(cs / L) * euclNorm (y - x))) :
    ∃ J : ℝ, 0 < J ∧
      ∀ (T : DriftSeries d Lattice), IsDriftJetLocal h T →
      driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B →
      ∀ (u : ℝ), |u| ≤ 1 →
      (∀ᶠ t in 𝓝 u, ∃ κ, (T.eval t).K = convKer κ ∧ IsDriftScalar F h ε κ) →
      ∀ (s : ℕ) [NeZero s] (I : Fin (q+1) → Site s s) (w : Fin (q+1) → Amb d),
      (∀ i, ‖w i‖ ≤ 1) →
      let Q := Periods.square s s
      let f (t : ℝ) := driftSquareMap φ L s (T.eval t) t (q+1) I w
      ContDiffAt ℝ 4 f u ∧ ∀ j ≤ 4,
        Real.exp (cs/4/18/2 * ⨆ i, ⨆ l, Q.dist (I i) (I l)) *
          |iteratedDeriv j f u| ≤ J := by
  classical
  let g := ordinaryGrid φ L
  let a := cs / 4
  have ha : 0 < a := by positivity
  let S₀ := 2 * B * foldLineFactor h
  let δ := max 1 (2 * S₀)
  obtain ⟨M, hM, hscalarU⟩ := finite_time_scalar_bounds (d := d) hg hh hcs hA hB hscale hscalar 4
  let J₀ := correctionBudget g d (q+1) 4 a S₀ M * δ ^ 4
  let J₁ := J₀ + (1 + M)
  have hJ₀ : 0 ≤ J₀ := mul_nonneg (correction_budget_pos g d _ 4 a S₀ M
    (zero_le_one.trans hM)).le (by positivity)
  have hJ₁ : 0 < J₁ := by dsimp [J₁]; linarith
  refine ⟨(1 + 4 * 2 ^ 4) * J₁, by positivity, ?_⟩
  intro T hT hN u hu hloc s _ I w hw Q f
  let P := Periods.square (L * s) (L * s)
  let Qm := driftAverageMatrix g P Q
  let V (t : ℝ) := (T.eval t).fold P
  let C (t : ℝ) : Matrix _ _ ℝ := (Matrix.of (V t).K + Qmᵀ * Qm)⁻¹
  let S (t : ℝ) : Matrix _ _ ℝ := 1 - Qm * (C t * Qmᵀ)
  let A₁ (t : ℝ) := (driftFiniteCorrections Qm (V t) (q+1)).1 I w
  let A₂ (t : ℝ) := (driftFiniteCorrections Qm (V t) (q+1)).2 I w
  let Z (t : ℝ) := if q+1 = 2 then S t (I 0) (I 1) * inner ℝ (w 0) (w 1) else 0
  obtain ⟨hPSD, hsC, hsR, hsS, hbC, hbR, hbS⟩ := hscalarU T hT hN u hu hloc s
  have hC := finite_time_correction_uniform hg P Q (ObsFold.square_coarse φ L s)
    (show q + 1 ≤ 6 by omega) hh hB ha hM hscale' T hT hN u hu I w hw
    hPSD hsC hsR hbC hbR
  have h₁ : ContDiffAt ℝ 4 A₁ u ∧ ∀ j ≤ 4,
      Real.exp (a/18/2 * ⨆ i, ⨆ l, Q.dist (I i) (I l)) * |iteratedDeriv j A₁ u| ≤ J₁ := by
    have h := hC 0
    exact ⟨h.1, fun j hj => (h.2 j hj).trans (by dsimp [J₁]; linarith)⟩
  have h₂ : ContDiffAt ℝ 4 A₂ u ∧ ∀ j ≤ 4,
      Real.exp (a/18/2 * ⨆ i, ⨆ l, Q.dist (I i) (I l)) * |iteratedDeriv j A₂ u| ≤ J₁ := by
    have h := hC 1
    exact ⟨h.1, fun j hj => (h.2 j hj).trans (by dsimp [J₁]; linarith)⟩
  have hZ : ContDiffAt ℝ 4 Z u ∧ ∀ j ≤ 4,
      Real.exp (a/18/2 * ⨆ i, ⨆ l, Q.dist (I i) (I l)) *
        |iteratedDeriv j Z u| ≤ J₁ := by
    by_cases hq' : q = 1
    · subst q
      have hz : Z = fun t => S t (I 0) (I 1) * inner ℝ (w 0) (w 1) := by
        funext t
        simp only [Z, Nat.reduceAdd, ite_true]
      rw [hz]
      refine ⟨(hsS _ _).mul contDiffAt_const, fun j hj => ?_⟩
      rw [iteratedDeriv_mul_const_field, abs_mul]
      obtain ⟨_, _, hm⟩ := TorusSiteDist.proof
      rw [binary_diameter Q.dist (hm _ Q).self (hm _ Q).symm (hm _ Q).nonneg I]
      have hi : |inner ℝ (w 0) (w 1)| ≤ 1 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hw 0) (hw 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul (hbS j hj (I 0) (I 1)) hi (abs_nonneg _) (by positivity))
        (Real.exp_pos _).le).trans ?_
      rw [mul_one, mul_left_comm, ← Real.exp_add]
      have hrate : a/18/2 * Q.dist (I 0) (I 1) + -a * Q.dist (I 0) (I 1) ≤ 0 := by
        nlinarith [mul_nonneg ha.le ((hm _ Q).nonneg (I 0) (I 1))]
      refine (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr hrate)).trans ?_
      dsimp [J₁]; linarith
    · have hz : Z = fun _ => 0 := by funext t; simp [Z, show q+1 ≠ 2 by omega]
      rw [hz]
      exact ⟨contDiffAt_const, fun j hj => by simp [hJ₁.le]⟩
  have he := finite_time_map_entry Qm V u I w
    (fun y => by
      have h := DriftPlaneMap.average_matrix_row_sum hg P Q y
      change (∑ x, Qm y x) = 1 at h
      rw [h]
      exact one_ne_zero)
    (hPSD.mono fun t ht => ⟨(folded_time_higher_multilinear hh hB T hT hN P t).1,
      (folded_time_higher_multilinear hh hB T hT hN P t).2, ht⟩)
  have he' : f =ᶠ[𝓝 u] fun t => Z t +
      (if q+1 = 2 then t * A₁ t else if q+1 = 4 then A₁ t else 0) +
      t ^ (3 - (q+1) / 2) * A₂ t := by
    filter_upwards [he] with t ht
    change driftFiniteMap Qm (V t) t (q+1) I w = _
    rcases hq with rfl | rfl | rfl <;> simpa [Z, S, Matrix.mul_assoc, A₁, A₂] using ht
  exact weighted_time_map_entry Q.dist I w hJ₁.le hu (by omega) he'
    hZ.1 h₁.1 h₂.1 hZ.2 h₁.2 h₂.2

end SigmaModel.DriftMapFold
