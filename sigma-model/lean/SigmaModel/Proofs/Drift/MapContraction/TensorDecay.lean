module

public import SigmaModel.Proofs.Drift.MapContraction.Initial
public import SigmaModel.Proofs.Drift.MapContraction.Iteration

/-!
# DriftMapContraction, L2375–L2422

The six coefficient bounds and their consecutive differences follow from the
one-step triangular recurrence and the common microscopic jet.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapContraction

private structure Trajectory {d : ℕ} (φ : ℝ → ℝ) (F : FormClass) (h : ℝ)
    (L : ℕ) [NeZero L] where
  κ : ℕ → Lattice → ℝ
  C₀ : ℕ → Lattice → Lattice → ℝ
  a : ℕ → PolyCoef
  T : ℕ → DriftSeries d Lattice
  M : ℕ → ℝ → DriftTensors d Lattice
  α : ℕ → ℝ
  ζ : ℕ → ℝ
  initialForm : κ 0 = laplaceForm
  initialPoly : a 0 = 0
  form : ∀ i, IsForm F (κ i)
  free : IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀
  traj : IsDriftMapTrajectory φ L κ a T M α ζ
  localJet : ∀ i, IsDriftJetLocal h (T i)

private theorem part_bounds {d : ℕ} (hd : 0 < d) {φ : ℝ → ℝ} {F : FormClass}
    {h : ℝ} (hh : 0 < h) {L : ℕ} [NeZero L]
    (hStep : ∀ U : ℝ, 0 < U → ∃ A : ℝ, 0 < A ∧
      ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
        (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
        (∀ i, IsForm F (κ i)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
        IsDriftMapTrajectory φ L κ a T M α ζ → (∀ i, IsDriftJetLocal h (T i)) →
        ∀ (i : ℕ) (j : Fin 6),
          let N := fun i k => driftJetPartDistance h (T i) ⟨0, 0, 0⟩ k
          let δ := fun i k => driftJetPartDistance h (T (i + 1)) (T i) k
          (∀ k < j, N i k ≤ ENNReal.ofReal U ∧ N (i + 1) k ≤ ENNReal.ofReal U) →
          N (i + 1) j ≤ ENNReal.ofReal (1 / 4) * N i j + ENNReal.ofReal A ∧
            (N i j ≤ ENNReal.ofReal U →
              δ (i + 1) j ≤ ENNReal.ofReal (1 / 4) * δ i j +
                ENNReal.ofReal A * ∑ k ∈ Finset.univ.filter (· < j), δ i k)) :
    ∃ U D : ℝ, 0 < U ∧ 0 < D ∧
      ∀ (x : Trajectory (d := d) φ F h L) i j,
        driftJetPartDistance h (x.T i) ⟨0, 0, 0⟩ j ≤ ENNReal.ofReal U ∧
        driftJetPartDistance h (x.T (i + 1)) (x.T i) j ≤ ENNReal.ofReal (D * (1 / 2) ^ i) := by
  let X := Trajectory (d := d) φ F h L
  let N (x : X) (i : ℕ) (j : Fin 6) := driftJetPartDistance h (x.T i) ⟨0, 0, 0⟩ j
  let δ (x : X) (i : ℕ) (j : Fin 6) := driftJetPartDistance h (x.T (i + 1)) (x.T i) j
  obtain ⟨B, hB, hInit⟩ := initial_bound d hd h hh
  have hN₀ (x : X) (j : Fin 6) : N x 0 j ≤ ENNReal.ofReal B := by
    apply hInit (x.T 0) (x.localJet 0) _ j
    simpa only [x.initialForm, x.initialPoly] using (x.traj 0).1
  obtain ⟨U, hU, hN⟩ := uniform_parts N B hB hN₀ (fun U hU => by
    obtain ⟨A, hA, h⟩ := hStep U hU
    exact ⟨A, hA, fun x i j hPrev =>
      (h x.κ x.C₀ x.a x.T x.M x.α x.ζ x.form x.free x.traj x.localJet i j hPrev).1⟩)
  obtain ⟨A, hA, hs⟩ := hStep U hU
  have hδ₀ (x : X) (j : Fin 6) : δ x 0 j ≤ ENNReal.ofReal (2 * U) := by
    refine (jetPart_sub_le (x.localJet 1) (x.localJet 0) j).trans ?_
    rw [two_mul, ENNReal.ofReal_add hU.le hU.le]
    exact add_le_add (hN x 1 j) (hN x 0 j)
  obtain ⟨D, hD, hδ⟩ := geometric_parts δ (2 * U) A (by positivity) hA.le hδ₀
    (fun x i j =>
      (hs x.κ x.C₀ x.a x.T x.M x.α x.ζ x.form x.free x.traj x.localJet i j
        (fun k _ => ⟨hN x i k, hN x (i + 1) k⟩)).2 (hN x i j))
  exact ⟨U, D, hU, hD, fun x i j => ⟨hN x i j, hδ x i j⟩⟩

private theorem sum_parts_le {d : ℕ} {h : ℝ} {T U : DriftSeries d Lattice} {B : ℝ}
    (hB : 0 ≤ B) (hAll : ∀ j, driftJetPartDistance h T U j ≤ ENNReal.ofReal B) :
    driftSeriesNorm h T U ≤ ENNReal.ofReal (6 * B) := by
  rw [← sum_jetPartDistance, ENNReal.ofReal_mul' hB]
  calc
    _ ≤ ∑ _ : Fin 6, ENNReal.ofReal B := Finset.sum_le_sum fun j _ => hAll j
    _ = _ := by simp [nsmul_eq_mul]

theorem tensor_bounds (hOne : DriftMapOneStepBounds.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
        ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
          ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
            (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
            (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
            κ 0 = laplaceForm → a 0 = 0 →
            (∀ i, IsForm F (κ i)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
            IsDriftMapTrajectory φ L κ a T M α ζ → (∀ i, IsDriftJetLocal h (T i)) →
            ∀ i, driftSeriesNorm h (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧
              driftSeriesNorm h (T (i + 1)) (T i) ≤ ENNReal.ofReal (D * (1 / 2) ^ i) := by
  obtain ⟨h₀, hh₀, hs⟩ := hOne d hd φ hφ F
  refine ⟨h₀, hh₀, fun h hh hsmall => ?_⟩
  obtain ⟨L₀, hs⟩ := hs h hh hsmall
  refine ⟨L₀, fun L _ hL hdy => ?_⟩
  obtain ⟨U, D, hU, hD, hParts⟩ := part_bounds (by omega : 0 < d) hh (hs L hL hdy)
  refine ⟨6 * U, 6 * D, by positivity, by positivity,
    fun κ C₀ a T M α ζ hκ ha hF hFree hTraj hLocal i => ?_⟩
  let x : Trajectory (d := d) φ F h L :=
    ⟨κ, C₀, a, T, M, α, ζ, hκ, ha, hF, hFree, hTraj, hLocal⟩
  refine ⟨sum_parts_le hU.le (fun j => (hParts x i j).1), ?_⟩
  rw [mul_assoc]
  exact sum_parts_le (by positivity) (fun j => (hParts x i j).2)

end SigmaModel.DriftMapContraction
