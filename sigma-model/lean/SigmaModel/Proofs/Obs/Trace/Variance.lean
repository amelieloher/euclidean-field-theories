module

public import SigmaModel.Proofs.Obs.Trace.Sums
public import SigmaModel.Statements.Obs.Trace
import SigmaModel.Proofs.Obs.Trace.Rows
import SigmaModel.Proofs.Obs.Grid.GridInstances
import SigmaModel.Proofs.Obs.Covariance.Covariance
import SigmaModel.Proofs.Obs.Covariance.Prediction
import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
import SigmaModel.Proofs.Lift.BandFine.Plane

/-! TraceVariance, accumulation of the independent error variances (L879-L885, L899-L924).
The centred finite covariance square telescopes at final side one. The absolute row bounds
and exponential image estimates control the difference from the plane and every compatible torus.
-/

public section

namespace SigmaModel
open ObsTrace ObsTorus

namespace ObsTrace.TraceTower

variable (D : TraceTower)

theorem accumulated_bulk (B : ℝ) (hB : 0 ≤ B)
    (hdiag : ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ κ : Lattice → ℝ, IsForm D.F κ → ∀ x : Site s s,
        |greenMatrix s κ x x - Real.log s / (2 * Real.pi)| ≤ B)
    (k m : ℕ) [NeZero D.L] (x : Lattice) :
    |∑ h ∈ Finset.range m, predVar D.grid D.C k h x -
        m * Real.log D.L / (2 * Real.pi)| ≤ D.imageBudget + (D.centerBudget + B) := by
  let T := Periods.square (D.L ^ m * 1) (D.L ^ m * 1)
  let V := ∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h T (T.proj x)
  let U := ∑ h ∈ Finset.range m, predVar D.grid D.C k h x
  let a := m * Real.log D.L / (2 * Real.pi)
  have hi : |V - U| ≤ D.imageBudget := D.image_total k m 1 x
  have hv : |V - a| ≤ D.centerBudget + B := D.terminal_variance B hB hdiag k m (T.proj x)
  change |U - a| ≤ _
  calc
    _ ≤ |U - V| + |V - a| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm U V]; exact add_le_add hi hv

theorem accumulated_torus (B : ℝ) (hB : 0 ≤ B)
    (hdiag : ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ κ : Lattice → ℝ, IsForm D.F κ → ∀ x : Site s s,
        |greenMatrix s κ x x - Real.log s / (2 * Real.pi)| ≤ B)
    (k m w : ℕ) [NeZero D.L] [NeZero w] (x : Site (D.L ^ m * w) (D.L ^ m * w)) :
    |∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h
      (Periods.square (D.L ^ m * w) (D.L ^ m * w)) x -
      m * Real.log D.L / (2 * Real.pi)| ≤ 2 * D.imageBudget + D.centerBudget + B := by
  let T := Periods.square (D.L ^ m * w) (D.L ^ m * w)
  let V := ∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h T x
  let U := ∑ h ∈ Finset.range m, predVar D.grid D.C k h (T.lift x)
  let a := m * Real.log D.L / (2 * Real.pi)
  have hi := D.image_total k m w (T.lift x)
  change |∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h T (T.proj (T.lift x)) - U| ≤
    D.imageBudget at hi
  rw [T.proj_lift] at hi
  have hu : |U - a| ≤ D.imageBudget + (D.centerBudget + B) :=
    D.accumulated_bulk B hB hdiag k m (T.lift x)
  change |V - a| ≤ _
  exact (abs_sub_le V U a).trans (by linarith only [hi,hu])

end ObsTrace.TraceTower

theorem TraceVariance.proof : TraceVariance.Stmt := by
  intro φ hφ F
  obtain ⟨A,N₀,hgrid⟩ := GridInstances.proof φ hφ
  obtain ⟨aR,B,N₁,haR,hB,_,hrows⟩ := TraceRows.proof A F
  obtain ⟨aP,BP,N₂,_,_,hpred⟩ := Prediction.proof A F
  obtain ⟨G,hG,hdiag⟩ := green_diagonal_bound F
  refine ⟨max 4 (max N₀ (max N₁ N₂)), ?_⟩
  intro L hL
  have hLarge : 4 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : N₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL₁ : N₁ ≤ L := (le_max_left _ _).trans
    ((le_max_right N₀ (max N₁ N₂)).trans ((le_max_right _ _).trans hL))
  have hL₂ : N₂ ≤ L := (le_max_right _ _).trans
    ((le_max_right N₀ (max N₁ N₂)).trans ((le_max_right _ _).trans hL))
  have hg := (hgrid L hL₀).1
  obtain ⟨aC,M,haC,hM,hcov⟩ := Covariance.proof A F L
  let a := min aR aC
  have ha : 0 < a := lt_min haR haC
  let I := B * M * B * DriftHighPrediction.latticeExpSum (a / 2) /
    (1 - Real.exp (-(a / 2)))
  let E := 3 * B * M * B / (1 - ((L : ℝ) ^ 2)⁻¹)
  refine ⟨2 * I + E + G, ?_⟩
  intro κ C hf ht k m
  have hCov (i : ℕ) : KernelLe (fun x y => euclNorm (x - y)) a (C i) M M ∧
      (∀ x y, C i x y = C i y x) := by
    obtain ⟨_,C',hC',hu,hDecay,hSym,_⟩ :=
      hcov (ordinaryGrid φ L) hg rfl (κ i) (hf i)
    have he := hu (C i) (ht.cov i)
    rw [← he] at hDecay hSym
    exact ⟨FormalContraction.kernel_rate_mono hDecay (min_le_right _ _)
      (fun _ _ => euclNorm_nonneg _), hSym⟩
  let D : TraceTower :=
    { φ := φ, L := L, large := hLarge, A := A, F := F, κ := κ, C := C
      regular := hg, form := hf, tower := ht
      a := a, B := B, M := M, rate_pos := ha, row_pos := hB, cov_pos := hM
      rows := fun k h x => LiftBandFine.star_rate
        (hrows (fun _ => ordinaryGrid φ L) κ C (fun i => ⟨hg,hL₁,hf i⟩) ht k h x)
        (min_le_left _ _)
      mass := fun i => (hpred (ordinaryGrid φ L) hg hL₂ (κ i) (C i) (hf i) (ht.cov i)).2.1
      cov := fun i => (hCov i).1
      symmetric := fun i => (hCov i).2 }
  have : NeZero D.L := ⟨D.side_pos.ne'⟩
  have hI : 0 ≤ I := D.imageBudget_nonneg
  constructor
  · intro x
    have h := D.accumulated_bulk G hG hdiag k m x
    change |∑ h ∈ Finset.range m, predVar (fun _ => ordinaryGrid φ L) C k h x -
      m * Real.log L / (2 * Real.pi)| ≤ I + (E + G) at h
    exact h.trans (by linarith)
  · intro w hw x
    have : NeZero w := ⟨hw.ne'⟩
    exact D.accumulated_torus G hG hdiag k m w x

end SigmaModel
