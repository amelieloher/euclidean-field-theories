module

public import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Drift.MapFolding.Winding
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Limit identification for the exact Schur fold

L2296–L2302 and L2435. On the plane the zero-time quadratic entry is the
Schur convolution. Its one-lift fold equals the finite quadratic entry.
-/

public section

open scoped Matrix Topology
open Filter

namespace SigmaModel.DriftMapFold

theorem tendsto_fold_conv {κ : Lattice → ℝ} (hs : Summable fun z => |κ z|)
    (x y : Lattice) :
    Tendsto (fun s : ℕ =>
      let P := Periods.square (s + 3) (s + 3)
      foldKernel P.lift P.proj (convKer κ) (P.proj x) (P.proj y)) atTop
      (𝓝 (κ (y - x))) := by
  classical
  let δ (z : Lattice) (_ : Unit) := z - (y - x)
  have he :
      (∑' z, @ite ℝ (∀ j, δ z j = 0) (Classical.propDecidable _) (κ z) 0) = κ (y - x) := by
    rw [tsum_eq_single (y - x)]
    · simp [δ]
    · intro z hz
      exact ite_eq_right (fun h => hz (sub_eq_zero.mp (h ())))
  rw [← he]
  refine (tendsto_cycle_closure δ hs).congr' ?_
  filter_upwards with s
  let P := Periods.square (s + 3) (s + 3)
  change (∑' z, @ite ℝ (∀ j, P.proj (δ z j) = 0) (Classical.propDecidable _) (κ z) 0) =
    foldKernel P.lift P.proj (convKer κ) (P.proj x) (P.proj y)
  rw [LiftChartBounds.fold_conv_displacement, ← map_sub]
  let S : Set Lattice := {z | P.proj z = P.proj (y - x)}
  change _ = ∑' z : S, κ z
  rw [tsum_subtype S κ]
  refine tsum_congr fun z => ?_
  have h : (∀ j, P.proj (δ z j) = 0) ↔ z ∈ S := by
    simp only [δ, S, Set.mem_ofPred_eq, map_sub, sub_eq_zero]
    exact ⟨fun h => h (), fun h _ => h⟩
  by_cases hz : z ∈ S
  · rw [ite_eq_left (h.mpr hz), Set.indicator_of_mem hz]
  · rw [ite_eq_right (mt h.mp hz), Set.indicator_of_notMem hz]

theorem square_zero_time_schur {d L s : ℕ} [NeZero L] [NeZero s] {φ : ℝ → ℝ}
    {A : ℕ → ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : Summable (fun x => |κ x|))
    (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hEven : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x)
    (T : DriftTensors d Lattice) (hT : T.K = convKer κ)
    (I : Fin 2 → Site s s) (w : Fin 2 → Amb d) :
    let P := Periods.square s s
    driftSquareMap φ L s T 0 2 I w =
      foldKernel P.lift P.proj (convKer ((ordinaryGrid φ L).nextForm C)) (I 0) (I 1) *
        inner ℝ (w 0) (w 1) := by
  intro P
  let U := Periods.square (L * s) (L * s)
  let g := ordinaryGrid φ L
  let Q := driftAverageMatrix g U P
  let CF : Matrix (Site (L * s) (L * s)) (Site (L * s) (L * s)) ℝ :=
    foldKernel U.lift U.proj C
  obtain ⟨hCF, _, hS⟩ := fold_summable_step hg hκ hC U P (ObsFold.square_coarse φ L s)
  have hK : Matrix.of (T.fold U).K = Matrix.of (foldKernel U.lift U.proj (convKer κ)) := by
    simp [DriftTensors.fold, hT]
  have hC' : (Matrix.of (T.fold U).K + Qᵀ * Q)⁻¹ = CF := by
    rw [hK]
    exact hCF.symm
  change driftFiniteMap Q (T.fold U) 0 2 I w = _
  have he (x y : Site s s) : (1 - Q * CF * Qᵀ : Matrix (Site s s) (Site s s) ℝ) x y =
      (1 - Q * CF * Qᵀ : Matrix (Site s s) (Site s s) ℝ) y x := by
    change (1 - Q * CF * Qᵀ : Matrix (Site s s) (Site s s) ℝ) =
      foldKernel P.lift P.proj (convKer (g.nextForm C)) at hS
    rw [hS]
    exact LiftChartBounds.fold_conv_symmetric P hEven x y
  rw [zero_time_scalar_entry Q _ (by dsimp only; rw [hC']; exact he), hC']
  change (1 - Q * CF * Qᵀ : Matrix (Site s s) (Site s s) ℝ) _ _ * _ = _
  rw [hS]

theorem plane_zero_time_schur {d L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {A : ℕ → ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hd : 0 < d)
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : Summable (fun x => |κ x|))
    (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hEven : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x)
    (hNext : Summable fun x => |(ordinaryGrid φ L).nextForm C x|)
    (T M : DriftTensors d Lattice) (hT : T.K = convKer κ)
    (hM : IsDriftPlaneMap φ L T 0 M) :
    M.K = convKer ((ordinaryGrid φ L).nextForm C) := by
  funext x y
  let I : Fin 2 → Lattice := ![x, y]
  let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hnorm : ‖e‖ = 1 := by simp [e]
  have he : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have h := hM 2 (Or.inl rfl) I (fun _ => e)
  simp_rw [square_zero_time_schur hg hκ hC hEven T hT, he, mul_one] at h
  have h' := tendsto_fold_conv hNext x y
  have hu := tendsto_nhds_unique h h'
  change M.K (I 0) (I 1) * inner ℝ e e = _ at hu
  rw [he, mul_one] at hu
  exact hu

end SigmaModel.DriftMapFold
