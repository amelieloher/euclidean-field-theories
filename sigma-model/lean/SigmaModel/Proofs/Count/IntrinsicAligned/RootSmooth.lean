module

public import SigmaModel.Proofs.Loc.Near.FoldedRoot
public import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import Mathlib.Analysis.InnerProductSpace.Calculus
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Smoothness of the short-branch kinetic energy with summable rows (L6944, L2664).
The root-map calculation generalizes Loc/Near/FoldedRoot.lean to a single summable row. -/

public section

namespace SigmaModel.CountIntrinsicAligned

open ContinuousLinearMap DriftFiniteSide

/-- The folded root acts by a continuous linear map on the finite ambient configuration. -/
theorem exists_rootMap_of_summable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (S : StepGeometry) (i : ℕ) (e : EdgeOf G)
    (hrow : Summable fun p : Site 0 0 × Fin 2 => |S.edge i p.1 e.2 p.2|) :
    ∃ L : (G → Amb n) →L[ℝ] Amb n, ∀ q : Config G n,
      L (Bg.ambientConfig q) =
        S.apply i (bondDiff (T.extend q)) (T.liftBond e) := by
  have hs : Summable (fun y : Site 0 0 => ∑ ν, |S.edge i y e.2 ν|) :=
    summable_sum fun ν _ => hrow.prod_symm.prod_factor ν
  have hb : Summable (fun y : Site 0 0 => ‖∑ ν, S.edge i y e.2 ν •
      LocNear.chordMap (n := n) T (e.1 + T.proj (toLattice y), ν)‖) := by
    refine (hs.mul_right 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ν _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (LocNear.norm_chordMap _ _) (abs_nonneg _)
  refine ⟨∑' y : Site 0 0, ∑ ν, S.edge i y e.2 ν •
    LocNear.chordMap T (e.1 + T.proj (toLattice y), ν), ?_⟩
  intro q
  unfold StepGeometry.apply
  change (apply ℝ (Amb n) (Bg.ambientConfig q)) (∑' y, _) = _
  rw [(apply ℝ (Amb n) (Bg.ambientConfig q)).map_tsum hb.of_norm]
  refine tsum_congr fun y => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp [LocNear.chordMap, LocNear.plane_chord, Periods.liftBond,
    LocSiteSums.toLattice_add, LocSiteSums.toLattice_toPlane, T.proj_lift,
    Bg.ambientConfig, Periods.diff]

/-- The short-branch energy is smooth in the angle fields under absolute row summability. -/
theorem bareEnergy_angles_smooth {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (S : StepGeometry) (i : ℕ)
    (hrow : ∀ μ, Summable fun p : Site 0 0 × Fin 2 => |S.edge i p.1 μ p.2|)
    {e v : Amb n} (h : IsFrame e v) :
    ContDiff ℝ 2 (fun θ : G → ℝ => bareEnergy T S i (fun x => tilt h (θ x))) := by
  let q (θ : G → ℝ) : G → Amb n := Bg.ambientConfig (fun x => tilt h (θ x))
  have hq : ContDiff ℝ 2 q := by
    apply contDiff_pi.mpr
    intro x
    change ContDiff ℝ 2 (fun θ : G → ℝ => Real.cos (θ x) • e + Real.sin (θ x) • v)
    fun_prop
  unfold bareEnergy
  apply ContDiff.sum
  intro f _
  obtain ⟨L, hL⟩ := exists_rootMap_of_summable (n := n) T S i f (hrow f.2)
  have he (θ : G → ℝ) :
      S.apply i (bondDiff (T.extend (fun x => tilt h (θ x)))) (T.liftBond f) = L (q θ) :=
    (hL _).symm
  simp_rw [he]
  have hd : ContDiff ℝ 2 (fun θ : G → ℝ => T.diff (fun x => tilt h (θ x)) f) :=
    (LocNear.chordMap T f).contDiff.comp hq
  have hds : ContDiff ℝ 2 (fun θ : G → ℝ => ‖T.diff (fun x => tilt h (θ x)) f‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hd
  have hrs : ContDiff ℝ 2 (fun θ : G → ℝ => ‖L (q θ)‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (L.contDiff.comp hq)
  exact ((contDiff_const.mul hds).add hrs).div_const 2

end SigmaModel.CountIntrinsicAligned
