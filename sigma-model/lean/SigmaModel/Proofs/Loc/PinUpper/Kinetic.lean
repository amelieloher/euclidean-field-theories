module

public import SigmaModel.Proofs.Spin.Rough.Kinetic
public import SigmaModel.Proofs.Loc.Rough.Energy
public import SigmaModel.Statements.Loc.PinnedPressure
import all SigmaModel.Proofs.Spin.Rough.Kinetic
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Drift.FiniteSide.Alignment

/-! Rectangular kinetic identity and path estimate for LocPinUpper (L3157–L3166).
The folded row calculation is adapted from this repository's Spin/Rough/Kinetic.lean. -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.LocPinUpperAux

open ObsTorus ObsFold SpinRough LocSiteSums

theorem root_zero_rate {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    {K : StepGeometry} (hv : K.IsValid φ L C) {i : ℕ} {κ : Lattice → ℝ}
    {rate B : ℝ} (hr : EdgeCoef.IsRoot (fun z μ ν => K.edge i (toPlane z) μ ν)
      κ K.c₀ rate B) :
    EdgeCoef.IsRoot (fun z μ ν => K.edge i (toPlane z) μ ν) κ K.c₀ 0 (2 * C) := by
  refine ⟨hr.symm, hr.form, hr.nonneg, ?_, hr.turn⟩
  intro S
  classical
  simp only [zero_mul, Real.exp_zero, one_mul, Pi.zero_apply, sub_zero]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _μ : Fin 2, C := by
      refine Finset.sum_le_sum fun μ _ => ?_
      calc
        _ ≤ ∑ z ∈ S, ∑ ν, |K.edge i (toPlane z) μ ν| *
            Real.exp (2 / K.rStar * siteDist (toPlane z) 0) := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun ν _ => ?_
          have hR := hv.pos.2.2
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
        _ ≤ C := by
          have h := hv.bound i μ (S.image toPlane)
          rwa [Finset.sum_image (fun a _ b _ h => by
            simpa only [toLattice_toPlane] using congrArg toLattice h)] at h
    _ = _ := by simp

theorem folded_kinetic {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    {K : StepGeometry} {i : ℕ} {κ : Lattice → ℝ} {B : ℝ} (hc₀ : 0 ≤ K.c₀)
    (hr : EdgeCoef.IsRoot (fun z μ ν => K.edge i (toPlane z) μ ν) κ K.c₀ 0 B) :
    let M : Matrix G G ℝ := foldKernel T.lift T.proj (convKer κ)
    M.PosSemidef ∧ (∀ x, ∑ y, M x y = 0) ∧
    ∀ {n : ℕ} (q : Config G n),
      restoredKinetic T K i q = (∑ x, ∑ y, M x y * inner ℝ (q x : Amb n) (q y : Amb n)) / 2 := by
  classical
  intro M
  let ε : EdgeCoef := fun z μ ν => K.edge i (toPlane z) μ ν
  let P := coarseSites T
  let A : Matrix (RowOf G) G ℝ := rowKer T.step K.c₀ (P.edges.fold P.edges (edgeKer ε))
  have hg : Aᵀ * A = M := by
    have h := folded_root_gram T hr le_rfl hc₀
    funext x y
    have h' := congrFun (congrFun h x) y
    change (∑ r, A r x * A r y) = M x y
    simpa only [A, P, ε, M, kerMul, kerT, tsum_fintype] using h'
  have hpsd : M.PosSemidef := by
    rw [← hg]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hgrad (e : EdgeOf G) : ∑ y, gradKer T.step e y = 0 := by
    simp [gradKer, Finset.sum_sub_distrib]
  have hrow (r : RowOf G) : ∑ y, A r y = 0 := by
    unfold A rowKer
    split
    · rw [← Finset.mul_sum, hgrad, mul_zero]
    · simp only [kerMul, tsum_fintype]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hgrad, mul_zero, Finset.sum_const_zero]
  refine ⟨hpsd, ?_, ?_⟩
  · intro x
    rw [← hg]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  · intro n q
    let H := fun r => ∑ y, A r y • (q y : Amb n)
    have hquad : (∑ r, ‖H r‖ ^ 2) =
        ∑ x, ∑ y, M x y * inner ℝ (q x : Amb n) (q y : Amb n) := by
      simp only [← hg, Matrix.mul_apply, Matrix.transpose_apply, H,
        ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_comm (q y : Amb n)]
      ring
    have hH (r : RowOf G) : H r = if r.1 = 0 then √K.c₀ • T.diff q r.2
        else K.apply i (bondDiff (T.extend q)) (T.liftBond r.2) :=
      row_action T (ε := ε) rfl hr le_rfl q r
    rw [← hquad, Fintype.sum_prod_type, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))),
      Finset.sum_div]
    unfold restoredKinetic
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, hH, ite_true, ite_eq_right hne, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc₀]

theorem bare_restored {G : Type} [AddCommGroup G] [Fintype G] {n L : ℕ} [NeZero L]
    (T : Periods G) {K : StepGeometry} {φ : ℝ → ℝ} {C : ℝ}
    (hv : K.IsValid φ L C) (hc₀ : K.c₀ ≤ 1) (b : ℝ) (q : Config G n) :
    periodEnergy T.proj b q = b * restoredKinetic T K 0 q := by
  classical
  have ha (e : Bond 0) :
      K.apply 0 (bondDiff (T.extend q)) e = √(1 - K.c₀) • bondDiff (T.extend q) e := by
    unfold StepGeometry.apply
    simp only [hv.base]
    rw [tsum_eq_single 0]
    · simp [ite_smul, add_zero]
    · intro y hy
      simp [hy]
  rw [LocRough.bare_energy_eq, restoredKinetic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ha, DriftFiniteSide.extended_bondDiff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (sub_nonneg.mpr hc₀)]
  have he : (T.proj (toLattice (T.liftBond e).1), (T.liftBond e).2) = e := by
    simp [Periods.liftBond, toLattice_toPlane, T.proj_lift]
  rw [he]
  ring

theorem short_restored {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepGeometry) (i : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hR : 0 < K.rStar) (q : Config G n) (hq : ∀ e, ‖T.diff q e‖ ≤ u) :
    T.energy K i u q = restoredKinetic T K i q := by
  unfold Periods.energy restoredKinetic
  refine Finset.sum_congr rfl fun e _ => ?_
  have hm : T.mask K.rStar u q e = 1 := by
    unfold Periods.mask
    apply ite_eq_left
    intro f
    rw [DriftFiniteSide.extended_bondDiff]
    exact (hq _).trans (le_mul_of_one_le_right hu (Real.one_le_exp (div_nonneg
      (by unfold bondDist; positivity) hR.le)))
  rw [surrogate, ite_eq_left (hq e), hm, one_mul]
  ring

open Bg Bg.PathGeometry in
theorem rectangle_chord {t w n : ℕ} [NeZero t] [NeZero w]
    (q : Config (Site t w) n) {r : ℝ} (hr : 0 ≤ r)
    (hq : ∀ e : EdgeOf (Site t w), ‖(Periods.square t w).diff q e‖ ≤ r)
    (x y : Site t w) : ‖(q x : Amb n) - q y‖ ≤ (t + w : ℝ) * r := by
  let T := Periods.square t w
  let l := (coordinatePath (centeredSite (y - x))).length
  let f : Site t w → Amb n := fun z => q z
  have hlen : l = siteDist x y := path_length x y
  have hsize : l ≤ t + w := by
    rw [hlen, siteDist]
    have h1 := ZMod.natAbs_valMinAbs_le (x.1 - y.1)
    have h2 := ZMod.natAbs_valMinAbs_le (x.2 - y.2)
    omega
  calc
    ‖(q x : Amb n) - q y‖ = ‖∑ j : Fin l, pathIncrement f x y j‖ := by
      rw [sum_pathIncrement, norm_sub_rev]
    _ ≤ ∑ j : Fin l, ‖pathIncrement f x y j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin l, r := by
      refine Finset.sum_le_sum fun j _ => ?_
      let e := pathBond x y j
      have hed : f (e.1 + step t w e.2) - f e.1 = T.diff q e := by
        have hs (i : Fin 2) : T.step i = step t w i := by
          fin_cases i <;> simp [T, Periods.step, Periods.square, unitStep, step]
        simp [f, Periods.diff, Periods.tip, hs]
      change ‖(if _ then f (e.1 + step t w e.2) - f e.1 else
        -(f (e.1 + step t w e.2) - f e.1))‖ ≤ _
      rw [hed]
      split <;> simpa only [norm_neg] using hq e
    _ = (l : ℝ) * r := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hr

end SigmaModel.LocPinUpperAux
