module

public import SigmaModel.Proofs.Spin.Rough.Kinetic
import all SigmaModel.Proofs.Spin.Rough.Kinetic
public import SigmaModel.Proofs.Drift.FiniteSide.Alignment
public import SigmaModel.Proofs.Drift.TorusIntegrals.Energy
public import SigmaModel.Proofs.Loc.Score.Kinetic
import all SigmaModel.Proofs.Loc.Score.Kinetic

/-! The unmasked folded kinetic energy, with the root bound from the geometry (L3157–3162).
Adapts sigma-model's SigmaModel/Proofs/Spin/Rough/Kinetic.lean.
-/

public section

open Finset
open scoped Matrix

namespace SigmaModel.LocPin

open SpinRough ObsTorus ObsFold DriftTorus

private theorem root_rate_zero {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    {S : StepGeometry} (hv : S.IsValid φ L C) {i : ℕ} {κ : Lattice → ℝ}
    {rate B : ℝ} (hr : EdgeCoef.IsRoot (fun z μ ν => S.edge i (toPlane z) μ ν)
      κ S.c₀ rate B) :
    EdgeCoef.IsRoot (fun z μ ν => S.edge i (toPlane z) μ ν) κ S.c₀ 0 (2 * C) := by
  classical
  refine ⟨hr.symm, hr.form, hr.nonneg, ?_, hr.turn⟩
  intro A
  simp only [zero_mul, Real.exp_zero, one_mul, Pi.zero_apply, sub_zero]
  let e : Lattice ≃ Site 0 0 := SpinRough.planeEquiv.symm
  have he (z : Lattice) : e z = toPlane z := rfl
  change (∑ x ∈ A, (fun y : Site 0 0 => ∑ μ, ∑ ν, |S.edge i y μ ν|) (e x)) ≤ _
  rw [← sum_image (s := A) (g := (e : Lattice → Site 0 0))
    (f := fun y => ∑ μ, ∑ ν, |S.edge i y μ ν|) e.injective.injOn]
  rw [sum_comm (s := A.image e)]
  calc
    _ ≤ ∑ μ : Fin 2, C := by
      refine sum_le_sum fun μ _ => ?_
      refine (sum_le_sum fun y _ => ?_).trans (hv.bound i μ (A.image e))
      exact sum_le_sum fun ν _ => le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg (by positivity [hv.pos.2.2]) (by unfold siteDist; positivity)))
    _ = _ := by simp

theorem restored_energy_matrix {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) {S : StepGeometry} {i : ℕ} {κ : Lattice → ℝ} {rate B : ℝ}
    (hc₀ : 0 ≤ S.c₀) (hc : 0 ≤ rate)
    (hr : EdgeCoef.IsRoot (fun z μ ν => S.edge i (toPlane z) μ ν) κ S.c₀ rate B)
    (q : Config G n) :
    DriftFiniteSide.bareEnergy T S i q =
      kineticGram (foldKernel T.lift T.proj (convKer κ)) (spinGram q) := by
  classical
  let ε : EdgeCoef := fun z μ ν => S.edge i (toPlane z) μ ν
  let P := coarseSites T
  let A := rowKer T.step S.c₀ (P.edges.fold P.edges (edgeKer ε))
  have hg : kerMul (kerT A) A = foldKernel T.lift T.proj (convKer κ) :=
    folded_root_gram T hr hc hc₀
  let H := fun r => ∑ y, A r y • (q y : Amb n)
  have hquad : (∑ r, ‖H r‖ ^ 2) =
      ∑ x, ∑ y, foldKernel T.lift T.proj (convKer κ) x y * inner ℝ (q x : Amb n) (q y : Amb n) := by
    simp only [← hg, kerMul, kerT, tsum_fintype, H, ← real_inner_self_eq_norm_sq,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun z _ => by rw [real_inner_comm (q y : Amb n) (q x : Amb n)]; ring
  unfold kineticGram spinGram
  rw [← hquad, Fintype.sum_prod_type, sum_comm (s := (univ : Finset (Fin 2)))]
  have hH (r : RowOf G) : H r = if r.1 = 0 then √S.c₀ • T.diff q r.2
      else S.apply i (bondDiff (T.extend q)) (T.liftBond r.2) :=
    row_action (n := n) T (ε := ε) rfl hr hc q r
  unfold DriftFiniteSide.bareEnergy
  rw [sum_div]
  refine sum_congr rfl fun e _ => ?_
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, hH, ite_true, ite_eq_right hne, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc₀]

theorem short_energy_matrix {G : Type} [AddCommGroup G] [Fintype G] {n L : ℕ} [NeZero L]
    (T : Periods G) {S : StepGeometry} {φ : ℝ → ℝ} {C : ℝ} (hv : S.IsValid φ L C)
    {i : ℕ} {κ : Lattice → ℝ} {rate B u : ℝ}
    (hr : EdgeCoef.IsRoot (fun z μ ν => S.edge i (toPlane z) μ ν) κ S.c₀ rate B)
    (hu : 0 ≤ u) (q : Config G n) (hq : ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ u) :
    T.energy S i u q = kineticGram (foldKernel T.lift T.proj (convKer κ)) (spinGram q) := by
  rw [DriftFiniteSide.energy_eq_bareEnergy T S i hu hv.pos.2.2 q hq]
  exact restored_energy_matrix T (by linarith [hv.pos.1, hv.pos.2.1]) le_rfl
    (root_rate_zero hv hr) q

theorem bare_kinetic_matrix {G : Type} [AddCommGroup G] [Fintype G] {n L : ℕ} [NeZero L]
    (T : Periods G) {S : StepGeometry} {φ : ℝ → ℝ} {C : ℝ} (hv : S.IsValid φ L C)
    (hc : S.c₀ ≤ 1) {κ : Lattice → ℝ} {rate B : ℝ}
    (hr : EdgeCoef.IsRoot (fun z μ ν => S.edge 0 (toPlane z) μ ν) κ S.c₀ rate B)
    (b : ℝ) (q : Config G n) :
    periodEnergy T.proj b q = b *
      kineticGram (foldKernel T.lift T.proj (convKer κ)) (spinGram q) := by
  rw [← restored_energy_matrix T (by linarith [hv.pos.1, hv.pos.2.1]) le_rfl
    (root_rate_zero hv hr)]
  unfold DriftFiniteSide.bareEnergy periodEnergy
  rw [mul_sum, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  rw [LocScore.base_edgeKernel_apply hv]
  have he : bondDiff (T.extend q) (T.liftBond (x,j)) = T.diff q (x,j) := by
    rw [DriftFiniteSide.extended_bondDiff]
    simp [Periods.liftBond, Periods.proj_lift, LocSiteSums.toLattice_toPlane]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (sub_nonneg.mpr hc), Periods.diff, Periods.tip, Periods.step]
  have hstep : Bg.latticeStep j = unitStep j := by fin_cases j <;> rfl
  rw [hstep, norm_sub_rev]
  ring

end SigmaModel.LocPin
