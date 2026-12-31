module

public import SigmaModel.Proofs.Drift.TorusMatch.CutSample
import all SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields
import SigmaModel.Proofs.Step.LowExpansion.FieldTaylor
import SigmaModel.Proofs.Step.FormalContraction.Jets

/-!
# The finite kinetic energy is realized by its formal chart Taylor series,
L2221 and L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LowExpansionAux ObsTorus ObsTorus.PeriodQuotient FormalContraction
open LowExpansionAux.FormalInput

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

noncomputable def pathEnergy {n : ℕ} (I : FormalInput X Y) (φ : Leg X Y → Amb n)
    (y : Y) (g : ℝ) : ℝ :=
  (1/2 : ℝ) * ∑' r, I.bondWeight y r * inner ℝ (pathDual I φ r g) (pathDual I φ r g)

/-- A finite-stencil output row energy realizes each formal coefficient. -/
theorem path_energy_taylor_of_stencils {n : ℕ}
    (I : FormalInput X Y) (φ : Leg X Y → Amb n)
    (hS : FiniteFieldStencils I) (hB : FiniteKernelRows I.bondWeight)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (.out y)) = 0) (y : Y) :
    TaylorRealization φ 7 (pathEnergy I φ y) (I.energyAt y) := by
  have h r := pathDual_taylor I φ hS he ht r
  have hE := TaylorRealization.kernel_tsum (I.bondWeight y) (hB y) _ _
    (fun r => (h r).dot (h r) he ht)
  exact hE.smul (1/2)

/-- The finite output row energy realizes each formal coefficient. -/
theorem path_energy_taylor [Fintype X] [Fintype Y] {n : ℕ}
    (I : FormalInput X Y) (φ : Leg X Y → Amb n)
    (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (.out y)) = 0) (y : Y) :
    TaylorRealization φ 7 (pathEnergy I φ y) (I.energyAt y) :=
  path_energy_taylor_of_stencils I φ (finite_field_stencils I)
    (fun _ => Set.toFinite _) he ht y

/-- Kinetic energy folds without a short-range restriction, since it is
a sum of squared linear rows. -/
theorem path_energy_fold {Γ : Type} [AddGroup Γ] [Fintype X] [Fintype Y]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y}
    (h : InputFoldData P Q I J) (hO : OriginFoldData P Q I J)
    {n : ℕ} (φ : Leg X Y → Amb n) (y : Lattice) (g : ℝ) :
    pathEnergy J φ (Q.proj y) g = pathEnergy I (pullLegs P Q φ) y g := by
  unfold pathEnergy
  rw [hO.bond y]
  congr 1
  apply tsum_congr
  intro r
  rw [dual_fold h φ g r]

/-- The anchored energies sum to the quadratic form of the coarse rows. -/
theorem sum_path_energy [Fintype Y] {n : ℕ} (I : FormalInput X Y)
    (φ : Leg X Y → Amb n) (g : ℝ) :
    ∑ y, pathEnergy I φ y g =
      (∑ x, ∑ z, kerMul (kerT I.rows') I.rows' x z *
        inner ℝ (pathOut φ x g) (pathOut φ z g))/2 := by
  unfold pathEnergy
  rw [← Finset.mul_sum]
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  have h (r : RowOf Y) : ∑ y, I.bondWeight y r = 1 := by
    unfold FormalInput.bondWeight coarseEndWeight
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    norm_num
  simp_rw [← Finset.sum_mul,h,one_mul]
  unfold pathDual pathApply
  simp only [tsum_fintype,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  unfold kerMul kerT
  simp only [tsum_fintype,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (RowOf Y)))]
  have h' (x : Y) :
      ∑ r : RowOf Y, ∑ z : Y, I.rows' r x * (I.rows' r z *
        inner ℝ (pathOut φ x g) (pathOut φ z g)) =
      ∑ z : Y, ∑ r : RowOf Y, I.rows' r x * I.rows' r z *
        inner ℝ (pathOut φ x g) (pathOut φ z g) := by
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have h'' (x : Y) :
      ∑ r : RowOf Y, ∑ z : Y, I.rows' r x * (I.rows' r z *
        inner ℝ (pathOut φ z g) (pathOut φ x g)) =
      ∑ z : Y, ∑ r : RowOf Y, I.rows' r x * I.rows' r z *
        inner ℝ (pathOut φ x g) (pathOut φ z g) := by
    rw [← h' x]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => by
      rw [real_inner_comm (pathOut φ x g) (pathOut φ z g)]
  simp_rw [h'']
  ring

end SigmaModel.DriftTorusMatch
