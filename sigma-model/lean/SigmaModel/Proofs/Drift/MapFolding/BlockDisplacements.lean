module

public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Coarse displacements of folded kernels for `DriftMapFolding`

L2343 and L2435. At a fixed fine block offset, a site lift is indexed by
a lift of its coarse block alone.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

variable {g : StepGrid}

open ObsEnergy in
theorem project_block_site {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {P : Periods X} {Q : Periods Y} (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (a : Lattice) (k : g.block) :
    P.proj (g.mat *ᵥ a + k) = blockSiteEquiv hg hPQ (Q.proj a, k) := by
  rw [blockSiteEquiv_apply]
  have hz : Q.proj (a - Q.lift (Q.proj a)) = 0 := by simp [map_sub, Q.proj_lift]
  have hp := (hPQ _).mpr ⟨_, hz, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
  simp only [Periods.siteOf, map_add, hp]

private theorem plane_coarse (g : StepGrid) : Periods.plane.IsCoarse g Periods.plane := by
  intro x
  change x = 0 ↔ ∃ y, y = 0 ∧ x = g.mat *ᵥ y
  simp

open ObsEnergy in
private noncomputable def blockFiberEquiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {P : Periods X} {Q : Periods Y} (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (y : Y) (k : g.block) :
    {a : Lattice // Q.proj a = y} ≃
      {x : Lattice // P.proj x = blockSiteEquiv hg hPQ (y, k)} := by
  let e := blockSiteEquiv hg (plane_coarse g)
  have he (p : Lattice × g.block) : e p = g.mat *ᵥ p.1 + p.2 := by
    rw [blockSiteEquiv_apply]
    rfl
  have hcoords (p : Lattice × g.block) :
      P.proj (e p) = blockSiteEquiv hg hPQ (y, k) ↔ Q.proj p.1 = y ∧ p.2 = k := by
    rw [he, project_block_site hg hPQ]
    rw [(blockSiteEquiv hg hPQ).injective.eq_iff]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
  refine
    { toFun := fun a => ⟨e (a.1, k), (hcoords _).mpr ⟨a.2, rfl⟩⟩
      invFun := fun x => ⟨(e.symm x.1).1, (hcoords _).mp (by simpa using x.2) |>.1⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun x => ?_ }
  apply Subtype.ext
  change e ((e.symm x.1).1, k) = x.1
  have hk := ((hcoords (e.symm x.1)).mp (by simpa using x.2)).2
  have hp : ((e.symm x.1).1, k) = e.symm x.1 := Prod.ext rfl hk.symm
  rw [hp, e.apply_symm_apply]

open ObsEnergy in
private theorem lift_of_block_site {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {P : Periods X} {Q : Periods Y} (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (y : Y) (k : g.block) :
    ∃ b, Q.proj b = y ∧ P.lift (blockSiteEquiv hg hPQ (y, k)) = g.mat *ᵥ b + k := by
  let x := blockSiteEquiv hg hPQ (y, k)
  have hp : P.proj (P.lift x - (g.mat *ᵥ Q.lift y + k)) = 0 := by
    rw [map_sub, P.proj_lift, project_block_site hg hPQ, Q.proj_lift, sub_self]
  obtain ⟨a, ha, ha'⟩ := (hPQ _).mp hp
  refine ⟨Q.lift y + a, by simp [ha, Q.proj_lift], ?_⟩
  rw [Matrix.mulVec_add, ← ha']
  abel

open ObsEnergy in
/-- With fixed fine offsets, the lift sum of a block-equivariant kernel
is the displacement sum in the coarse quotient. -/
theorem fold_kernel_at_blocks {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {P : Periods X} {Q : Periods Y} (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (C : Lattice → Lattice → ℝ)
    (hC : ∀ a x z, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + z) = C x z)
    (y₁ y₂ : Y) (k₁ k₂ : g.block) :
    foldKernel P.lift P.proj C (blockSiteEquiv hg hPQ (y₁, k₁))
      (blockSiteEquiv hg hPQ (y₂, k₂)) =
      ∑' z : {z : Lattice // Q.proj z = y₂ - y₁}, C k₁ (g.mat *ᵥ (z : Lattice) + k₂) := by
  let x := blockSiteEquiv hg hPQ (y₁, k₁)
  let e := blockFiberEquiv hg hPQ y₂ k₂
  obtain ⟨b, hb, hx⟩ := lift_of_block_site hg hPQ y₁ k₁
  let f : {z : Lattice // Q.proj z = y₂ - y₁} ≃ {z : Lattice // Q.proj z = y₂} :=
    { toFun := fun z => ⟨b + z.val, by simp [map_add, hb, z.property]⟩
      invFun := fun z => ⟨z.val - b, by simp [map_sub, hb, z.property]⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
  unfold foldKernel
  rw [← (f.trans e).tsum_eq]
  refine tsum_congr fun z => ?_
  have he (a : {z : Lattice // Q.proj z = y₂}) :
      (e a : Lattice) = g.mat *ᵥ a.val + k₂ := by
    dsimp only [e, blockFiberEquiv, Equiv.coe_fn_mk]
    rw [blockSiteEquiv_apply]
    rfl
  rw [Equiv.trans_apply, he]
  change C (P.lift x) (g.mat *ᵥ (b + z.val) + k₂) = _
  rw [hx, Matrix.mulVec_add _ b z.val, add_assoc, hC]

open ObsEnergy in
/-- A prediction edge has the same coarse displacement index as a covariance edge. -/
theorem fold_prediction_at_block {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {P : Periods X} {Q : Periods Y} (hg : g.IsLawful) (hPQ : P.IsCoarse g Q)
    (K : Lattice → Lattice → ℝ)
    (hK : ∀ a x z, K (g.mat *ᵥ a + x) (a + z) = K x z)
    (y₁ y₂ : Y) (k : g.block) :
    foldKernel P.lift Q.proj K (blockSiteEquiv hg hPQ (y₁, k)) y₂ =
      ∑' z : {z : Lattice // Q.proj z = y₂ - y₁}, K k z := by
  obtain ⟨b, hb, hx⟩ := lift_of_block_site hg hPQ y₁ k
  let f : {z : Lattice // Q.proj z = y₂ - y₁} ≃ {z : Lattice // Q.proj z = y₂} :=
    { toFun := fun z => ⟨b + z.val, by simp [map_add, hb, z.property]⟩
      invFun := fun z => ⟨z.val - b, by simp [map_sub, hb, z.property]⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
  unfold foldKernel
  rw [← f.tsum_eq]
  refine tsum_congr fun z => ?_
  change K (P.lift (blockSiteEquiv hg hPQ (y₁, k))) (b + z.val) = _
  rw [hx, hK]

end SigmaModel.DriftMapFold
