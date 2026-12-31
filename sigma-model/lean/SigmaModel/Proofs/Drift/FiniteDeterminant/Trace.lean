module

public import SigmaModel.Proofs.Drift.MapFolding.BlockDisplacements
public import SigmaModel.Proofs.Drift.MapFolding.Winding
public import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold
import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
import SigmaModel.Proofs.Obs.Fold.Periodisation

/-!
# Trace winding for DriftFiniteDeterminant

L2238–2244. Multiply the localized plane kernels before taking the trace.
The diagonal of the folded product includes precisely the period closures.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftFiniteDet

open ObsFold ObsEnergy ObsTorus

noncomputable abbrev distance (x y : Lattice) : ℝ := euclNorm (x - y)

@[expose] def BlockInvariant (g : StepGrid) (K : Lattice → Lattice → ℝ) : Prop :=
  ∀ a x y, K (g.mat *ᵥ a + x) (g.mat *ᵥ a + y) = K x y

theorem invariant_mul {g : StepGrid} {K J : Lattice → Lattice → ℝ}
    (hK : BlockInvariant g K) (hJ : BlockInvariant g J) :
    BlockInvariant g (kerMul K J) := by
  intro a x y
  unfold kerMul
  rw [← (Equiv.addLeft (g.mat *ᵥ a)).tsum_eq (fun z => _ * _)]
  refine tsum_congr fun z => ?_
  change K (g.mat *ᵥ a + x) (g.mat *ᵥ a + z) *
    J (g.mat *ᵥ a + z) (g.mat *ᵥ a + y) = K x z * J z y
  rw [hK, hJ]

theorem weighted_mul {K J : Lattice → Lattice → ℝ} {a M N : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hK : KernelLe distance a K M M) (hJ : KernelLe distance a J N N) :
    KernelLe distance a (kerMul K J) (M * N) (M * N) :=
  (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ distance distance distance
    a K J M M N N ha hM hM hN hN (fun _ _ => euclNorm_nonneg _)
    (fun _ _ => euclNorm_nonneg _) (fun x y z => by
      change euclNorm (x - z) ≤ euclNorm (x - y) + euclNorm (y - z)
      rw [← sub_add_sub_cancel x y z]
      exact euclNorm_add_le _ _) hK hJ).2

theorem fold_product {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] {g : StepGrid} (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {K J : Lattice → Lattice → ℝ} (hK : AbsBound K) (hJ : AbsBound J)
    (hInv : BlockInvariant g J) :
    Matrix.of (foldKernel P.lift P.proj (kerMul K J)) =
      Matrix.of (foldKernel P.lift P.proj K) * Matrix.of (foldKernel P.lift P.proj J) := by
  let p : Q.proj.ker →+ Lattice :=
    { toFun := fun z => g.mat *ᵥ z.val
      map_zero' := Matrix.mulVec_zero _
      map_add' := fun _ _ => Matrix.mulVec_add _ _ _ }
  have hp (z : Lattice) : P.proj z = 0 ↔ z ∈ Set.range p := by
    refine (hPQ z).trans ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
  rw [fold_mul P P P p p hp hp hK hJ (fun z => hInv z.val)]
  ext x y
  simp only [Matrix.of_apply, kerMul, Matrix.mul_apply, tsum_fintype]

private theorem diagonal_tail {X : Type} [AddCommGroup X] (P : Periods X)
    {s a M : ℝ} (hs : P.Long s) (ha : 0 ≤ a)
    {K : Lattice → Lattice → ℝ} (hK : KernelLe distance a K M M) (x : X) :
    |foldKernel P.lift P.proj K x x - K (P.lift x) (P.lift x)| ≤
      M * Real.exp (-a * s) := by
  classical
  let V := {y : Lattice // P.proj y = x}
  let x₀ : V := ⟨P.lift x, P.proj_lift x⟩
  let f (y : V) := K (P.lift x) y.val
  let w (y : V) := Real.exp (a * distance (P.lift x) y.val) * ‖f y‖
  have hw : Summable w := (hK.1 (P.lift x)).1.subtype _
  have hw' : ∑' y : V, w y ≤ M :=
    (hw.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => by positivity) (fun _ => le_rfl) (hK.1 (P.lift x)).1).trans
      (hK.1 (P.lift x)).2
  let F (y : V) := if y = x₀ then 0 else f y
  have hb (y : V) : ‖F y‖ ≤ Real.exp (-a * s) * w y := by
    by_cases hy : y = x₀
    · simp [F, hy, w]
      positivity
    have hne : P.lift x - y.val ≠ 0 := by
      intro hz
      exact hy (Subtype.ext (sub_eq_zero.mp hz).symm)
    have hp : P.proj (P.lift x - y.val) = 0 := by simp [map_sub, y.property, P.proj_lift]
    have hl := hs _ hne hp
    simp only [F, ite_eq_right hy]
    change ‖f y‖ ≤ Real.exp (-a * s) * (Real.exp (a * distance (P.lift x) y.val) * ‖f y‖)
    rw [← mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hl ha])
  have hF := (hw.mul_left (Real.exp (-a * s))).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hf : Summable f := ((AbsBound.of_weighted ha (fun _ _ => euclNorm_nonneg _) hK).row
    (P.lift x)).of_norm.subtype _
  have hsplit : (∑' y : V, f y) - f x₀ = ∑' y : V, F y := by
    have h := hf.tsum_eq_add_tsum_ite x₀
    change (∑' y : V, f y) = f x₀ + ∑' y : V, F y at h
    rw [h]
    ring
  change |(∑' y : V, f y) - f x₀| ≤ _
  rw [hsplit, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' y : V, ‖F y‖ := norm_tsum_le_tsum_norm hF
    _ ≤ Real.exp (-a * s) * ∑' y : V, w y := by
      rw [← tsum_mul_left]
      exact hF.tsum_le_tsum hb (hw.mul_left _)
    _ ≤ _ := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hw' (Real.exp_pos _).le

/-- The trace differs from the area times the sum over a single block
by at most the area times a uniformly bounded winding tail. -/
theorem trace_area {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] {g : StepGrid} (hg : g.IsLawful)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {s a M : ℝ} (hs : P.Long s) (ha : 0 ≤ a)
    {K : Lattice → Lattice → ℝ} (hK : KernelLe distance a K M M)
    (hInv : BlockInvariant g K) :
    |(Matrix.of (foldKernel P.lift P.proj K)).trace -
      (Fintype.card Y : ℝ) * ∑ k : g.block, K k.val k.val| ≤
      (Fintype.card X : ℝ) * (M * Real.exp (-a * s)) := by
  classical
  let e := blockSiteEquiv hg hPQ
  have hdiag (Y₀ : Y) (k : g.block) :
      K (P.lift (e (Y₀,k))) (P.lift (e (Y₀,k))) = K k.val k.val := by
    have hp : P.proj (P.lift (e (Y₀,k)) -
        (g.mat *ᵥ Q.lift Y₀ + k.val)) = 0 := by
      rw [map_sub, P.proj_lift, blockSiteEquiv_apply]
      simp [Periods.siteOf]
    obtain ⟨z, _, hz⟩ := (hPQ _).mp hp
    have he : P.lift (e (Y₀,k)) = g.mat *ᵥ (Q.lift Y₀ + z) + k.val := by
      rw [Matrix.mulVec_add, ← hz]
      abel
    rw [he, hInv]
  have heq : (∑ x : X, K (P.lift x) (P.lift x)) =
      (Fintype.card Y : ℝ) * ∑ k : g.block, K k.val k.val := by
    rw [← e.sum_comp (fun x => K (P.lift x) (P.lift x)), Fintype.sum_prod_type]
    simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← heq, Matrix.trace, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x : X, |foldKernel P.lift P.proj K x x - K (P.lift x) (P.lift x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : X, M * Real.exp (-a * s) :=
      Finset.sum_le_sum fun x _ => diagonal_tail P hs ha hK x
    _ = _ := by simp

end SigmaModel.DriftFiniteDet
