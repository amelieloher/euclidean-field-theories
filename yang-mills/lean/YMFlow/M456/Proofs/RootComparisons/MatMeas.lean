module

public import YMFlow.M456.Proofs.RootComparisons.Gap
public import YMFlow.M456.Proofs.RootComparisons.Basic
public import YMFlow.M456.Proofs.RootComparisons.Mat
public import YMFlow.M456.Statements.Common
public import Mathlib.Topology.Instances.Matrix

/-!
# x.rootcomparisons: measurability of the block of (e.rootmatrix)

The entries of the block are combinations of `Hess H_m(U^♮)` in fixed directions, measurable in `U` (`H_m` is
continuous and `C²` along the chart, `U ↦ U^♮` is continuous); the operator norm is a continuous function of
the entries.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456 MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem continuous_matOpNorm_entries {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous fun v : ι × ι → ℝ => matOpNorm (Matrix.of fun a b => v (a, b)) :=
  YMFlow.Lib.Misc.continuous_matOpNorm.comp (continuous_matrix fun a b => continuous_apply (a, b))

theorem measurable_matOpNorm_of {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : X → Matrix ι ι ℝ} (hM : ∀ a b, Measurable fun x => M x a b) :
    Measurable fun x => matOpNorm (M x) := by
  have h : (fun x => matOpNorm (M x)) =
      (fun v : ι × ι → ℝ => matOpNorm (Matrix.of fun a b => v (a, b))) ∘ fun x ab => M x ab.1 ab.2 := by
    funext x; rfl
  rw [h]
  exact continuous_matOpNorm_entries.measurable.comp (measurable_pi_lambda _ fun ab => hM ab.1 ab.2)

theorem contDiffAt_phi_energy (F : Flow K) (m : ℕ) (hm : F.Def m)
    (hg : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ) (U : Field (Torus (F.side m)) (SU N)) :
    ContDiffAt ℝ 2 (phi (F.energyAt m hm) U) 0 := by
  have e : phi (F.energyAt m hm) U = phi (SmoothEnergy.gap F m hm) U + phi (F.S m hm) U := by
    funext A; simp only [phi, Pi.add_apply, SmoothEnergy.gap]; ring
  rw [e]
  exact (contDiffAt_phi_two hg U).add (contDiffAt_phi_two (isCk_S F m hm) U)

/-- The function of (e.rootmatrix) is measurable. -/
theorem measurable_mat (F : Flow K) (m : ℕ) (hm : F.Def m)
    (hg : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ)
    (hcgm : ∀ V B, F.cgm m hm V B = vHess (F.energyAt m hm) V B) (z : Pt (Torus (F.side m))) (r : ℕ)
    (x y : Link (Torus (F.side m))) (k0 : ℝ) :
    Measurable fun U => matOpNorm (blockOf ((F.βs m)⁻¹ • formMat (F.cgm m hm (rootedField z r U))) x y -
      k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := by
  refine measurable_matOpNorm_of fun a b => ?_
  have hH : ∀ B, Measurable fun U => F.cgm m hm (rootedField z r U) B := by
    intro B
    simp only [hcgm]
    exact (measurable_vHess (F.adm m hm).continuous (contDiffAt_phi_energy F m hm hg) B).comp
      (YMFlow.Lib.Graphs.continuous_rootedField z r).measurable
  simp only [blockOf, Matrix.sub_apply, Matrix.smul_apply, formMat, bilinOf, smul_eq_mul]
  exact (measurable_const.mul ((((hH _).sub (hH _)).sub (hH _)).div_const 2)).sub measurable_const

end YMFlow.M456.Proofs.RootComparisons
