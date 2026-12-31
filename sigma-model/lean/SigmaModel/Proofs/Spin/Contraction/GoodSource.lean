module

public import SigmaModel.Proofs.Spin.Contraction.SourceExtension
public import SigmaModel.Proofs.Spin.Contraction.GoodVelocityBounds
public import SigmaModel.Proofs.Spin.Contraction.SourceCutoff
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds
public import SigmaModel.Proofs.Spin.Contraction.LawRotation

/-!
# Derivatives of the cutoff source on the good event

L3456–L3468. On the good event the global source and its longitudinal
projection coincide with the original test to first order.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped Topology ENNReal

/-- The source extension and the original source agree to first order on the plateau. -/
theorem source_good_first_order {S : Finset Lattice} {n l : ℕ} {b : ℝ}
    (hb : 1 < b) (hn : 2 ≤ n) (o : S) (q : Config S n) (hq : spinGood b 1 q)
    (f F : (S → Amb n) → Tensor n l) (hf : SpinTestNear b f)
    (hExt : ∀ q : Config S n, F =ᶠ[𝓝 (ambientConfig q)]
      fun z => spinChordCutoff (descendingCutoff 1 2) b z • f z) :
    F (ambientConfig q) = f (ambientConfig q) ∧
      fderiv ℝ F (ambientConfig q) = fderiv ℝ f (ambientConfig q) ∧
      fderiv ℝ (spinParallel o F) (ambientConfig q) =
        fderiv ℝ (spinParallel o f) (ambientConfig q) := by
  have hgood : spinGood b 3 q := by
    intro e he
    have H := hq e he
    have h₀ : 0 ≤ spinNoise b * Real.log b ^ 2 := by
      unfold spinNoise
      positivity
    exact H.trans (by nlinarith only [h₀])
  obtain ⟨U, hU, hC, hmem⟩ := hf
  have hf : SpinTestNear b f := ⟨U, hU, hC, hmem⟩
  have hd := (hC.contDiffAt (hU.mem_nhds (hmem q hgood))).differentiableAt (by simp)
  obtain ⟨hχ, hder⟩ := source_cutoff_derivative hb q hq f hd
  have hv := (hExt q).eq_of_nhds
  change F (ambientConfig q) = spinChordCutoff (descendingCutoff 1 2) b
    (ambientConfig q) • f (ambientConfig q) at hv
  rw [hχ, one_smul] at hv
  have hdF := (hExt q).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ F (ambientConfig q) =
    fderiv ℝ (fun z => spinChordCutoff (descendingCutoff 1 2) b z • f z) (ambientConfig q) at hdF
  rw [hder] at hdF
  have hP := spinParallel_near hn o f hf
  obtain ⟨W, hW, hPW, hmemW⟩ := hP
  have hdP := (hPW.contDiffAt (hW.mem_nhds (hmemW q hgood))).differentiableAt (by simp)
  obtain ⟨_, hdp⟩ := source_cutoff_derivative hb q hq (spinParallel o f) hdP
  have he : spinParallel o F =ᶠ[𝓝 (ambientConfig q)]
      fun z => spinChordCutoff (descendingCutoff 1 2) b z • spinParallel o f z := by
    filter_upwards [hExt q] with z hz
    unfold spinParallel
    rw [hz, real_inner_smul_left]
    rfl
  exact ⟨hv, hdF, he.fderiv_eq.trans hdp⟩

/-- The source cutoff and its smooth extension preserve tensor equivariance. -/
theorem cutoff_source_equivariant {S : Finset Lattice} {n l : ℕ} (b : ℝ)
    (f F : (S → Amb n) → Tensor n l) (hf : SpinEquivariant f)
    (hExt : ∀ q : Config S n, F =ᶠ[𝓝 (ambientConfig q)]
      fun z => spinChordCutoff (descendingCutoff 1 2) b z • f z) :
    SpinEquivariant F := by
  have hv (q : Config S n) : F (ambientConfig q) =
      spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) • f (ambientConfig q) :=
    (hExt q).eq_of_nhds
  constructor
  · intro q
    rw [hv]
    exact (symTraceless n l).smul_mem _ (hf.1 q)
  · intro R q
    rw [hv, hv, hf.2]
    have he : spinChordCutoff (descendingCutoff 1 2) b (ambientConfig (rotConfig R q)) =
        spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) := by
      unfold spinChordCutoff
      refine Finset.prod_congr rfl fun e _ => ?_
      change descendingCutoff 1 2 (‖R (q e.2) - R (q e.1)‖ / _) =
        descendingCutoff 1 2 (‖(q e.2 : Amb n) - q e.1‖ / _)
      rw [← map_sub, R.norm_map]
    rw [he]
    exact ((tensorRotationIsometry (l := l) R).map_smul _ _).symm

end SigmaModel.SpinContraction
