module

public import SigmaModel.Proofs.FieldLocal.Local.Exhaustion
public import SigmaModel.Proofs.Bg.Paths.Bessel.Compatibility
public import SigmaModel.Proofs.Bg.Paths.Bessel.Operators

/-!
# `FieldCutoffMap` (L8311)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

theorem FieldCutoffMap.proof : FieldCutoffMap.Stmt := by
  intro n ε hε ψ hψ
  obtain ⟨χ, hχ⟩ := FieldCutoffExhaustion.proof
  obtain ⟨j, hj⟩ := (hχ.exhausts (tsupport ψ) hψ).exists
  obtain ⟨C, hC⟩ := ((hχ.compactSupport j).isBounded.union hψ.isBounded).exists_norm_le
  have hC0 : 0 ≤ |C| := abs_nonneg C
  let a : Amb 2 := WithLp.toLp 2 fun _ => -(|C| + 1)
  let L : ℝ := 2 * (|C| + 1)
  have hL : 0 < L := by positivity
  have hin (x : E2) (hx : ‖x‖ ≤ C) : x ∈ Bg.fourierSquareInterior a L := by
    intro i
    have h1 := (PiLp.norm_apply_le x i).trans (hx.trans (le_abs_self C))
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [a, L]
    constructor <;> linarith [h1.1, h1.2]
  have h1 : tsupport (χ j) ⊆ Bg.fourierSquareInterior a L := fun x hx => hin x (hC x (Or.inl hx))
  have h2 : tsupport ψ ⊆ Bg.fourierSquareInterior a L := fun x hx => hin x (hC x (Or.inr hx))
  obtain ⟨R, hR⟩ := Bg.BesselPeriodize.proof n a L ε hL hε.le (χ j) (hχ.compactSupport j) h1
  obtain ⟨S, hS⟩ := Bg.BesselLocalize.proof n a L ε hL hε.le ψ hψ h2
  refine ⟨S.comp R, fun u g => ?_⟩
  have := Bg.BesselLocalCompatibility.proof n a L ε hL hε.le (χ j) ψ (hχ.compactSupport j) hψ
    h1 h2 S hS u.toDistr (R u) (hR u) g
  rw [ContinuousLinearMap.comp_apply, this]
  congr 3
  funext x
  by_cases hx : x ∈ tsupport ψ
  · rw [hj hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

namespace FieldLocalProof

/-- Cutoff paths: the map on path space. -/
theorem pathMap (n : ℕ) (ε T : ℝ) (hε : 0 < ε) (ψ : 𝓢(E2, ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ F : C(PathSpace n ε T, PathSpace n ε T), ∀ u t g,
      (F u t).toDistr g = (u t).toDistr (SchwartzMap.smulLeftCLM ℂ ψ g) := by
  obtain ⟨M, hM⟩ := FieldCutoffMap.proof n ε hε ψ hψ
  exact ⟨⟨fun u => (⟨M, M.continuous⟩ : C(HNeg n ε, HNeg n ε)).comp u,
    ContinuousMap.continuous_postcomp _⟩, fun u t g => hM (u t) g⟩

theorem path_ext {n : ℕ} {ε T : ℝ} {u v : PathSpace n ε T}
    (h : ∀ t g, (u t).toDistr g = (v t).toDistr g) : u = v := by
  apply ContinuousMap.ext
  intro t
  apply BesselPotentialSpace.ext
  exact ContinuousLinearMap.ext (h t)

end FieldLocalProof

end SigmaModel
