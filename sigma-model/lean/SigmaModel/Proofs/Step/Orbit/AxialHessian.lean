module

public import SigmaModel.Proofs.Step.Orbit.ChartBudget
public import SigmaModel.Proofs.Step.Orbit.EvenHessian
public import SigmaModel.Proofs.Exp.TransferBound.Transport

/-! The affine axial normalization condition in the fixed-pole graph chart (L1864). -/

public section

namespace SigmaModel.Orbit

open Filter DensityTransferBound
open scoped Topology

theorem affine_hessian_unit {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (I : Finset Lattice) (o : Lattice) (w : Lattice → ℝ)
    (f : Config Lattice n → 𝕜) (e : Sph n) (v : Amb n) (hf : IsFrame (e : Amb n) v)
    (μ : Fin 2) (hlocal : DependsOn f (I : Set Lattice))
    (hw : ∀ i ∈ I, w i ≠ 0)
    (hTest : iteratedDeriv 2 (fun t : ℝ => f fun y => tilt hf (t * (y μ - o μ : ℤ))) 0 = 0) :
    let F := fun z => f (anchoredChart I e w z)
    ContDiffAt ℝ 2 F 0 → (fun z => F (-z)) =ᶠ[𝓝 0] F →
    let a := fun i : I => ((w i)⁻¹ * (((i : Lattice) μ - o μ : ℤ) : ℝ)) • v
    fderiv ℝ (fderiv ℝ F) 0 a a = 0 := by
  classical
  intro F hF hEven a
  let d (i : I) : ℝ := ((i : Lattice) μ - o μ : ℤ)
  let q (t : ℝ) (i : I) := (w i)⁻¹ • (Real.sin (t * d i) • v)
  have hq : ContDiff ℝ 2 q := contDiff_pi.mpr fun i =>
    (((Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).smul
      contDiff_const).const_smul _)
  have hq₀ : q 0 = 0 := by funext i; simp [q]
  have hqd : deriv q 0 = a := by
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro i
    have h := ((Real.hasDerivAt_sin (0 * d i)).comp 0
      ((hasDerivAt_id (0 : ℝ)).mul_const (d i))).smul_const v
    change HasDerivAt ((w i)⁻¹ • fun t : ℝ => Real.sin (t * d i) • v) (a i) 0
    simpa [d, a, smul_smul, Function.comp_apply] using h.const_smul ((w i)⁻¹)
  have hcos (i : I) : ∀ᶠ t : ℝ in 𝓝 0, 0 < Real.cos (t * d i) :=
    continuousAt_const.eventually_lt
      (Real.continuous_cos.continuousAt.comp (continuousAt_id.mul continuousAt_const))
      (by simp)
  have hEq : (F ∘ q) =ᶠ[𝓝 0] fun t : ℝ => f fun y => tilt hf (t * (y μ - o μ : ℤ)) := by
    filter_upwards [eventually_all.mpr hcos] with t ht
    apply hlocal
    intro y hy
    change y ∈ I at hy
    let i : I := ⟨y, hy⟩
    let a₀ := t * d i
    have hcos₀ : 0 ≤ Real.cos a₀ := (ht i).le
    have hp : 0 ≤ inner ℝ (e : Amb n) (tilt hf a₀ : Amb n) := by
      simpa [tilt, inner_add_right, inner_smul_right, hf.orth] using hcos₀
    have hproj : tangL (e : Amb n) (w y • tang (e : Amb n) (q t i)) =
        tangL (e : Amb n) (tilt hf a₀ : Amb n) := by
      change tang (e : Amb n) (w y • tang (e : Amb n) (q t i)) =
        tang (e : Amb n) (tilt hf a₀ : Amb n)
      have he : ‖(e : Amb n)‖ = 1 := by simp
      have hq' : tang (e : Amb n) (q t i) = q t i := by
        simp [q, tang, inner_smul_right, hf.orth]
      rw [hq']
      have heq : w y • q t i = Real.sin a₀ • v := by
        dsimp [q, i, a₀]
        rw [smul_smul, mul_inv_cancel₀ (hw y hy), one_smul]
      rw [heq]
      simp [tilt, tang, inner_add_right, inner_smul_right, hf.orth]
    change anchoredChart I e w (q t) y = tilt hf a₀
    unfold anchoredChart
    rw [dite_eq_left hy]
    exact (chartSpin_congr_proj e hproj).trans (chartSpin_tang e (tilt hf a₀) hp)
  have hcurve := even_second_curve hF hEven hq.contDiffAt hq₀
  rw [hqd, (hEq.iteratedDeriv 2).eq_of_nhds, hTest] at hcurve
  exact hcurve.symm

end SigmaModel.Orbit
