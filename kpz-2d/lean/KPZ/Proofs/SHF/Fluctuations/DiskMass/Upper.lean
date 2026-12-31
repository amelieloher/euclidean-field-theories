module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Gauss
import KPZ.Proofs.SHF.Fluctuations.DiskMass.HeatStart
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Lp
import KPZ.Proofs.SHF.KernelLimit.TestsMean
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Strong.BoxPlane
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Strong.Velocity

/-!
# Step 1 of the proof of Lemma 6.2 of the SHF paper: the upper bound

Source: `paper-shf/sections/06-fluctuations.tex:99-114`: "We prove the upper bound
`‖(D_T(d√T) - γT)_+‖_p ≤ C(p,d) A(T)`. On `B_{d√T}` we have `p_T ≥ (2πT)⁻¹e^{-d²/2}`, so
`𝒰_{d√T} ≤ C(d) p_T`. ... Let `Σ` be the supremum of `|G_{-1,T+1}(𝔯x,𝔯y) - γ(T+2)|/(A(1+|x|+|y|)^{1/2})`
with `A = A(T+2)` and `𝔯 = 𝔯(T+2)`, so that `‖Σ‖_p ≤ C(p)` by Proposition 2.4(vi). ... Since `γ ≤ 0`
and `A(T+2) ≤ CA(T)`, this gives `D_T(d√T) ≤ C(d) + γT + (Σ + CΣ^{4/3})A(T+2)`."

Lean form.
* `disk_eq_mass`: `∬ 𝒰_q(x) 𝒵_{0,T}(dx,dy)` is the mass of `diskLaw q T`; it is positive at every
  sample point (`disk_pos`) and finite almost surely (`ae_disk_lt_top`).
* `disk_upper_pathwise`: at a sample point where `M_{-1,T+1} = e^{G_{-1,T+1}}` and
  `|G_{-1,T+1}(x,y) - c| ≤ S(1 + |x|/𝔯 + |y|/𝔯)`, `∬ 𝒰_{d√T} 𝒵_{0,T} ≤ 4C(d)e^{c + S + 5S²/A}`.
* `upper_lp`: the bound in `L^p`, with the supremum of paper 2, Corollary 7.3 at the start `-1`
  (`Strong.boxPlaneWindow`, exponent `α = 1`), stated with `A(T+2)` (the comparison
  `A(T+2) ≤ CA(T)` is made in the assembly).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

public section

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The mass started from the disk is the mass of `diskLaw q T`. -/
theorem disk_eq_mass (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ} (hT : 0 < T)
    (q : ℝ) (ω : Ω) :
    ∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂(kernelFlow η d v ξ 0 T ω) =
      mass η d v ξ (Icc 0 T) 0 T (Kernel.const Ω (diskLaw q T)) ω := by
  have hg : Measurable fun z : Plane × Plane => ENNReal.ofReal (uniformDisk q z.1) :=
    ENNReal.measurable_ofReal.comp ((measurable_uniformDisk q).comp measurable_fst)
  have h := mass_withDensity η hξ hd hv (I := Icc 0 T) measurableSet_Icc 0 T hg ω
  simp only [sub_zero] at h
  rw [diskLaw, h, lintegral_kernelFlow η hξ hd hv hT hg]

/-- The mass started from the disk is positive at every sample point. -/
theorem disk_pos (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (ω : Ω) :
    0 < ∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂(kernelFlow η d v ξ 0 T ω) := by
  rw [disk_eq_mass η hξ hd hv hT q ω]
  exact (Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ (Icc 0 T) measurableSet_Icc 0 T hT
    (diskLaw q T) (diskLaw_isProb hq hT)).1 ω

/-- The mass started from the disk is measurable. -/
theorem measurable_disk (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ}
    (hT : 0 < T) (q : ℝ) :
    Measurable fun ω => ∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂(kernelFlow η d v ξ 0 T ω) :=
  measurable_lintegral_kernelFlow η hξ hd hv hT
    (ENNReal.measurable_ofReal.comp ((measurable_uniformDisk q).comp measurable_fst))

/-- The mass started from the disk has mean one. -/
theorem lintegral_disk (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) :
    ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂(kernelFlow η d v ξ 0 T ω) ∂P = 1 := by
  simp_rw [disk_eq_mass η hξ hd hv hT q]
  exact (Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ (Icc 0 T) measurableSet_Icc 0 T hT
    (diskLaw q T) (diskLaw_isProb hq hT)).2

/-- The mass started from the disk is finite almost surely. -/
theorem ae_disk_lt_top (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) :
    ∀ᵐ ω ∂P, ∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂(kernelFlow η d v ξ 0 T ω) < ⊤ :=
  ae_lt_top (measurable_disk η hξ hd hv hT q)
    (by rw [lintegral_disk η hξ hd hv hT hq]; exact ENNReal.one_ne_top)

/-- **Step 1, at one sample point.** -/
theorem disk_upper_pathwise (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {a T : ℝ}
    (ha : 0 < a) (hT : 2 ≤ T) {G : Plane → Plane → ℝ} {c S r A : ℝ} (hS : 0 ≤ S) (hr : 0 < r)
    (hA : 0 < A) (hr2 : r ^ 2 = (T + 2) * A) {ω : Ω}
    (hM : ∀ x y, twoEndedMass η d v ξ (-1) (T + 1) x y ω = ENNReal.ofReal (Real.exp (G x y)))
    (hG : ∀ x y, G x y ≤ c + S * (1 + ‖x‖ / r + ‖y‖ / r)) :
    ∫⁻ z, ENNReal.ofReal (uniformDisk (a * Real.sqrt T) z.1) ∂(kernelFlow η d v ξ 0 T ω) ≤
      ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2) / a ^ 2 *
        (4 * Real.exp (c + S + 5 * S ^ 2 / A))) := by
  have hT0 : (0 : ℝ) < T := by linarith
  set Cd := 2 * Real.exp (a ^ 2 / 2) / a ^ 2 with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  have hg : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (uniformDisk (a * Real.sqrt T) z.1) :=
    ENNReal.measurable_ofReal.comp ((measurable_uniformDisk _).comp measurable_fst)
  rw [lintegral_kernelFlow η hξ hd hv hT0 hg]
  calc ∫⁻ z : Plane × Plane, ENNReal.ofReal (uniformDisk (a * Real.sqrt T) z.1) *
        transitionKernel η d v ξ (Icc 0 T) 0 T z.1 z.2 ω
      ≤ ∫⁻ z : Plane × Plane, ENNReal.ofReal Cd * (ENNReal.ofReal (heatKernel T z.1) *
          transitionKernel η d v ξ (Icc 0 T) 0 T z.1 z.2 ω) := by
        refine lintegral_mono fun z => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCd0]
        gcongr
        exact uniformDisk_le_heatKernel ha hT0 z.1
    _ = ENNReal.ofReal Cd * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (heatKernel (T - 1) x) *
          (ENNReal.ofReal (heatKernel (T + 2) (y - x)) *
            ENNReal.ofReal (Real.exp (G x y))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          heat_start_eq η hξ hd hv (by linarith) ω]
        simp_rw [hM]
    _ ≤ ENNReal.ofReal Cd * ENNReal.ofReal (4 * Real.exp (c + S + 5 * S ^ 2 / A)) := by
        gcongr
        exact lintegral_gauss_le hS hr hT hA hr2 hG
    _ = _ := (ENNReal.ofReal_mul hCd0).symm

/-- From a finite supremum of quotients to the linear-growth bound. -/
theorem abs_le_of_iSup {g : Plane → Plane → ℝ} {c r : ℝ} (hr : 0 < r) {X : ℝ≥0∞}
    (hX : X ≠ ⊤)
    (hle : (⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
      (|g (r • x) (r • y) - c| / (1 + ‖x‖ + ‖y‖) ^ (1 : ℝ))) ≤ X) (x y : Plane) :
    |g x y - c| ≤ X.toReal * (1 + ‖x‖ / r + ‖y‖ / r) := by
  have h := (le_iSup₂ (f := fun x' y' : Plane => ENNReal.ofReal
    (|g (r • x') (r • y') - c| / (1 + ‖x'‖ + ‖y'‖) ^ (1 : ℝ))) (r⁻¹ • x) (r⁻¹ • y)).trans hle
  rw [smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, one_smul, Real.rpow_one,
    norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    ENNReal.ofReal_le_iff_le_toReal hX] at h
  have hw : 0 < 1 + r⁻¹ * ‖x‖ + r⁻¹ * ‖y‖ := by positivity
  rw [div_le_iff₀ hw] at h
  calc _ ≤ _ := h
    _ = _ := by rw [inv_mul_eq_div, inv_mul_eq_div]

/-- The supremum of paper 2, Corollary 7.3, over `[-1, T+1]`, with exponent `α = 1`. -/
@[expose] noncomputable def supStart (η : Mollifier) (v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (s t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
    (|twoEndedHeight η (refCutoff v) v ξ s (s + t)
        (growthRadius η (refCutoff v) v P ξ t • x) (growthRadius η (refCutoff v) v P ξ t • y) ω -
      velocity η (refCutoff v) v P ξ * t| / (1 + ‖x‖ + ‖y‖) ^ (1 : ℝ))

/-- The constant of paper 2, Corollary 7.3 (window `𝔉_±(1)`, `α = 1`), at the exponent `p`. -/
theorem exists_supStart (η : Mollifier) (p : ℝ) : ∃ C : ℝ, 0 < C ∧ (1 ≤ p →
    ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
      ∀ s t : ℝ, 2 ≤ t →
        MemLp (supStart η v P ξ s t) (ENNReal.ofReal p) P ∧
        eLpNorm (supStart η v P ξ s t) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * twoEndedGrowthSize η (refCutoff v) v P ξ t)) := by
  by_cases hp : 1 ≤ p
  · obtain ⟨C, hC, h⟩ := Strong.boxPlaneWindow η (max 1 1) (le_max_left _ _) 1 p one_pos hp
    refine ⟨C, hC, fun _ v hv hv1 Ω _ P _ ξ hξ s t ht => ?_⟩
    exact h Ω P ξ hξ (refCutoff v) v (Strong.starWindow 1 v hv hv1).2.1 s t ht
  · exact ⟨1, one_pos, fun h => absurd h hp⟩

end

end KPZ.SHF.DiskMassProof
