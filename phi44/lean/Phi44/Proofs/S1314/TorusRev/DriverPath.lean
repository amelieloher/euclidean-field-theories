module

public import Phi44.Proofs.S1314.TorusRev.Potential
public import Phi44.Proofs.S1314.TorusRev.Wiener.Path
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.ForcedGlobal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The driving Brownian path of a torus Langevin solution

A solution `φ` of `φ(t) = φ(0) + ∫₀ᵗ (Δφ − mφ − gφ³) + √2 B(t)` with continuous paths determines
its driver `B(t) = (φ(t) − φ(0) − ∫₀ᵗ (Δφ − mφ − gφ³))/√2` as a continuous path, and is then the
pathwise solution of the gradient equation of the torus energy driven by `√2 B`
(`Infra.gradientDiffusionPath`, unique by the one-sided Lipschitz bound of the drift).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology Gradient

namespace Phi44.Proofs.TorusRev

variable {L : ℕ} [NeZero L] {Ω : Type*}

/-- The paths of `φ` are continuous on `[0,∞)` at the sample `ω`. -/
def GoodPath (φ : ℝ → Ω → TorusField L) (ω : Ω) : Prop :=
  ∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0)

/-- `∫₀ᵗ (Δφ − mφ − gφ³)(s) ds`. -/
def driftIntegral (m g : ℝ) (φ : ℝ → Ω → TorusField L) (ω : Ω) (t : ℝ) : TorusField L :=
  fun x => ∫ s in (0 : ℝ)..t, torusLangevinDrift L m g (φ s ω) x

/-- `(φ(t) − φ(0) − ∫₀ᵗ drift)/√2`. -/
def rawDriver (m g : ℝ) (φ : ℝ → Ω → TorusField L) (ω : Ω) (t : ℝ) : TorusE L :=
  WithLp.toLp 2 fun x => (φ t ω x - φ 0 ω x - driftIntegral m g φ ω t x) / √2

theorem continuous_torusLangevinDrift (m g : ℝ) :
    Continuous fun ψ : TorusField L => torusLangevinDrift L m g ψ := by
  unfold torusLangevinDrift
  simp only [laplacian_mulVec_apply]
  fun_prop

theorem continuousOn_drift {m g : ℝ} {φ : ℝ → Ω → TorusField L} {ω : Ω} (hω : GoodPath φ ω) :
    ContinuousOn (fun s => torusLangevinDrift L m g (φ s ω)) (Ici 0) :=
  (continuous_torusLangevinDrift m g).comp_continuousOn (continuousOn_pi.2 hω)

theorem continuousOn_driftIntegral {m g : ℝ} {φ : ℝ → Ω → TorusField L} {ω : Ω} (hω : GoodPath φ ω)
    (x : TorusSite L) : ContinuousOn (fun t => driftIntegral m g φ ω t x) (Ici 0) := by
  have hc : ContinuousOn (fun s => torusLangevinDrift L m g (φ s ω) x) (Ici 0) :=
    (continuous_apply x).comp_continuousOn (continuousOn_drift hω)
  intro t ht
  have hsub : uIcc 0 (t + 1) ⊆ Ici (0 : ℝ) := by
    rw [uIcc_of_le (by linarith [mem_Ici.1 ht])]; exact Icc_subset_Ici_self
  have hI := intervalIntegral.continuousOn_primitive_interval
    ((hc.mono hsub).integrableOn_compact (μ := volume) isCompact_uIcc) (a := 0) (b := t + 1)
  have hmem : t ∈ uIcc 0 (t + 1) := by
    rw [uIcc_of_le (by linarith [mem_Ici.1 ht])]; exact ⟨ht, by linarith⟩
  refine (hI t hmem).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun y hy => ?_⟩
  rw [uIcc_of_le (by linarith [mem_Ici.1 ht])]
  exact ⟨hy.2, hy.1.le⟩

theorem continuousOn_rawDriver {m g : ℝ} {φ : ℝ → Ω → TorusField L} {ω : Ω} (hω : GoodPath φ ω) :
    ContinuousOn (rawDriver m g φ ω) (Ici 0) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun x => ?_)
  exact (((hω x).sub continuousOn_const).sub (continuousOn_driftIntegral hω x)).div_const _

/-- The driver of `φ` as a continuous path (the zero path where `φ` has a discontinuous path). -/
def driverPath (m g : ℝ) (φ : ℝ → Ω → TorusField L) (ω : Ω) : Wiener.WienerPath (TorusSite L) := by
  classical
  exact if hω : GoodPath φ ω then
    ⟨fun t => rawDriver m g φ ω t,
      (continuousOn_rawDriver hω).comp_continuous NNReal.continuous_coe fun t => t.2⟩
  else 0

theorem driverPath_apply {m g : ℝ} {φ : ℝ → Ω → TorusField L} {ω : Ω} (hω : GoodPath φ ω)
    (t : ℝ≥0) : driverPath m g φ ω t = rawDriver m g φ ω t := by
  simp [driverPath, hω]

theorem driverPath_zero {m g : ℝ} {φ : ℝ → Ω → TorusField L} {ω : Ω} (hω : GoodPath φ ω) :
    driverPath m g φ ω 0 = 0 := by
  rw [driverPath_apply hω]
  ext x
  simp [rawDriver, driftIntegral]

/-- The paths of a continuous solution, as continuous paths in the Euclidean field space. -/
def fieldPath (φ : ℝ → Ω → TorusField L) (ω : Ω) (hω : GoodPath φ ω) : C(ℝ≥0, TorusE L) :=
  ⟨fun t => WithLp.toLp 2 (φ t ω),
    ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hω)).comp_continuous
      NNReal.continuous_coe fun t => t.2⟩

/-- **Pathwise identification.** On a continuous path, the solution is the gradient diffusion of
the torus energy driven by `√2` times its driver. -/
theorem toLp_eq_gradientDiffusionPath {m g : ℝ} (hg : 0 ≤ g) {φ : ℝ → Ω → TorusField L} {ω : Ω}
    (hω : GoodPath φ ω) (t : ℝ≥0) :
    WithLp.toLp 2 (φ t ω) =
      Infra.gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g) (-m)
        (torusPot_hess m g hg) (WithLp.toLp 2 (φ 0 ω)) (√2 • driverPath m g φ ω) t := by
  set X := fieldPath φ ω hω
  have hX : ∀ s : ℝ≥0, X s = WithLp.toLp 2 (φ 0 ω) + ((√2 • driverPath m g φ ω) s -
      (√2 • driverPath m g φ ω) 0) - ∫ u in (0 : ℝ)..(s : ℝ), ∇ (torusPot L m g) (X u.toNNReal) := by
    intro s
    rw [gradient_torusPot]
    have hint : IntervalIntegrable (fun u : ℝ => torusForce L m g (X u.toNNReal)) volume 0 s :=
      (((contDiff_torusForce m g).continuous).comp
        (X.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
    ext x
    have hcoord : (∫ u in (0 : ℝ)..(s : ℝ), torusForce L m g (X u.toNNReal)) x =
        -driftIntegral m g φ ω s x := by
      rw [show (∫ u in (0 : ℝ)..(s : ℝ), torusForce L m g (X u.toNNReal)) x =
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : TorusSite L => ℝ) x
            (∫ u in (0 : ℝ)..(s : ℝ), torusForce L m g (X u.toNNReal)) from rfl,
        ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint, driftIntegral,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu0 : 0 ≤ u := (Set.mem_uIcc.1 hu).elim (fun h => h.1) (fun h => le_trans s.2 h.1)
      simp only [PiLp.proj_apply, torusForce, X, fieldPath, ContinuousMap.coe_mk,
        Real.coe_toNNReal _ hu0]
    have hd0 : (√2 • driverPath m g φ ω) 0 = 0 := by
      rw [ContinuousMap.smul_apply, driverPath_zero hω, smul_zero]
    have hds : ((√2 • driverPath m g φ ω) s) x =
        φ s ω x - φ 0 ω x - driftIntegral m g φ ω s x := by
      rw [ContinuousMap.smul_apply, driverPath_apply hω]
      simp only [rawDriver, PiLp.smul_apply, smul_eq_mul]
      field_simp
    change φ s ω x = φ 0 ω x + (((√2 • driverPath m g φ ω) s) x -
      ((√2 • driverPath m g φ ω) 0) x) - (∫ u in (0 : ℝ)..(s : ℝ), torusForce L m g (X u.toNNReal)) x
    rw [hd0, hds, hcoord]
    simp only [PiLp.zero_apply, sub_zero]
    ring
  have hU := (Infra.conditionalDerivativeFlow_path_existsUnique (torusPot L m g)
    (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) (WithLp.toLp 2 (φ 0 ω))
    (√2 • driverPath m g φ ω)).unique hX
    (Infra.gradientDiffusionPath_apply (torusPot L m g) (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg) (WithLp.toLp 2 (φ 0 ω)) (√2 • driverPath m g φ ω))
  exact congrArg (fun Y : C(ℝ≥0, TorusE L) => Y t) hU

end Phi44.Proofs.TorusRev
