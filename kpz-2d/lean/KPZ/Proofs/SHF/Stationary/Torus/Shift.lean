module

public import KPZ.Defs.SHF.Kernels
public import KPZ.Proofs.Foundations.Flow.Future.Shift
public import KPZ.Statements.Foundations.Tools
import KPZ.Proofs.Foundations.Weight.Mass
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.SHF.LimitProps.Pathwise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The torus kernels under time shifts and lattice isometries, at every sample point

For a noise `ξ` of the torus `𝕋_l`, at every sample point and ordered times `a < b`:

* `kernelFlow_shift`: the kernel `𝒵_{a,b}` of the noise read from the time `σ`
  (`Future.shiftNoiseToZero ξ σ`) is the kernel `𝒵_{σ+a,σ+b}` of `ξ` (the time shift of the
  path masses, `WeightAux.mass_shift`; copy of the private `kernel_shift_to_zero` of
  `Foundations/Flow/Future/Shift.lean` on `[a, b]` instead of `[0, r]`);
* `kernelFlow_isometry`: for an affine isometry `e` of the plane preserving the lattice `lℤ²`,
  the kernel of the image noise under `(r, x) ↦ (r, e x)` is the image of the kernel of `ξ` under
  `(x, y) ↦ (e x, e y)` (`Foundations.torusIsometry`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.TorusProof

open Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier}
  {d v : ℝ}

/-- The time shift of the transition kernels: the kernel on `[a, b]` of the noise read from the
time `σ` is the kernel of `ξ` on `[σ + a, σ + b]`. -/
public theorem kernel_shift (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (σ : ℝ) {a b : ℝ} (hab : a < b) (x y : Plane)
    (ω : Ω) :
    transitionKernel η d v (Future.shiftNoiseToZero ξ σ) (Icc a b) a b x y ω =
      transitionKernel η d v ξ (Icc (σ + a) (σ + b)) (σ + a) (σ + b) x y ω := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
  have hmass := congrFun (WeightAux.mass_shift η hd hv hl hξ
    (I := Icc (σ + a) (σ + b)) measurableSet_Icc (add_lt_add_right hab σ)
    (0 : Measure Ω) ν (G := 1) measurable_const (-σ) 0 0).1 ω
  have hI : (fun ρ : ℝ => ρ - -σ) ⁻¹' Icc (σ + a) (σ + b) = Icc a b := by
    ext ρ
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have ha : σ + a + -σ = a := by ring
  have hb : σ + b + -σ = b := by ring
  have hzero : (⟨fun q : ℝ => (0 : Plane) + q • 0, by fun_prop⟩ : C(ℝ, Plane)) = 0 := by
    ext q
    simp
  have hmap : (fun p : Plane × Plane => p) = id := rfl
  simp only [hzero, ha, hb, hI, ContinuousMap.coe_zero, Pi.zero_apply, add_zero,
    Prod.mk.eta, hmap, Kernel.map_id, Pi.one_def, Function.comp_apply, ν, pathMass,
    Kernel.const_apply, lintegral_dirac, one_mul, inter_self] at hmass
  have hdura : σ + b - (σ + a) = b - a := by ring
  simpa only [transitionKernel, Future.shiftNoiseToZero, sub_zero, hdura, inter_self] using
    congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (heatKernel (b - a) (y - x)) * z) hmass

/-- **The time shift of the torus kernels**, at every sample point: `𝒵_{a,b}` of the noise read
from the time `σ` is `𝒵_{σ+a,σ+b}` of `ξ`, for `a < b`. -/
public theorem kernelFlow_shift (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (σ : ℝ) {a b : ℝ} (hab : a < b) (ω : Ω) :
    kernelFlow η d v (Future.shiftNoiseToZero ξ σ) a b ω =
      kernelFlow η d v ξ (σ + a) (σ + b) ω := by
  unfold kernelFlow
  congr 1
  funext z
  exact kernel_shift hd hv hl hξ σ hab z.1 z.2 ω

/-- An affine isometry of the plane preserves the Lebesgue measure (copy of the private
`map_volume_affine_isometry` of `Foundations/Flow/Transform.lean`). -/
public theorem measurePreserving_affineIsometry (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    MeasurePreserving e (volume : Measure Plane) volume := by
  refine ⟨e.continuous.measurable, ?_⟩
  have he : (e : Plane → Plane) = (fun z : Plane => z + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    simpa only [Function.comp_apply, vadd_eq_add, add_zero] using e.map_vadd (0 : Plane) x
  rw [he, ← Measure.map_map (measurable_add_const _) e.linearIsometryEquiv.continuous.measurable,
    e.linearIsometryEquiv.measurePreserving.map_eq]
  exact (measurePreserving_add_right volume (e 0)).map_eq

/-- The pair map `(x, y) ↦ (e x, e y)` of an affine isometry, as a measurable equivalence. -/
@[expose] public noncomputable def pairIso (e : Plane ≃ᵃⁱ[ℝ] Plane) : (Plane × Plane) ≃ᵐ (Plane × Plane) :=
  e.toHomeomorph.toMeasurableEquiv.prodCongr e.toHomeomorph.toMeasurableEquiv

public theorem pairIso_apply (e : Plane ≃ᵃⁱ[ℝ] Plane) (z : Plane × Plane) :
    pairIso e z = (e z.1, e z.2) := rfl

theorem measurePreserving_pairIso (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    MeasurePreserving (pairIso e) (volume : Measure (Plane × Plane)) volume :=
  (measurePreserving_affineIsometry e).prod (measurePreserving_affineIsometry e)

/-- The noise moved by an affine isometry `e` of the plane, `(r, x) ↦ (r, e x mod lℤ²)`. -/
public noncomputable abbrev isoNoise (e : Plane ≃ᵃⁱ[ℝ] Plane) (ξ : NoiseSpace l → Ω → ℝ) :
    NoiseSpace l → Ω → ℝ :=
  mapNoise (l' := l) (fun p : ℝ × Plane => (p.1, torusRep l (e p.2))) 1 ξ

/-- **The lattice isometries of the torus kernels**, at every sample point: for an affine
isometry `e` preserving `lℤ²`, `𝒵_{a,b}` of the image noise is the image of `𝒵_{a,b}` of `ξ`
under `(x, y) ↦ (e x, e y)`, for `a < b`. -/
public theorem kernelFlow_isometry (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : Measurable (Function.uncurry ξ)) (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) {a b : ℝ} (hab : a < b) (ω : Ω) :
    kernelFlow η d v (isoNoise e ξ) a b ω =
      (kernelFlow η d v ξ a b ω).map fun z => (e z.1, e z.2) := by
  have hiso := (torusIsometry η d v l hd hv hdl hlt e he).2.2 Ω ξ hξ (Icc a b)
    measurableSet_Icc (Metric.isBounded_Icc a b) a b hab
  unfold kernelFlow
  change _ = (volume.withDensity _).map (pairIso e)
  rw [LimitProps.withDensity_map_equiv _ (measurePreserving_pairIso e)]
  congr 1
  funext z
  have hz := hiso (e.symm z.1) (e.symm z.2) ω
  simp only [AffineIsometryEquiv.apply_symm_apply] at hz
  rw [hz]
  rfl

end KPZ.SHF.TorusProof
