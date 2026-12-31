module

public import KPZ.Proofs.SHF.Stationary.Torus.Represent
public import KPZ.Proofs.SHF.Stationary.Torus.Shift
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments

/-!
# The representations of a stationary solution read from a start

For a stationary solution `H` of the equation on `𝕋_l` driven by a regular white noise `ξ`
(`IsStationarySolution`), three representations (`Represents`) of observables:

* `represents_base`: the measures `e^{H_t - F_{R²}(H_0, 0)} dx` and the kernels of `ξ`, read from
  the start `H_0 - ⟨H_0⟩` and `ξ`;
* `represents_shift`: measures and kernels equal almost surely to those of `r ↦ H_{σ+r}` and
  `(a, b) ↦ 𝒵_{σ+a,σ+b}`, read from `H_σ - ⟨H_σ⟩` and the noise after `σ`
  (`Future.shiftNoiseToZero ξ σ`);
* `represents_iso`: measures and kernels equal almost surely to those of `r ↦ H_r ∘ e⁻¹` and of
  the images of the kernels under `(x, y) ↦ (e x, e y)`, for an affine isometry `e` preserving
  `lℤ²`, read from `(H_0 - ⟨H_0⟩) ∘ e⁻¹` and the image noise `isoNoise e ξ`.

The starts have the law of `H_0 - ⟨H_0⟩`: uniqueness of the stationary law (`map_center_shift`)
and its invariance under the isometries of the torus (`map_center_iso`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TorusProof

open Foundations

variable {l : ℝ≥0∞} {η : Mollifier} {d v R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

theorem periodic_center {h : Height} (hh : IsPeriodic l h) : IsPeriodic l (center l h) := by
  intro a ha x
  change h (x + a) - cellMean l h = h x - cellMean l h
  rw [hh a ha x]

theorem eq_center_add (h : Height) :
    h = center l h + ContinuousMap.const Plane (cellMean l h) := by
  ext x
  change h x = h x - cellMean l h + cellMean l h
  ring

/-- **The solution read from the time `0`.** -/
public theorem represents_base (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hH : IsStationarySolution η d v ξ P H)
    (R : ℝ) :
    Represents η d v R P ξ (fun ω => center l (H 0 ω)) (fun t => heightMeasure H R t)
      (kernelFlow η d v ξ) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  refine ⟨hξ, (StationaryProof.measurable_center hl hlt).comp (hH.measurable 0), ?_, ?_, ?_,
    fun a b _ _ => EventuallyEq.rfl⟩
  · filter_upwards [UniformBoundsProof.periodic_ae hl hlt hH 0] with ω hω
    exact periodic_center hω
  · exact Pullback.past_indep hξ (hH.past 0)
  · exact ⟨H, fun r hr => hH.flow 0 r hr, fun ω => ⟨_, eq_center_add (H 0 ω)⟩,
      fun t => EventuallyEq.rfl⟩

/-- **The solution read from the time `σ`.** -/
public theorem represents_shift (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hH : IsStationarySolution η d v ξ P H)
    (σ : ℝ) {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
    (hν : ∀ t : ℝ≥0, ν t =ᵐ[P] heightMeasure (fun r ω => H (σ + r) ω) R t)
    (hZ : ∀ a b : ℝ, 0 ≤ a → a < b → Z a b =ᵐ[P] kernelFlow η d v ξ (σ + a) (σ + b)) :
    Represents η d v R P (Future.shiftNoiseToZero ξ σ) (fun ω => center l (H σ ω)) ν Z := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hsh := Future.shift_white_and_sigma hl hξ.toIsWhiteNoise σ
  refine ⟨StationaryShift.shifted_regular hl hξ (-σ) 0,
    (StationaryProof.measurable_center hl hlt).comp (hH.measurable σ), ?_,
    indep_of_indep_of_le_right (Pullback.past_indep hξ (hH.past σ)) hsh.2, ?_, fun a b ha hab =>
      (hZ a b ha hab).trans (ae_of_all _ fun ω =>
        (kernelFlow_shift hd hv hl hξ.measurable_uncurry σ hab ω).symm)⟩
  · filter_upwards [UniformBoundsProof.periodic_ae hl hlt hH σ] with ω hω
    exact periodic_center hω
  · refine ⟨fun r ω => H (σ + r) ω, fun r hr => ?_, fun ω => ⟨cellMean l (H σ ω), ?_⟩, hν⟩
    · filter_upwards [hH.flow σ (σ + r) (lt_add_of_pos_right σ hr)] with ω hω
      rw [hω, add_zero, Future.flow_shift_to_zero hd hv hl hξ.measurable_uncurry σ r hr.le]
    · change H (σ + 0) ω = _
      rw [add_zero]
      exact eq_center_add _

/-- An isometry preserving the lattice: so does its inverse. -/
theorem lattice_symm (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) (x y : Plane) :
    x - y ∈ lattice l ↔ e.symm x - e.symm y ∈ lattice l := by
  have h := he (e.symm x) (e.symm y)
  simp only [AffineIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- Heights composed with a lattice isometry stay periodic. -/
theorem periodic_comp (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) {h : Height}
    (hh : IsPeriodic l h) : IsPeriodic l (h.comp ⟨e, e.continuous⟩) := by
  intro b hb x
  have hb' : e (x + b) - e x ∈ lattice l := (he _ _).mp (by rwa [add_sub_cancel_left])
  change h (e (x + b)) = h (e x)
  simpa only [add_sub_cancel] using hh _ hb' (e x)

/-- **The solution read through a lattice isometry `e`.** -/
public theorem represents_iso (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hH : IsStationarySolution η d v ξ P H)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l)
    {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
    (hν : ∀ t : ℝ≥0, ν t =ᵐ[P]
      heightMeasure (fun r ω => (H r ω).comp ⟨e.symm, e.symm.continuous⟩) R t)
    (hZ : ∀ a b : ℝ, 0 ≤ a → a < b →
      Z a b =ᵐ[P] fun ω => (kernelFlow η d v ξ a b ω).map fun z => (e z.1, e z.2)) :
    Represents η d v R P (isoNoise e ξ)
      (fun ω => (center l (H 0 ω)).comp ⟨e.symm, e.symm.continuous⟩) ν Z := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  set g : C(Plane, Plane) := ⟨e.symm, e.symm.continuous⟩ with hg
  obtain ⟨hSm, hSmap, -⟩ := torusIsometry η d v l hd hv hdl hlt e he
  have hmn := mapNoise_isWhiteNoise l l _ 1 hSm one_ne_zero (by simpa using hSmap) Ω P ξ
    hξ.toIsWhiteNoise
  have hper (h : Height) (hh : IsPeriodic l h) : IsPeriodic l (h.comp g) :=
    periodic_comp e.symm (fun x y => by simpa using lattice_symm e he x y) hh
  have hcm : Measurable fun ω => center l (H 0 ω) :=
    (StationaryProof.measurable_center hl hlt).comp (hH.measurable 0)
  have hpre : Measurable fun h : Height => h.comp g :=
    (ContinuousMap.continuous_precomp g).measurable
  refine ⟨hmn.2.1 hξ, hpre.comp hcm, ?_, ?_, ?_, fun a b ha hab =>
      (hZ a b ha hab).trans (ae_of_all _ fun ω =>
        (kernelFlow_isometry hd hv hdl hlt hξ.measurable_uncurry e he hab ω).symm)⟩
  · filter_upwards [UniformBoundsProof.periodic_ae hl hlt hH 0] with ω hω
    exact hper _ (periodic_center hω)
  · have hle : MeasurableSpace.comap (fun ω => (center l (H 0 ω)).comp g) inferInstance ≤
        MeasurableSpace.comap (fun ω => center l (H 0 ω)) inferInstance := by
      have hc : (fun ω => (center l (H 0 ω)).comp g) =
          (fun h : Height => h.comp g) ∘ fun ω => center l (H 0 ω) := rfl
      rw [hc, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hpre.comap_le
    have hS : (fun p : ℝ × Plane => (p.1, torusRep l (e p.2))) ⁻¹' futureRegion =
        futureRegion := by
      ext p
      simp [futureRegion]
    have hsig := hmn.2.2 futureRegion
    rw [hS] at hsig
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (Pullback.past_indep hξ (hH.past 0)) hle) hsig
  · refine ⟨fun r ω => (H r ω).comp g, fun r hr => ?_, fun ω => ⟨cellMean l (H 0 ω), ?_⟩, hν⟩
    · have hft := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr.le).2.1 e he
      filter_upwards [hft, hH.flow 0 r hr, UniformBoundsProof.periodic_ae hl hlt hH 0]
        with ω h1 h2 h3
      change (H r ω).comp g = flow η d v (isoNoise e ξ) 0 r ((H 0 ω).comp g) ω
      have h4 := h1 _ (hper _ h3)
      have hc : ((H 0 ω).comp g).comp ⟨e, e.continuous⟩ = H 0 ω := by
        ext x
        simp [g]
      rw [hc, ← h2] at h4
      ext x
      have h5 := congrArg (fun f : Height => f (e.symm x)) h4
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        AffineIsometryEquiv.apply_symm_apply] at h5
      change H r ω (e.symm x) = _
      exact h5.symm
    · ext x
      change H 0 ω (e.symm x) = H 0 ω (e.symm x) - cellMean l (H 0 ω) + cellMean l (H 0 ω)
      ring

omit [IsProbabilityMeasure P] in
/-- The centred heights at all times have the same law (uniqueness of the stationary law). -/
public theorem map_center_shift (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hH : IsStationarySolution η d v ξ P H) (σ : ℝ) :
    P.map (fun ω => center l (H σ ω)) = P.map fun ω => center l (H 0 ω) :=
  (stationaryLaw η d v l hd hv hdl hlt).unique (hH.law σ) (hH.law 0)

omit [IsProbabilityMeasure P] in
/-- The law of the centred height is invariant under the isometries of the torus. -/
public theorem map_center_iso (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hH : IsStationarySolution η d v ξ P H) (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) :
    P.map (fun ω => (center l (H 0 ω)).comp ⟨e.symm, e.symm.continuous⟩) =
      P.map fun ω => center l (H 0 ω) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hcm : Measurable fun ω => center l (H 0 ω) :=
    (StationaryProof.measurable_center hl hlt).comp (hH.measurable 0)
  have hc : (fun ω => (center l (H 0 ω)).comp ⟨e.symm, e.symm.continuous⟩) =
      (fun h : Height => h.comp ⟨e.symm, e.symm.continuous⟩) ∘ fun ω => center l (H 0 ω) := rfl
  rw [hc, ← Measure.map_map (ContinuousMap.continuous_precomp _).measurable hcm]
  exact (stationaryInvariance η d v l hd hv hdl hlt _ (hH.law 0)).2 e.symm
    (lattice_symm e he)

end KPZ.SHF.TorusProof
