module

public import KPZ.Proofs.SHF.Stationary.Torus.Instances
public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.Torus.Measures
import KPZ.Proofs.SHF.Stationary.Torus.Lattice
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments

/-!
# Stationarity modulo scalars and the symmetries at the torus level

For a stationary solution `H` on `𝕋_l` (`IsStationarySolution`), with the measures
`ν_t = e^{H_t - F_{R²}(H_0, 0)} dx` and the torus kernels `𝒵` of the noise, the identities in law
of Step 5 of Proposition 4.1 (`paper-shf/sections/04-stationary.tex:166-170`) for the observables
of Theorem A(iii):

* `sameFddLaw_shift` (P4.1(vi)): the measures shifted by `s ≥ 0` and normalised at the time `s`,
  with the kernels translated by `s` in time;
* `sameFddLaw_translate` (P4.1(vii)): the measures recentred at `z` and normalised at `z`, with the
  kernels translated by `z`;
* `sameFddLaw_rotate` (P4.1(vii)): the images under a linear isometry `A` with `A(ℤ²) ⊆ ℤ²`.

Each is `Represents.sameFddLaw` for the representations of `Torus/Instances.lean`, with the
measures rewritten by `Torus/Measures.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TorusProof

variable {l : ℝ≥0∞} {η : Mollifier} {d v R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

/-- **Stationarity modulo scalars at the torus level** (P4.1(vi) for one stationary solution). -/
public theorem sameFddLaw_shift (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hR : 0 < R ^ 2) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) (s : ℝ≥0) :
    SameFddLaw P (stationaryObs (shiftedMeasures R s 0 (fun t => heightMeasure H R t))
        (translate s 0 (kernelFlow η d v ξ)))
      P (stationaryObs (fun t => heightMeasure H R t) (kernelFlow η d v ξ)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  refine (represents_shift hd hv hdl hlt hξ hH s (fun t => ?_) (fun a b _ _ => ?_)).sameFddLaw
    hd hv hdl hlt hR (represents_base hd hdl hlt hξ hH R) (map_center_shift hd hv hdl hlt hH s)
  · filter_upwards [UniformBoundsProof.bounded_ae hl hlt hH s] with ω hω
    obtain ⟨K, hK⟩ := hω
    rw [shiftedMeasures_heightMeasure hR H s 0 ω (C := K) (fun x => (le_abs_self _).trans (hK x))
      t]
    have hc : (fun r ω => (H (s + r) ω).comp (transl 0)) = fun r ω => H (s + r) ω := by
      funext r ω
      ext x
      simp [transl]
    rw [hc]
  · refine ae_of_all _ fun ω => ?_
    simp only [translate, sub_zero, Prod.mk.eta, Measure.map_id', add_comm a, add_comm b]

/-- **Translation invariance at the torus level** (P4.1(vii), translations, for one stationary
solution). -/
public theorem sameFddLaw_translate (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hR : 0 < R ^ 2) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) (z : Plane) :
    SameFddLaw P (stationaryObs (shiftedMeasures R 0 z (fun t => heightMeasure H R t))
        (translate 0 z (kernelFlow η d v ξ)))
      P (stationaryObs (fun t => heightMeasure H R t) (kernelFlow η d v ξ)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  set e : Plane ≃ᵃⁱ[ℝ] Plane := AffineIsometryEquiv.constVAdd ℝ Plane (-z) with he_def
  have he_apply (x : Plane) : e x = x - z := by
    change -z + x = x - z
    rw [neg_add_eq_sub]
  have hsymm (x : Plane) : e.symm x = x + z :=
    e.injective (by rw [e.apply_symm_apply, he_apply, add_sub_cancel_right])
  have he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l := fun x y => by
    rw [he_apply, he_apply, sub_sub_sub_cancel_right]
  refine (represents_iso hd hv hdl hlt hξ hH e he (fun t => ?_) (fun a b _ _ => ?_)).sameFddLaw
    hd hv hdl hlt hR (represents_base hd hdl hlt hξ hH R) (map_center_iso hd hv hdl hlt hH e he)
  · filter_upwards [UniformBoundsProof.bounded_ae hl hlt hH 0] with ω hω
    obtain ⟨K, hK⟩ := hω
    have h0 : ∀ x, H ((0 : ℝ≥0) : ℝ) ω x ≤ K := fun x => by
      rw [NNReal.coe_zero]
      exact (le_abs_self _).trans (hK x)
    rw [shiftedMeasures_heightMeasure hR H 0 z ω h0 t]
    have hc : (fun r ω => (H (((0 : ℝ≥0) : ℝ) + r) ω).comp (transl z)) =
        fun r ω => (H r ω).comp ⟨e.symm, e.symm.continuous⟩ := by
      funext r ω
      ext x
      simp [transl, hsymm]
    rw [hc]
  · refine ae_of_all _ fun ω => ?_
    simp only [translate, add_zero, he_apply]

/-- **Rotation invariance at the torus level** (P4.1(vii), linear isometries with
`A(ℤ²) ⊆ ℤ²`, for one stationary solution). -/
public theorem sameFddLaw_rotate (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hR : 0 < R ^ 2) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hA : ∀ x ∈ lattice 1, A x ∈ lattice 1) :
    SameFddLaw P (stationaryObs (fun t ω => (heightMeasure H R t ω).map A)
        (rotate A (kernelFlow η d v ξ)))
      P (stationaryObs (fun t => heightMeasure H R t) (kernelFlow η d v ξ)) := by
  set e : Plane ≃ᵃⁱ[ℝ] Plane := A.toAffineIsometryEquiv with he_def
  have he := lattice_iff_linear A hA l
  have hsymm (x : Plane) : e.symm x = A.symm x :=
    e.injective (by rw [e.apply_symm_apply]; simp [e])
  refine (represents_iso hd hv hdl hlt hξ hH e he (fun t => ?_) (fun a b _ _ => ?_)).sameFddLaw
    hd hv hdl hlt hR (represents_base hd hdl hlt hξ hH R) (map_center_iso hd hv hdl hlt hH e he)
  · refine ae_of_all _ fun ω => ?_
    change (heightMeasure H R t ω).map A = _
    rw [map_heightMeasure_linear A H R t ω]
    have hc : (fun r ω => (H r ω).comp ⟨A.symm, A.symm.continuous⟩) =
        fun r ω => (H r ω).comp ⟨e.symm, e.symm.continuous⟩ := by
      funext r ω
      ext x
      simp [hsymm]
    rw [hc]
  · refine ae_of_all _ fun ω => ?_
    simp [rotate, e]

end KPZ.SHF.TorusProof
