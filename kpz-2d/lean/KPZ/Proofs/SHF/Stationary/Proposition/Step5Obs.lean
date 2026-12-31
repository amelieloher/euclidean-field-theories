module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Proofs.SHF.Stationary.Proposition.Step5Limit
import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Step 5 of Proposition 4.1: the moved observables as functions of the observables

`paper-shf/sections/04-stationary.tex:166-170`. For any measures `ν_t` and flow `Z`:

* `stationaryObs_shifted`: the observables of `shiftedMeasures R s z ν` and `translate s z Z`
  (Theorem A(ii) / P4.1(vi) for `z = 0`, P4.1(vii) translations for `s = 0`) are
  `m⁻¹ X(T j)` (measure and heat-mass coordinates) or `X(T j)` (flow coordinates), where `X` are
  the observables of `(ν, Z)`, `m = (∫ p_{R²}(z - x) ν_s(dx)).toReal` and `T = shiftIndex s z`;
* `stationaryObs_rotated`: the observables of the images under a linear isometry `A` are the
  observables of `(ν, Z)` at the moved tests `rotIndex A`.
-/

open MeasureTheory
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- The flow test moved by `translate τ e`: times `+ τ`, test `f(· - (e, e))`. -/
@[expose] public noncomputable def moveTest (τ : ℝ) (e : Plane) (q : FlowTest) : FlowTest :=
  ⟨(q.1.1 + τ, q.1.2.1 + τ,
    q.1.2.2.comp (Homeomorph.subRight ((e, e) : Plane × Plane)).toCocompactMap),
    by have := q.2; dsimp only; linarith⟩

/-- The pairings of a translated flow are pairings at moved tests. -/
public theorem flowPairings_translate {Ω : Type*} (W : Flow Ω) (τ : ℝ) (e : Plane)
    (q : FlowTest) (ω : Ω) :
    flowPairings (translate τ e W) q ω = flowPairings W (moveTest τ e q) ω := by
  have hφ : Measurable fun z : Plane × Plane => (z.1 - e, z.2 - e) := by fun_prop
  rw [flowPairings, pairing, translate,
    integral_map hφ.aemeasurable (map_continuous q.1.2.2).aestronglyMeasurable]
  rfl

/-- The moved test of a test at a nonnegative time, for `τ ≥ 0`. -/
@[expose] public noncomputable def moveTestNN (s : ℝ≥0) (e : Plane) (q : FlowTestNonneg) :
    FlowTestNonneg :=
  ⟨moveTest s e q.1, by have := q.2; change 0 ≤ q.1.1.1 + (s : ℝ); positivity⟩

/-- The index map of `shiftedMeasures R s z` and `translate s z`. -/
@[expose] public noncomputable def shiftIndex (s : ℝ≥0) (z : Plane) : StationaryObs → StationaryObs :=
  Sum.elim (fun q => Sum.inl (s + q.1, q.2.comp (Homeomorph.subRight z).toCocompactMap))
    (Sum.elim (fun q => Sum.inr (Sum.inl (s + q.1, q.2.1, q.2.2 + z)))
      (fun q => Sum.inr (Sum.inr (moveTestNN s z q))))

/-- The coordinates divided by the mass: the measure pairings and the heat masses. -/
@[expose] public def massFlag : StationaryObs → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => false))

/-- The index of the normalising mass `∫ p_{R²}(z - x) ν_s(dx)`. -/
@[expose] public def massIndex (R : ℝ) (s : ℝ≥0) (z : Plane) : StationaryObs :=
  Sum.inr (Sum.inl (s, R ^ 2, z))

/-- The heat mass of a recentred, scaled measure. -/
theorem heatMass_smul_recenter (c : ℝ≥0∞) (z : Plane) (μ : Measure Plane) (b : ℝ) (y : Plane) :
    heatMass b (c • recenter z μ) y = c * heatMass b μ (y + z) := by
  have hm : Measurable fun x : Plane => x - z := measurable_id.sub_const z
  have hf : Measurable fun x : Plane => ENNReal.ofReal (heatKernel b (y - x)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  rw [heatMass, lintegral_smul_measure, recenter, lintegral_map hf hm, heatMass]
  congr 2
  funext x
  rw [sub_sub_eq_add_sub]

/-- **The shifted observables** as functions of the observables. -/
public theorem stationaryObs_shifted {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (R : ℝ) (s : ℝ≥0) (z : Plane) :
    stationaryObs (shiftedMeasures R s z ν) (translate s z Z) = fun j ω =>
      scaleBy (massFlag j) (stationaryObs ν Z (massIndex R s z) ω)
        (stationaryObs ν Z (shiftIndex s z j) ω) := by
  funext j ω
  rcases j with ⟨t, g⟩ | ⟨t, b, y⟩ | q
  · change measurePairing ((heatMass (R ^ 2) (ν s ω) z)⁻¹ • recenter z (ν (s + t) ω)) g =
      (heatMass (R ^ 2) (ν s ω) z).toReal⁻¹ *
        measurePairing (ν (s + t) ω) (g.comp (Homeomorph.subRight z).toCocompactMap)
    have hm : Measurable fun x : Plane => x - z := measurable_id.sub_const z
    rw [measurePairing, integral_smul_measure, recenter,
      integral_map hm.aemeasurable (map_continuous g).aestronglyMeasurable, ENNReal.toReal_inv,
      smul_eq_mul, measurePairing]
    rfl
  · change (heatMass b ((heatMass (R ^ 2) (ν s ω) z)⁻¹ • recenter z (ν (s + t) ω)) y).toReal =
      (heatMass (R ^ 2) (ν s ω) z).toReal⁻¹ * (heatMass b (ν (s + t) ω) (y + z)).toReal
    rw [heatMass_smul_recenter, ENNReal.toReal_mul, ENNReal.toReal_inv]
  · exact flowPairings_translate Z s z q.1 ω

/-- The flow test moved by the linear isometry `A`: test `f(A ·, A ·)`. -/
@[expose] public noncomputable def rotTest (A : Plane ≃ₗᵢ[ℝ] Plane) (q : FlowTestNonneg) :
    FlowTestNonneg :=
  ⟨⟨(q.1.1.1, q.1.1.2.1,
    q.1.1.2.2.comp (A.toHomeomorph.prodCongr A.toHomeomorph).toCocompactMap), q.1.2⟩, q.2⟩

/-- The index map of the images under a linear isometry `A`. -/
@[expose] public noncomputable def rotIndex (A : Plane ≃ₗᵢ[ℝ] Plane) :
    StationaryObs → StationaryObs :=
  Sum.elim (fun q => Sum.inl (q.1, q.2.comp A.toHomeomorph.toCocompactMap))
    (Sum.elim (fun q => Sum.inr (Sum.inl (q.1, q.2.1, A.symm q.2.2)))
      (fun q => Sum.inr (Sum.inr (rotTest A q))))

/-- The heat kernel is invariant under linear isometries. -/
theorem heatKernel_isometry (A : Plane ≃ₗᵢ[ℝ] Plane) (b : ℝ) (w : Plane) :
    heatKernel b (A w) = heatKernel b w := by
  simp only [heatKernel, LinearIsometryEquiv.norm_map]

/-- **The rotated observables** are the observables at the moved tests. -/
public theorem stationaryObs_rotated {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (A : Plane ≃ₗᵢ[ℝ] Plane) :
    stationaryObs (fun t ω => (ν t ω).map A) (rotate A Z) = fun j ω =>
      stationaryObs ν Z (rotIndex A j) ω := by
  funext j ω
  have hA : Measurable A := A.continuous.measurable
  rcases j with ⟨t, g⟩ | ⟨t, b, y⟩ | q
  · change measurePairing ((ν t ω).map A) g =
      measurePairing (ν t ω) (g.comp A.toHomeomorph.toCocompactMap)
    rw [measurePairing, integral_map hA.aemeasurable (map_continuous g).aestronglyMeasurable,
      measurePairing]
    rfl
  · change (heatMass b ((ν t ω).map A) y).toReal = (heatMass b (ν t ω) (A.symm y)).toReal
    have hf : Measurable fun x : Plane => ENNReal.ofReal (heatKernel b (y - x)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      unfold heatKernel
      fun_prop
    rw [heatMass, lintegral_map hf hA, heatMass]
    congr 2
    funext x
    congr 1
    rw [← heatKernel_isometry A b (A.symm y - x), map_sub, LinearIsometryEquiv.apply_symm_apply]
  · change flowPairings (rotate A Z) q.1 ω = flowPairings Z (rotTest A q).1 ω
    have hφ : Measurable fun z : Plane × Plane => (A z.1, A z.2) := by fun_prop
    rw [flowPairings, pairing, rotate,
      integral_map hφ.aemeasurable (map_continuous q.1.1.2.2).aestronglyMeasurable]
    rfl

end KPZ.SHF.StationaryProof
