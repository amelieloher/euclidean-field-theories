module

public import KPZ.Proofs.SHF.Stationary.Proposition.Basic
import KPZ.Proofs.SHF.Stationary.Proposition.StartLaw
import KPZ.Proofs.SHF.Stationary.Proposition.Slab
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.SHF.LimitProps.Slab
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Step 1 of Proposition 4.1: the initial measure is independent of the kernels after time `0`

For each `k`, the pairings of `ν^{(k)}_0` are functions of `H^{(k)}_0`, and the pairings of the
torus kernels at tests `0 ≤ s < t` are almost surely functions of the noise during `[s, t]`
(`ae_pairing_slab_side`); `H^{(k)}_0` is independent of the noise after time `0`
(`UniformBoundsProof.indep_initial`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- The pairing `μ ↦ ∫ f dμ` is measurable on the measures (Giry σ-algebra), for measurable `f`. -/
public theorem measurable_integral_measure {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable fun μ : Measure X => ∫ x, f x ∂μ := by
  have e : (fun μ : Measure X => ∫ x, f x ∂μ) = fun μ => LimitProps.posNeg
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) :=
    funext fun μ => LimitProps.integral_eq_posNeg μ hf
  rw [e]
  exact LimitProps.measurable_posNeg
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf))
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg))

/-- The pairings of a Giry-measurable flow are measurable. -/
public theorem measurable_flowPairings {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω}
    (hZ : ∀ s t, Measurable (Z s t)) (q : FlowTest) : Measurable (flowPairings Z q) :=
  (measurable_integral_measure (map_continuous q.1.2.2).measurable).comp (hZ _ _)

variable {η : Mollifier}

/-- **Independence at fixed `k`.** The pairings of `ν^{(k)}_0` are independent of the pairings of
the torus kernels at tests with `0 ≤ s`. -/
public theorem indepFun_start {S : StationarySequence η (unitLength η (thetaStar η))}
    (hS : IsSeq S) (k n : ℕ) (g : Fin n → C_c(Plane, ℝ)) (q : Fin n → FlowTestNonneg) :
    IndepFun (fun ω i => measurePairing (S.measure k 0 ω) (g i))
      (fun ω i => flowPairings (S.kernels k) (q i).1 ω) (S.P k) := by
  obtain ⟨hl, -, hdl⟩ := side_facts hS k
  have hξ := S.white k
  choose G hGm hGe using fun i : Fin n => ae_pairing_slab_side η (S.eps_pos k) (S.v_pos k).le hl
    hdl hξ (q i).1
  -- the measure side is a function of `H_0`
  have hF : Measurable fun (h : Height) (i : Fin n) => measurePairing (heightNu (unitLength η
      (thetaStar η)) h) (g i) :=
    Measurable.of_eval fun i =>
      (measurable_integral_measure (map_continuous (g i)).measurable).comp (measurable_heightNu _)
  have h₁ : MeasurableSpace.comap (fun ω i => measurePairing (S.measure k 0 ω) (g i))
      inferInstance ≤ MeasurableSpace.comap (S.H k 0) inferInstance := by
    have : (fun ω i => measurePairing (S.measure k 0 ω) (g i)) =
        (fun (h : Height) (i : Fin n) => measurePairing (heightNu (unitLength η
          (thetaStar η)) h) (g i)) ∘ S.H k 0 := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hF.comap_le
  -- the kernel side is a.s. a function of the noise after time `0`
  have hG : Measurable[noiseSigma (S.ξ k) (Ici 0 ×ˢ univ)] fun ω (i : Fin n) => G i ω := by
    refine @measurable_pi_iff (S.Ω k) (Fin n) (fun _ => ℝ) (noiseSigma (S.ξ k) (Ici 0 ×ˢ univ))
      _ _ |>.2 fun i => ?_
    refine (hGm i).mono (Foundations.Regional.noiseSigma_mono (prod_mono ?_ subset_rfl)) le_rfl
    exact fun x hx => (q i).2.trans hx.1
  have hind : IndepFun (fun ω i => measurePairing (S.measure k 0 ω) (g i))
      (fun ω (i : Fin n) => G i ω) (S.P k) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (UniformBoundsProof.indep_initial hξ (S.stationary k)) hG.comap_le) h₁
  refine hind.congr (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [ae_all_iff.2 hGe] with ω hω
  exact (funext hω).symm

end KPZ.SHF.StationaryProof
