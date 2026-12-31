module

public import KPZ.Statements.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Law.Mass
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.TwoEnded

/-!
# The law of the two-ended field does not depend on the white noise

Proof of `KPZ.Foundations.TwoEndedLaw.Stmt` (Section 8.3). By `TwoEndedConvex` the height
at a fixed `(s, t, x, y)` is almost surely the logarithm of the mass, which is almost surely a
fixed measurable functional (`Law.massFun`) of the values `(ξ(h n))ₙ` of the noise at a dense
sequence (`Law.ae_mass_eq_massFun`). The laws of `(ξ(h n))ₙ` for two white noises agree, by
`KPZ.Foundations.noiseLaw` (finite-dimensional Gaussian laws).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

private theorem volume_inter_lt (a b c e : ℝ) :
    volume (Set.Icc a b ∩ Set.Icc c e) < ⊤ :=
  (measure_mono Set.inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

private theorem two_ended_ae {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (s t : ℝ) (hst : s + 2 ≤ t) (x y : Plane) :
    ∀ᵐ ω ∂P, twoEndedHeight η d v ξ s t x y ω =
      Real.log (Law.massFun η d v l (Set.Icc (s + 1) (t - 1) ∩ Set.Icc s t) s t x y
        (fun n => ξ (Law.dense l n) ω)).toReal := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have h1 := Law.ae_mass_eq_massFun η hd hv hl
    (J := Set.Icc (s + 1) (t - 1) ∩ Set.Icc s t) (measurableSet_Icc.inter measurableSet_Icc)
    (volume_inter_lt _ _ _ _) s t x y hξ
  have h2 := (twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).1
  filter_upwards [h1, h2] with ω hω hω'
  have hm : twoEndedMass η d v ξ s t x y ω = ∫⁻ X, ENNReal.ofReal
      (weight η d v ξ (Set.Icc (s + 1) (t - 1) ∩ Set.Icc s t) X ω) ∂bridge s t x y := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
  rw [← hω, ← hm, hω' x y, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- **The law of the two-ended field does not depend on the white noise.** -/
public theorem twoEndedLaw : TwoEndedLaw.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ' n s t x y hst
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let G : (ℕ → ℝ) → Fin n → ℝ := fun z k =>
    Real.log (Law.massFun η d v l (Set.Icc (s k + 1) (t k - 1) ∩ Set.Icc (s k) (t k))
      (s k) (t k) (x k) (y k) z).toReal
  have hG : Measurable G := by
    refine Measurable.of_eval fun k => Real.measurable_log.comp
      (ENNReal.measurable_toReal.comp (Law.measurable_massFun η hd hv hl
        (measurableSet_Icc.inter measurableSet_Icc) (volume_inter_lt _ _ _ _) _ _ _ _))
  have hz {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
      (hξ : IsWhiteNoise l ξ P) : Measurable fun ω (n : ℕ) => ξ (Law.dense l n) ω :=
    Measurable.of_eval fun n => hξ.measurable_uncurry.of_uncurry_left
  have hξm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
      (hξ : IsWhiteNoise l ξ P) : Measurable fun ω (h : NoiseSpace l) => ξ h ω :=
    Measurable.of_eval fun h => hξ.measurable_uncurry.of_uncurry_left
  have key {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) :
      P.map (fun ω k => twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω) =
        (P.map fun ω h => ξ h ω).map
          (fun ζ => G (fun n => ζ (Law.dense l n))) := by
    have hr : Measurable fun (ζ : NoiseSpace l → ℝ) (n : ℕ) => ζ (Law.dense l n) :=
      Measurable.of_eval fun n => measurable_pi_apply _
    refine Eq.trans ?_ (Measure.map_map (hG.comp hr) (hξm hξ)).symm
    refine Measure.map_congr ?_
    have : ∀ᵐ ω ∂P, ∀ k, twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω =
        G (fun n => ξ (Law.dense l n) ω) k :=
      ae_all_iff.2 fun k => two_ended_ae hd hv hdl hξ (s k) (t k) (hst k) (x k) (y k)
    filter_upwards [this] with ω hω
    exact funext hω
  rw [key hξ, key hξ', noiseLaw l Ω P ξ hξ Ω' P' ξ' hξ']

end KPZ.Foundations
