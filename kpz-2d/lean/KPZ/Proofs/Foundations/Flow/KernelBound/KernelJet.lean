module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Lift
public import KPZ.Proofs.Foundations.Flow.KernelBound.Averaging
public import KPZ.Proofs.Foundations.Flow.KernelBound.TorusHeat
import KPZ.Proofs.Foundations.Flow.KernelBound.Regional
import KPZ.Proofs.Foundations.Flow.KernelBound.WeightedMoment
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import KPZ.Proofs.Common.Lattice

/-!
# Endpoint jets averaged over bridges and lattice translations

A lift and a centered bridge together are the integration parameter. The Gaussian
lift density is integrable uniformly over endpoints, so the normalized lift
estimates supply moments and justify the averaged increment identity.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal Interval unitInterval

namespace KPZ.Foundations.KernelProof

variable {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

/-- The lift and the standard bridge used at both endpoints. -/
abbrev LiftBridge (l : ℝ≥0∞) := lattice l × C(unitInterval, Plane)

local instance : Countable (lattice l) := KPZ.countable_lattice l

/-- Counting measure on the lifts, times the standard bridge law. -/
def liftBridgeMeasure (l : ℝ≥0∞) : Measure (LiftBridge l) :=
  Measure.count.prod stdBridge

local instance : SigmaFinite (liftBridgeMeasure l) := by
  unfold liftBridgeMeasure
  infer_instance

/-- The coordinate jet at the fixed lift and bridge. -/
def liftJet (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ)
    (α : List (Fin 4)) (z : Fin 4 → ℝ) (ω : Ω) (b : LiftBridge l) : ℝ :=
  jetField (liftedIntegrand η d v ξ s t (b.1 : Plane)) α (z, b.2, ω)

private theorem measurable_liftJet (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (α : List (Fin 4)) :
    Measurable (fun q : (Fin 4 → ℝ) × (Ω × LiftBridge l) =>
      liftJet η d v ξ s t α q.1 q.2.1 q.2.2) := by
  let A := (Fin 4 → ℝ) × (Ω × C(unitInterval, Plane))
  let H (q : lattice l × A) := liftJet η d v ξ s t α q.2.1 q.2.2.1 (q.1, q.2.2.2)
  have h : Measurable H := by
    refine measurable_from_prod_countable_right (f := H) fun β => ?_
    have hβ := measurable_jetField (measurable_liftedIntegrand η hd hv hl hξ s t (β : Plane)) α
    change Measurable (fun q : A => liftJet η d v ξ s t α q.1 q.2.1 (β, q.2.2))
    unfold liftJet
    exact hβ.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  let reorder (q : (Fin 4 → ℝ) × (Ω × LiftBridge l)) : lattice l × A :=
    (q.2.2.1, q.1, q.2.1, q.2.2.2)
  have hreorder : Measurable reorder :=
    measurable_snd.snd.fst.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd))
  change Measurable (H ∘ reorder)
  exact h.comp hreorder

private theorem measurable_liftJet_at (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (α : List (Fin 4))
    (z : Fin 4 → ℝ) :
    Measurable (fun q : Ω × LiftBridge l => liftJet η d v ξ s t α z q.1 q.2) := by
  let f (q : (Fin 4 → ℝ) × (Ω × LiftBridge l)) := liftJet η d v ξ s t α q.1 q.2.1 q.2.2
  have hf : Measurable f := measurable_liftJet η hd hv hl hξ s t α
  change Measurable (f ∘ Prod.mk z)
  exact hf.comp (measurable_prodMk_left (x := z))

/-- The averaged coordinate derivatives of the periodised kernel. -/
@[expose] def averagedJet (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ)
    (α : List (Fin 4)) (z : Fin 4 → ℝ) (ω : Ω) : ℝ :=
  ∫ b, liftJet η d v ξ s t α z ω b ∂liftBridgeMeasure l

/-- The averaged jets are jointly measurable in endpoints and noise. -/
theorem measurable_averagedJet (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (α : List (Fin 4)) :
    Measurable (Function.uncurry (averagedJet η d v ξ s t α)) := by
  have hm := measurable_liftJet η hd hv hl hξ s t α
  exact (hm.comp (MeasurableEquiv.prodAssoc : ((Fin 4 → ℝ) × Ω) × LiftBridge l ≃ᵐ
    (Fin 4 → ℝ) × (Ω × LiftBridge l)).measurable).stronglyMeasurable.integral_prod_right' (ν := liftBridgeMeasure l) |>.measurable

private theorem lintegral_liftDecay_le {S : ℝ}
    (hS : ∀ x : Plane, ∑' β : lattice l,
      ENNReal.ofReal (Real.exp (-‖x - β‖ ^ 2 / 4)) ≤ ENNReal.ofReal S) (z : Fin 4 → ℝ) :
    (∫⁻ b : LiftBridge l, ENNReal.ofReal (liftDecay b.1 z) ∂liftBridgeMeasure l) ≤
      ENNReal.ofReal S := by
  have hm : Measurable (fun b : LiftBridge l => ENNReal.ofReal (liftDecay b.1 z)) :=
    (measurable_of_countable (fun β : lattice l => ENNReal.ofReal (liftDecay β z))).comp
      measurable_fst
  rw [liftBridgeMeasure, lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const, measure_univ, mul_one, lintegral_count]
  exact hS (endpointDiff z)

private theorem moment_integral_enorm {p : ℕ} (hp : 1 ≤ p) {S M : ℝ}
    (hS : ∀ x : Plane, ∑' β : lattice l,
      ENNReal.ofReal (Real.exp (-‖x - β‖ ^ 2 / 4)) ≤ ENNReal.ofReal S)
    [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsRegularWhiteNoise l ξ P) (s t : ℝ) (α : List (Fin 4)) (z : Fin 4 → ℝ)
    (hM : ∀ b : LiftBridge l, ∫⁻ ω,
      ENNReal.ofReal (|liftJet η d v ξ s t α z ω b / liftDecay b.1 z|) ^ p ∂P ≤
      ENNReal.ofReal M) :
    (∫⁻ ω, (∫⁻ b, ‖liftJet η d v ξ s t α z ω b‖ₑ ∂liftBridgeMeasure l) ^ p ∂P) ≤
      ENNReal.ofReal S ^ p * ENNReal.ofReal M := by
  let w (b : LiftBridge l) := liftDecay b.1 z
  let F (q : Ω × LiftBridge l) := ENNReal.ofReal (|liftJet η d v ξ s t α z q.1 q.2 / w q.2|)
  have hw : Measurable w := (measurable_of_countable (fun β : lattice l => liftDecay β z)).comp
    measurable_fst
  have hm := (measurable_liftJet η hd hv hl hξ.measurable_uncurry s t α).comp (measurable_prodMk_left (x := z))
  have hF : Measurable F := (continuous_abs.measurable.comp (hm.div (hw.comp measurable_snd))).ennreal_ofReal
  have h := lintegral_pow_weighted_average_le hw.ennreal_ofReal hF hp
    (lintegral_liftDecay_le hS z) hM
  have he (ω : Ω) (b : LiftBridge l) : ENNReal.ofReal (w b) * F (ω, b) =
      ‖liftJet η d v ξ s t α z ω b‖ₑ := by
    have hpos : 0 < w b := Real.exp_pos _
    dsimp only [F]
    rw [abs_div, abs_of_nonneg hpos.le, ← ENNReal.ofReal_mul hpos.le,
      mul_div_cancel₀ _ hpos.ne', ← Real.norm_eq_abs, ofReal_norm]
  simpa only [he] using h

private theorem ae_averagedJet_increment [IsProbabilityMeasure P]
    (h1 : RegularDeriv.Stmt) (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsRegularWhiteNoise l ξ P) (s t : ℝ) (α : List (Fin 4))
    (i : Fin 4) (z : Fin 4 → ℝ) (r : ℝ)
    (h₀ : Integrable (fun q : Ω × LiftBridge l => liftJet η d v ξ s t α z q.1 q.2)
      (P.prod (liftBridgeMeasure l)))
    (h₁ : Integrable (fun q : Ω × LiftBridge l =>
      liftJet η d v ξ s t α (z + r • Pi.single i (1 : ℝ)) q.1 q.2) (P.prod (liftBridgeMeasure l)))
    {D : ℝ≥0∞} (hD : D ≠ ∞)
    (hbound : ∀ x : Fin 4 → ℝ, ∫⁻ q : Ω × LiftBridge l,
      ‖liftJet η d v ξ s t (i :: α) x q.1 q.2‖ₑ ∂P.prod (liftBridgeMeasure l) ≤ D) :
    ∀ᵐ ω ∂P, averagedJet η d v ξ s t α (z + r • Pi.single i (1 : ℝ)) ω - averagedJet η d v ξ s t α z ω =
      ∫ θ in 0..r, averagedJet η d v ξ s t (i :: α) (z + θ • Pi.single i (1 : ℝ)) ω := by
  let β := i :: α
  have hm := measurable_liftJet η hd hv hl hξ.measurable_uncurry s t
  have hmf (x : Fin 4 → ℝ) : Measurable (Function.uncurry (liftJet η d v ξ s t α x)) := by
    unfold Function.uncurry
    exact measurable_liftJet_at η hd hv hl hξ.measurable_uncurry s t α x
  let tmap (θ : ℝ) : Fin 4 → ℝ := z + θ • Pi.single i (1 : ℝ)
  have hpar : Measurable tmap := measurable_const.add (measurable_id.smul_const _)
  let reorder (q : ℝ × (Ω × LiftBridge l)) := (tmap q.1, q.2)
  have hmap : Measurable reorder := (hpar.comp measurable_fst).prodMk measurable_snd
  have hmg : Measurable (fun q : ℝ × (Ω × LiftBridge l) =>
      liftJet η d v ξ s t β (tmap q.1) q.2.1 q.2.2) := by
    change Measurable ((fun q : (Fin 4 → ℝ) × (Ω × LiftBridge l) =>
      liftJet η d v ξ s t β q.1 q.2.1 q.2.2) ∘ reorder)
    exact (hm β).comp hmap
  have hseg (b : LiftBridge l) : ∀ᵐ ω ∂P,
      liftJet η d v ξ s t α (z + r • Pi.single i (1 : ℝ)) ω b - liftJet η d v ξ s t α z ω b =
        ∫ θ in 0..r, liftJet η d v ξ s t β (z + θ • Pi.single i (1 : ℝ)) ω b := by
    filter_upwards [ae_contDiff_liftedIntegrand h1 hξ η hd hv hl s t b.1 b.2] with ω hω
    unfold liftJet β
    exact jetField_increment _ (b.2, ω) hω α i z r
  unfold averagedJet
  exact ae_integral_increment (μ := liftBridgeMeasure l) (P := P)
    (F₀ := liftJet η d v ξ s t α z) (F₁ := liftJet η d v ξ s t α (tmap r))
    (G := fun θ b ω => liftJet η d v ξ s t β (tmap θ) ω b)
    (hmf z) (hmf (tmap r)) h₀ h₁ hmg hD (fun θ : ℝ => hbound (tmap θ)) hseg

/-- Uniform moments and increments of the averaged jets, with integrability on the
joint space whenever the derivative order is within the prescribed range. -/
theorem exists_averagedJet_bound (h1 : RegularDeriv.Stmt) (h3 : ProfileDerivBound.Stmt)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hl : 0 < l.toReal) (j : ℕ) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (V : ℝ) :
    ∃ C : ℕ → ℝ, (∀ p, 0 ≤ C p) ∧ ∀ {v : ℝ}, 0 ≤ v → v ≤ V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ s t : ℝ, τ₀ ≤ t - s → t - s ≤ 1 →
      (∀ α : List (Fin 4), α.length ≤ j → ∀ z, ∀ p : ℕ, 1 ≤ p →
        ∫⁻ ω, ENNReal.ofReal (|averagedJet η d v ξ s t α z ω|) ^ p ∂P ≤
          ENNReal.ofReal (C p)) ∧
      (∀ α : List (Fin 4), α.length < j → ∀ i z r, ∀ᵐ ω ∂P,
        averagedJet η d v ξ s t α (z + r • Pi.single i (1 : ℝ)) ω - averagedJet η d v ξ s t α z ω =
          ∫ θ in 0..r, averagedJet η d v ξ s t (i :: α) (z + θ • Pi.single i (1 : ℝ)) ω) ∧
      (∀ z, Integrable (fun q : Ω × LiftBridge l => liftJet η d v ξ s t [] z q.1 q.2)
        (P.prod (liftBridgeMeasure l))) := by
  have hl' : 0 < l := ENNReal.toReal_pos_iff.mp hl |>.1
  obtain ⟨S, hS₀, hS⟩ := exists_liftDecay_sum_bound hl
  choose M hM₀ hM using fun p => exists_normalized_liftMoment (l := l)
    h1 h3 η hd hl' j p hτ₀ V
  refine ⟨fun p => S ^ p * M p, fun p => mul_nonneg (pow_nonneg hS₀ _) (hM₀ p), ?_⟩
  intro v hv hV Ω _ P _ ξ hξ s t hτ hτ₁
  have hm' := measurable_liftJet_at η hd hv hl' hξ.measurable_uncurry s t
  have hp (α : List (Fin 4)) (hα : α.length ≤ j) (z : Fin 4 → ℝ) (p : ℕ) (hp : 1 ≤ p) :=
    moment_integral_enorm hp hS η hd hv hl' hξ s t α z
      (fun b => hM p hv hV P ξ hξ s t hτ hτ₁ b.1 b.2 z α hα)
  have hL1 (α : List (Fin 4)) (hα : α.length ≤ j) (z : Fin 4 → ℝ) :
      ∫⁻ q : Ω × LiftBridge l, ‖liftJet η d v ξ s t α z q.1 q.2‖ₑ ∂P.prod (liftBridgeMeasure l) ≤
        ENNReal.ofReal (S * M 1) := by
    rw [lintegral_prod _ (hm' α z).enorm.aemeasurable]
    simpa only [pow_one, ENNReal.ofReal_mul hS₀] using hp α hα z 1 le_rfl
  have hint (α : List (Fin 4)) (hα : α.length ≤ j) (z : Fin 4 → ℝ) :
      Integrable (fun q : Ω × LiftBridge l => liftJet η d v ξ s t α z q.1 q.2)
        (P.prod (liftBridgeMeasure l)) :=
    ⟨(hm' α z).aestronglyMeasurable,
      (hL1 α hα z).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨?_, ?_, hint [] (Nat.zero_le _)⟩
  · intro α hα z p hpos
    calc
      _ ≤ ∫⁻ ω, (∫⁻ b, ‖liftJet η d v ξ s t α z ω b‖ₑ ∂liftBridgeMeasure l) ^ p ∂P := by
        apply lintegral_mono
        intro ω
        refine pow_le_pow_left' ?_ _
        rw [← Real.norm_eq_abs, ofReal_norm]
        exact enorm_integral_le_lintegral_enorm _
      _ ≤ _ := by
        simpa only [ENNReal.ofReal_mul (pow_nonneg hS₀ _), ENNReal.ofReal_pow hS₀] using
          hp α hα z p hpos
  · intro α hα i z r
    have hlen : (i :: α).length ≤ j := Nat.succ_le_of_lt hα
    exact ae_averagedJet_increment h1 η hd hv hl' hξ s t α i z r
      (hint α hα.le z) (hint α hα.le (z + r • Pi.single i (1 : ℝ)))
      (D := ENNReal.ofReal (S * M 1)) ENNReal.ofReal_ne_top
      (hL1 (i :: α) hlen)

omit [MeasurableSpace Ω] in
/-- The zeroth averaged jet is nonnegative. -/
theorem averagedJet_nil_nonneg (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    {s t : ℝ} (hst : s < t) (z : Fin 4 → ℝ) (ω : Ω) :
    0 ≤ averagedJet η d v ξ s t [] z ω := by
  apply integral_nonneg
  intro b
  simp only [liftJet, jetField, liftedIntegrand, heatKernel]
  have ht := sub_pos.mpr hst
  positivity

private theorem lintegral_liftJet_nil_eq (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) {s t : ℝ}
    (hst : s < t) (z : Fin 4 → ℝ) (ω : Ω) :
    (∫⁻ b, ENNReal.ofReal (liftJet η d v ξ s t [] z ω b) ∂liftBridgeMeasure l) =
      torusKernel η d v ξ s t (endpoints z) ω := by
  have hm' := measurable_liftJet_at η hd hv hl hξ s t [] z
  have hm : Measurable (fun b : LiftBridge l => liftJet η d v ξ s t [] z ω b) := by
    change Measurable ((fun p : Ω × LiftBridge l => liftJet η d v ξ s t [] z p.1 p.2) ∘ Prod.mk ω)
    exact hm'.comp (measurable_prodMk_left (x := ω))
  rw [liftBridgeMeasure, lintegral_prod _ hm.ennreal_ofReal.aemeasurable, lintegral_count]
  unfold torusKernel
  apply tsum_congr
  intro β
  let x := (endpoints z).1 + (β : Plane)
  let y := (endpoints z).2
  have he : endpointDiff z - (β : Plane) = y - x := by
    simp only [endpointDiff_apply, x, y, sub_add_eq_sub_sub]
  have hheat : 0 ≤ heatKernel (t - s) (y - x) := by
    unfold heatKernel
    have := sub_pos.mpr hst
    positivity
  have hh (b : C(unitInterval, Plane)) :
      ENNReal.ofReal (liftJet η d v ξ s t [] z ω (β, b)) =
        ENNReal.ofReal (heatKernel (t - s) (y - x)) *
          ENNReal.ofReal (weight η d v ξ (Icc s t) (bridgePath s t x y b) ω) := by
    simp only [liftJet, jetField, liftedIntegrand, liftedProfile, weight, he, x, y,
      ENNReal.ofReal_mul hheat]
  change (∫⁻ b, ENNReal.ofReal (liftJet η d v ξ s t [] z ω (β, b)) ∂stdBridge) =
    transitionKernel η d v ξ (Icc s t) s t x y ω
  rw [kernel_stdBridge hd hv hl hξ]
  simp_rw [hh]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The zeroth averaged jet is the real representative of the raw kernel. -/
theorem ae_ofReal_averagedJet_nil [IsProbabilityMeasure P]
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) (z : Fin 4 → ℝ)
    (hint : Integrable (fun q : Ω × LiftBridge l => liftJet η d v ξ s t [] z q.1 q.2)
      (P.prod (liftBridgeMeasure l))) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (averagedJet η d v ξ s t [] z ω) =
      torusKernel η d v ξ s t (endpoints z) ω := by
  filter_upwards [hint.prod_right_ae] with ω hω
  have hpos (b : LiftBridge l) : 0 ≤ liftJet η d v ξ s t [] z ω b := by
    simp only [liftJet, jetField, liftedIntegrand, heatKernel]
    have ht := sub_pos.mpr hst
    positivity
  rw [averagedJet, ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ hpos)]
  exact lintegral_liftJet_nil_eq η hd hv hl hξ.measurable_uncurry hst z ω

end KPZ.Foundations.KernelProof
