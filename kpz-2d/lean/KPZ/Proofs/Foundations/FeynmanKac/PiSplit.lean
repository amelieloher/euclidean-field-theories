module

public import KPZ.Proofs.Foundations.FeynmanKac.PairLaw
import Mathlib.MeasureTheory.Integral.Pi
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.FeynmanKac.Measurability

/-!
# Splitting `n` independent bridges at an intermediate time

The `n`-fold version of `BridgeSplit` (Section 8.2): the pair of clamped halves of the
product of `n` bridges is the mixture, over the joining points `z ∈ (ℝ²)ⁿ` with the product
density, of the product of the independent subbridges.  From `pair_law` by `Measure.pi_eq` on
boxes and Fubini for `Measure.pi` (`lintegral_fin_prod`).
-/

open MeasureTheory ProbabilityTheory KPZ
open scoped ENNReal

namespace KPZ.Foundations.FeynmanKac

/-- Fubini for a finite product of functions of one coordinate each, in `[0, ∞]`. -/
public theorem lintegral_fin_prod {n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Fin n → Measure E} [∀ i, SigmaFinite (μ i)] (f : Fin n → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    calc
      _ = ∫⁻ x : E × (Fin n → E), f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
          ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f (Fin.succ i) x ∂(μ i.succ) := by
        rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin n → E => ∏ i, f i.succ (x i))
          (hf 0).aemeasurable
          (Finset.measurable_prod _
            fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
          ih (fun i => f i.succ) (fun i => hf _)]
      _ = ∏ i, ∫⁻ x, f i x ∂μ i := by rw [Fin.prod_univ_succ]

/-- The product density of the joining points of `n` bridges. -/
@[expose] public noncomputable def joinDensityPi {n : ℕ} (s r t : ℝ) (x y z : Fin n → Plane) :
    ℝ≥0∞ :=
  ∏ i, joinDensity s r t (x i) (y i) (z i)

/-- The `n`-fold map from joining points and standard bridge pairs to the pairs of subbridges. -/
@[expose] public noncomputable def halvesPi {n : ℕ} (s r t : ℝ) (x y : Fin n → Plane)
    (p : (Fin n → Plane) × (Fin n → C(unitInterval, Plane) × C(unitInterval, Plane))) :
    Fin n → Path × Path :=
  fun i => halves s r t (x i) (y i) (p.1 i, p.2 i)

public theorem measurable_joinDensityPi {n : ℕ} (s r t : ℝ) (x y : Fin n → Plane) :
    Measurable (joinDensityPi s r t x y) :=
  Finset.measurable_prod _ fun i _ => (measurable_joinDensity s r t (x i) (y i)).comp
    (measurable_pi_apply i)

public theorem measurable_halvesPi {n : ℕ} (s r t : ℝ) (x y : Fin n → Plane) :
    Measurable (halvesPi s r t x y) :=
  Measurable.of_eval fun i => (measurable_halves s r t (x i) (y i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

/-- The law of the pairs of clamped halves of `n` independent bridges. -/
public theorem pi_pair_law {n : ℕ} {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (x y : Fin n → Plane) :
    Measure.pi (fun i => (bridge s t (x i) (y i)).map
        (fun X => (Path.clamp s r X, Path.clamp r t X))) =
      (((volume : Measure (Fin n → Plane)).withDensity (joinDensityPi s r t x y)).prod
        (Measure.pi fun _ : Fin n => stdBridge.prod stdBridge)).map (halvesPi s r t x y) := by
  refine Measure.pi_eq fun A hA => ?_
  have hAm : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
  have hpre := measurable_halvesPi s r t x y hAm
  have hm : ∀ i, Measurable fun w : Plane => (stdBridge.prod stdBridge)
      ((fun b => halves s r t (x i) (y i) (w, b)) ⁻¹' A i) := fun i =>
    measurable_measure_prodMk_left ((measurable_halves s r t (x i) (y i)) (hA i))
  have hset : ∀ z : Fin n → Plane,
      Prod.mk z ⁻¹' (halvesPi s r t x y ⁻¹' Set.univ.pi A) =
        Set.univ.pi fun i => (fun b => halves s r t (x i) (y i) (z i, b)) ⁻¹' A i := by
    intro z
    ext b
    simp [halvesPi, Set.mem_pi]
  rw [Measure.map_apply (measurable_halvesPi s r t x y) hAm, Measure.prod_apply hpre,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_joinDensityPi s r t x y)
      (measurable_measure_prodMk_left hpre)]
  simp_rw [hset, Measure.pi_pi]
  have : ∀ z : Fin n → Plane, (joinDensityPi s r t x y * fun z : Fin n → Plane =>
      ∏ i, (stdBridge.prod stdBridge)
        ((fun b => halves s r t (x i) (y i) (z i, b)) ⁻¹' A i)) z =
      ∏ i, (joinDensity s r t (x i) (y i) (z i) * (stdBridge.prod stdBridge)
        ((fun b => halves s r t (x i) (y i) (z i, b)) ⁻¹' A i)) := fun z => by
    simp only [Pi.mul_apply, joinDensityPi, Finset.prod_mul_distrib]
  simp_rw [this]
  rw [volume_pi, lintegral_fin_prod (μ := fun _ => (volume : Measure Plane))
    (fun i w => joinDensity s r t (x i) (y i) w * (stdBridge.prod stdBridge)
      ((fun b => halves s r t (x i) (y i) (w, b)) ⁻¹' A i))
    (fun i => (measurable_joinDensity s r t (x i) (y i)).mul (hm i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pair_law hsr hrt, Measure.map_apply (measurable_halves s r t (x i) (y i)) (hA i),
    Measure.prod_apply (measurable_halves s r t (x i) (y i) (hA i)),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_joinDensity s r t (x i) (y i))
      (measurable_measure_prodMk_left (measurable_halves s r t (x i) (y i) (hA i)))]
  rfl

/-- **Splitting `n` bridges at an intermediate time**: the `n`-fold version of `BridgeSplit`. -/
public theorem piSplit {n : ℕ} {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Fin n → Plane)
    {F₁ F₂ : (Fin n → Path) → ℝ≥0∞} (h₁ : Measurable F₁) (h₂ : Measurable F₂) :
    ∫⁻ X, F₁ (fun i => Path.clamp s r (X i)) * F₂ (fun i => Path.clamp r t (X i))
        ∂Measure.pi (fun i => bridge s t (x i) (y i)) =
      ∫⁻ z, joinDensityPi s r t x y z *
        ((∫⁻ X, F₁ X ∂Measure.pi (fun i => bridge s r (x i) (z i))) *
          ∫⁻ X, F₂ X ∂Measure.pi (fun i => bridge r t (z i) (y i))) := by
  let G : (Fin n → Path × Path) → ℝ≥0∞ := fun q => F₁ (fun i => (q i).1) * F₂ (fun i => (q i).2)
  have hG : Measurable G :=
    (h₁.comp (Measurable.of_eval fun i => (measurable_fst.comp (measurable_pi_apply i)))).mul
      (h₂.comp (Measurable.of_eval fun i => (measurable_snd.comp (measurable_pi_apply i))))
  have hΘ : Measurable fun X : Path => (Path.clamp s r X, Path.clamp r t X) :=
    (ContinuousMap.measurable_iff_eval.2 fun u =>
      ContinuousMap.measurable_eval (max s (min r u))).prodMk
      (ContinuousMap.measurable_iff_eval.2 fun u =>
        ContinuousMap.measurable_eval (max r (min t u)))
  have hΘ' : Measurable fun X : Fin n → Path =>
      fun i => (Path.clamp s r (X i), Path.clamp r t (X i)) :=
    Measurable.of_eval fun i => hΘ.comp (measurable_pi_apply i)
  have step1 : ∫⁻ X, F₁ (fun i => Path.clamp s r (X i)) * F₂ (fun i => Path.clamp r t (X i))
        ∂Measure.pi (fun i => bridge s t (x i) (y i)) =
      ∫⁻ q, G q ∂Measure.pi (fun i => (bridge s t (x i) (y i)).map
        (fun X => (Path.clamp s r X, Path.clamp r t X))) := by
    rw [← Measure.pi_map_pi fun _ => hΘ.aemeasurable, lintegral_map hG hΘ']
  rw [step1, pi_pair_law hsr hrt x y, lintegral_map hG (measurable_halvesPi s r t x y)]
  have hGΦ : Measurable fun a => G (halvesPi s r t x y a) := hG.comp (measurable_halvesPi s r t x y)
  have hbr : ∀ (a b : ℝ) (u v : Fin n → Plane), Measurable fun c : Fin n → C(unitInterval, Plane) =>
      fun i => bridgePath a b (u i) (v i) (c i) := fun a b u v =>
    Measurable.of_eval fun i => ((Measurability.measurable_bridgePath a b).comp
      ((measurable_const (a := (u i, v i))).prodMk measurable_id)).comp (measurable_pi_apply i)
  have inner : ∀ z : Fin n → Plane,
      ∫⁻ b, G (halvesPi s r t x y (z, b)) ∂Measure.pi (fun _ : Fin n => stdBridge.prod stdBridge) =
        (∫⁻ X, F₁ X ∂Measure.pi (fun i => bridge s r (x i) (z i))) *
          ∫⁻ X, F₂ X ∂Measure.pi (fun i => bridge r t (z i) (y i)) := by
    intro z
    rw [lintegral_pi_bridge s r x z h₁, lintegral_pi_bridge r t z y h₂]
    have hmp := measurePreserving_arrowProdEquivProdArrow C(unitInterval, Plane)
      C(unitInterval, Plane) (Fin n) (fun _ => stdBridge) (fun _ => stdBridge)
    let H : (Fin n → C(unitInterval, Plane)) × (Fin n → C(unitInterval, Plane)) → ℝ≥0∞ :=
      fun c => F₁ (fun i => bridgePath s r (x i) (z i) (c.1 i)) *
        F₂ (fun i => bridgePath r t (z i) (y i) (c.2 i))
    have hH : Measurable H :=
      (h₁.comp ((hbr s r x z).comp measurable_fst)).mul (h₂.comp ((hbr r t z y).comp measurable_snd))
    have := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) H
    have hprod := lintegral_prod_mul (μ := Measure.pi fun _ : Fin n => (stdBridge : Measure C(unitInterval, Plane)))
      (ν := Measure.pi fun _ : Fin n => (stdBridge : Measure C(unitInterval, Plane)))
      (f := fun b : Fin n → C(unitInterval, Plane) => F₁ fun i => bridgePath s r (x i) (z i) (b i))
      (g := fun b : Fin n → C(unitInterval, Plane) => F₂ fun i => bridgePath r t (z i) (y i) (b i))
      (h₁.comp (hbr s r x z)).aemeasurable (h₂.comp (hbr r t z y)).aemeasurable
    exact this.trans hprod
  rw [lintegral_prod _ hGΦ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_joinDensityPi s r t x y)
      hGΦ.lintegral_prod_right']
  exact lintegral_congr fun z => by simp only [Pi.mul_apply, inner z]

end KPZ.Foundations.FeynmanKac
