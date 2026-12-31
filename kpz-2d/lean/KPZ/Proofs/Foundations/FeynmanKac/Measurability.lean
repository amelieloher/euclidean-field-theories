module

public import KPZ.Statements.Foundations.Regional
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Feynman–Kac kernels are jointly measurable

The kernels of Lemma 8.4. The product of `n` bridges from `(0, x_i)` to `(t, y_i)` is the image of
the product of standard bridges under `b ↦ (bridgePath 0 t (x i) (y i) (b i))ᵢ`
(`Measure.pi_map_pi`); the integrand is jointly measurable in `(t, x, y, b, r)`, so are its
interval integral in `r` (a parametric integral, no integrability needed) and its `∫⁻` over the
fixed finite measure `∏ stdBridge`.
-/

open MeasureTheory ProbabilityTheory KPZ
open scoped unitInterval ENNReal

namespace KPZ.Foundations

namespace FeynmanKac

/-- A parametric interval integral `∫_{a p}^{b p} f(p, r) dr` of a jointly measurable function is
measurable in the parameter. No integrability is needed (the Bochner junk value is `0`). -/
public theorem measurable_intervalIntegral {α : Type*} [MeasurableSpace α] {f : α × ℝ → ℝ}
    (hf : Measurable f) {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun p => ∫ r in a p..b p, f (p, r) := by
  have h1 : ∀ {a b : α → ℝ}, Measurable a → Measurable b →
      Measurable fun p => ∫ r in Set.Ioc (a p) (b p), f (p, r) := by
    intro a b ha hb
    have hS : MeasurableSet {q : α × ℝ | a q.1 < q.2 ∧ q.2 ≤ b q.1} :=
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have := ((hf.indicator hS).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
    convert this using 2 with p
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases h : a p < r ∧ r ≤ b p <;> simp [Set.indicator, h]
  exact (h1 ha hb).sub (h1 hb ha)

/-- The parameters `(t, x, y)` of the bridges of `n` particles. -/
public abbrev Params (n : ℕ) : Type := ℝ × (Fin n → Plane) × (Fin n → Plane)

/-- The `i`-th bridge path of `bridgePath 0 t (x i) (y i) (b i)` is jointly measurable in
`(t, x, y, b, r)`. -/
public theorem measurable_eval_bridge (n : ℕ) (i : Fin n) :
    Measurable fun q : (Params n × (Fin n → C(I, Plane))) × ℝ =>
      bridgePath 0 q.1.1.1 (q.1.1.2.1 i) (q.1.1.2.2 i) (q.1.2 i) q.2 := by
  have hθ : Measurable fun q : (Params n × (Fin n → C(I, Plane))) × ℝ =>
      (Set.projIcc (0:ℝ) 1 zero_le_one ((q.2 - 0) / (q.1.1.1 - 0)) : I) :=
    continuous_projIcc.measurable.comp (by fun_prop)
  have hb : Measurable fun q : (Params n × (Fin n → C(I, Plane))) × ℝ =>
      q.1.2 i (Set.projIcc (0:ℝ) 1 zero_le_one ((q.2 - 0) / (q.1.1.1 - 0))) :=
    (continuous_eval.measurable (α := C(I, Plane) × I)).comp
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk hθ)
  simp only [bridgePath, ContinuousMap.coe_mk]
  have hx : Measurable fun q : (Params n × (Fin n → C(I, Plane))) × ℝ => q.1.1.2.1 i :=
    (measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hy : Measurable fun q : (Params n × (Fin n → C(I, Plane))) × ℝ => q.1.1.2.2 i :=
    (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have ht : Measurable fun q : (Params n × (Fin n → C(I, Plane))) × ℝ => q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  exact (hx.add ((measurable_subtype_coe.comp hθ).smul (hy.sub hx))).add
    ((ht.sub measurable_const).sqrt.smul hb)

/-- The potential along a family of `n` paths is jointly measurable in the paths and the time. -/
public theorem measurable_potential_path {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V) :
    Measurable fun q : (Fin n → Path) × ℝ => V fun i => q.1 i q.2 := by
  refine hV.comp (Measurable.of_eval fun i => ?_)
  have h : Measurable fun p : Path × ℝ => p.1 p.2 :=
    (continuous_eval : Continuous fun p : Path × ℝ => p.1 p.2).measurable
  have h2 : Measurable fun q : (Fin n → Path) × ℝ => q.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  exact h.comp (h2.prodMk measurable_snd)

/-- The integral `∫_0^t V(X_r) dr` is measurable in the paths `X`. -/
public theorem measurable_pathIntegral {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (t : ℝ) : Measurable fun X : Fin n → Path => ∫ r in (0 : ℝ)..t, V fun i => X i r :=
  measurable_intervalIntegral (measurable_potential_path hV) measurable_const measurable_const

/-- The product of `n` bridges is the image of the product of standard bridges. -/
public theorem lintegral_pi_bridge {n : ℕ} (s t : ℝ) (x y : Fin n → Plane)
    {F : (Fin n → Path) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F X ∂Measure.pi (fun i => bridge s t (x i) (y i)) =
      ∫⁻ b, F (fun i => bridgePath s t (x i) (y i) (b i))
        ∂Measure.pi fun _ : Fin n => KPZ.stdBridge := by
  have hB : ∀ i, Measurable (bridgePath s t (x i) (y i)) := fun i =>
    (Measurability.measurable_bridgePath s t).comp
      ((measurable_const (a := (x i, y i))).prodMk measurable_id)
  have hmap : Measure.pi (fun i => bridge s t (x i) (y i)) =
      (Measure.pi fun _ : Fin n => KPZ.stdBridge).map
        (fun b i => bridgePath s t (x i) (y i) (b i)) :=
    (Measure.pi_map_pi fun i => (hB i).aemeasurable).symm
  have hM : Measurable fun b : Fin n → C(I, Plane) => fun i => bridgePath s t (x i) (y i) (b i) :=
    Measurable.of_eval fun i => (hB i).comp (measurable_pi_apply i)
  rw [hmap, lintegral_map hF hM]

/-- The kernel as an integral over the product of the standard bridges. -/
public theorem feynmanKacKernel_eq {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (α : Fin n → Plane) (t : ℝ) (x y : Fin n → Plane) :
    feynmanKacKernel V α t x y =
      (∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) *
        ∫⁻ b, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t,
          V fun i => bridgePath 0 t (x i) (y i) (b i) r))
          ∂Measure.pi fun _ : Fin n => KPZ.stdBridge := by
  unfold feynmanKacKernel
  congr 1
  exact lintegral_pi_bridge 0 t x y (F := fun X : Fin n → Path =>
    ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, V fun i => X i r)))
    (measurable_pathIntegral hV t).exp.ennreal_ofReal

end FeynmanKac

/-- **Feynman–Kac kernels are jointly measurable.** -/
public theorem feynmanKacMeasurability : FeynmanKacMeasurability.Stmt := by
  intro n V hV
  have hf : Measurable fun u : (FeynmanKac.Params n × (Fin n → C(I, Plane))) × ℝ =>
      V fun i => bridgePath 0 u.1.1.1 (u.1.1.2.1 i) (u.1.1.2.2 i) (u.1.2 i) u.2 :=
    hV.comp (Measurable.of_eval fun i => FeynmanKac.measurable_eval_bridge n i)
  have hH : Measurable fun q : FeynmanKac.Params n × (Fin n → C(I, Plane)) =>
      ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..q.1.1,
        V fun i => bridgePath 0 q.1.1 (q.1.2.1 i) (q.1.2.2 i) (q.2 i) r)) :=
    (FeynmanKac.measurable_intervalIntegral hf measurable_const
      (measurable_fst.comp measurable_fst)).exp.ennreal_ofReal
  have hL : Measurable fun q : FeynmanKac.Params n => ∫⁻ b, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..q.1,
      V fun i => bridgePath 0 q.1 (q.2.1 i) (q.2.2 i) (b i) r))
        ∂Measure.pi fun _ : Fin n => KPZ.stdBridge := hH.lintegral_prod_right'
  have hτ : Measurable fun p : (ℝ × (Fin n → Plane)) × ((Fin n → Plane) × (Fin n → Plane)) =>
      ((p.1.1, p.2.1, p.2.2) : FeynmanKac.Params n) := by fun_prop
  have hQ : Measurable fun p : (ℝ × (Fin n → Plane)) × ((Fin n → Plane) × (Fin n → Plane)) =>
      ∏ i, ENNReal.ofReal (heatKernel p.1.1 (p.2.2 i - p.2.1 i - p.1.1 • p.1.2 i)) := by
    refine Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  have h := hQ.mul (hL.comp hτ)
  have hk : (fun p : (ℝ × (Fin n → Plane)) × ((Fin n → Plane) × (Fin n → Plane)) =>
      feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2) = _ :=
    funext fun p => FeynmanKac.feynmanKacKernel_eq hV p.1.2 p.1.1 p.2.1 p.2.2
  rw [hk]
  exact h
