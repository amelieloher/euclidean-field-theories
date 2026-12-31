module

public import SigmaModel.Proofs.Gap.RingEntropyStep.Mass
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Entropy of a marginal of a prescribed law (towards `GapRingEntropyStep`)

P2:L5868–5884 and L6048–6052. The entropy of a marginal is the mean log ratio; it is bounded
by the difference of two means of a conditional log density (the Jensen step), and each local
term of that density is small by the ratio estimate and the independence of separated sets.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapRingEntropyStep

open Gap

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

/-- A push-forward of a probability measure is one. -/
theorem isProbabilityMeasure_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

/-- The log density ratio of `Z` and `P`. -/
@[expose] noncomputable def lr (Z P : v.Sites) (z : v.Array) : ℝ :=
  lcd (v := v) Z P z - lcd (v := v) Z ∅ z

theorem logRatio_eq_lr (h : Increments v C c) (Z P : v.Sites) (z : v.Array) :
    v.logRatio Z P z = lr Z P z := by
  have hp : ∀ S : v.Sites, v.mass S z ≠ 0 := fun S => (mass_pos h S z).ne'
  unfold VertexLaw.logRatio VertexLaw.density lr lcd lm
  rw [Real.log_div (div_ne_zero (hp _) (hp _))
      (mul_ne_zero (div_ne_zero (hp _) (hp _)) (div_ne_zero (hp _) (hp _))),
    Real.log_mul (div_ne_zero (hp _) (hp _)) (div_ne_zero (hp _) (hp _)),
    Real.log_div (hp _) (hp _), Real.log_div (hp _) (hp _), Real.log_div (hp _) (hp _),
    Finset.union_empty]
  ring

theorem measurable_lr (h : Increments v C c) (Z P : v.Sites) : Measurable (lr (v := v) Z P) :=
  (measurable_lcd h _ _).sub (measurable_lcd h _ _)

theorem abs_lr_le (h : Increments v C c) {Z P : v.Sites} (hZP : Disjoint Z P) (z : v.Array) :
    |lr (v := v) Z P z| ≤ 2 * C * Z.card := by
  have h1 := abs_lcd_le h hZP z
  have h2 := abs_lcd_le h (Finset.disjoint_empty_right Z) z
  exact (abs_sub _ _).trans (by linarith)

theorem lr_congr {Z P : v.Sites} {q q' : v.Array} (hq : ∀ x ∈ Z ∪ P, q x = q' x) :
    lr (v := v) Z P q = lr (v := v) Z P q' := by
  unfold lr
  rw [lcd_congr hq, lcd_congr (Y := Z) (P := ∅) fun x hx => hq x (by
    rw [Finset.union_empty] at hx
    exact Finset.mem_union_left _ hx)]

/-- The entropy of the marginal on `Z` of a prescribed law is the mean log ratio. -/
theorem klDiv_marginal (h : Increments v C c) {Z P : v.Sites} (hZP : Disjoint Z P)
    (q : v.Array) :
    klDiv (marginal (v.given P q) Z) (marginal v.law Z) =
      ENNReal.ofReal (∫ z, lr Z P z ∂v.given P q) := by
  have := isProbabilityMeasure_given h P q
  have := isProbabilityMeasure_given h ∅ q
  have hcd := GapConditionalDensity.proof X v C c h.C_pos h.c_pos h.inc
  let ext : (Z → X) → v.Array := fun a x => if hx : x ∈ Z then a ⟨x, hx⟩ else q x
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases hx : x ∈ Z
    · simpa only [ext, dite_eq_left hx] using measurable_pi_apply (⟨x, hx⟩ : Z)
    · simp only [ext, dite_eq_right hx, measurable_const]
  let r : v.Array → (Z → X) := fun z x => z x
  have hr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hπ := (((hcd.2.2 Z P hZP).2 q).2.2.2 : marginal (v.given P q) Z = _)
  have hρ := (((hcd.2.2 Z ∅ (Finset.disjoint_empty_right _)).2 q).2.2.2 :
    marginal (v.given ∅ q) Z = _)
  rw [law_eq_given q]
  set μ := marginal (v.given P q) Z with hμ
  set ν := marginal (v.given ∅ q) Z with hν
  have : IsProbabilityMeasure μ := isProbabilityMeasure_map' hr
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map' hr
  set g : (Z → X) → ℝ := fun a => lr Z P (ext a) with hg
  have hgm : Measurable g := (measurable_lr h Z P).comp hext
  have hμν : μ = ν.withDensity fun a => ENNReal.ofReal (Real.exp (g a)) := by
    have hm : ∀ S : v.Sites,
        Measurable fun a => ENNReal.ofReal (v.conditionalDensity Z S (ext a)) := fun S =>
      (((measurable_mass h (Z ∪ S)).comp hext).div
        ((measurable_mass h S).comp hext)).ennreal_ofReal
    rw [hπ, hρ, ← withDensity_mul _ (hm ∅) hgm.exp.ennreal_ofReal]
    congr 1
    funext a
    have hp : ∀ S : v.Sites, 0 < v.conditionalDensity Z S (ext a) := fun S =>
      div_pos (mass_pos h _ _) (mass_pos h _ _)
    change ENNReal.ofReal (v.conditionalDensity Z P (ext a)) =
      ENNReal.ofReal (v.conditionalDensity Z ∅ (ext a)) * ENNReal.ofReal (Real.exp (g a))
    rw [← ENNReal.ofReal_mul (hp ∅).le]
    congr 1
    simp only [hg, lr, ← log_conditionalDensity h]
    rw [Real.exp_sub, Real.exp_log (hp _), Real.exp_log (hp _),
      mul_div_cancel₀ _ (hp _).ne']
  have hac : μ ≪ ν := by
    rw [hμν]
    exact withDensity_absolutelyContinuous _ _
  have hllr : llr μ ν =ᵐ[μ] g := by
    have h1 : μ.rnDeriv ν =ᵐ[ν] fun a => ENNReal.ofReal (Real.exp (g a)) := by
      rw [hμν]
      exact Measure.rnDeriv_withDensity ν hgm.exp.ennreal_ofReal
    filter_upwards [hac.ae_le h1] with a ha
    rw [llr, ha, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hint : Integrable g μ :=
    integrable_of_abs_le hgm fun a => abs_lr_le h hZP _
  rw [klDiv_of_ac_of_integrable hac (hint.congr hllr.symm), integral_congr_ae hllr,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  congr 1
  rw [hμ, marginal, integral_map hr.aemeasurable hgm.aestronglyMeasurable]
  change (∫ z, g (r z) ∂v.given P q) = _
  have hgr : Measurable fun z => g (r z) := hgm.comp hr
  rw [integral_given_weight h P q hgr, integral_given_weight h P q (measurable_lr h Z P)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ * g (r (probPatch P q x)) = _ * lr Z P (probPatch P q x)
  have : g (r (probPatch P q x)) = lr Z P (probPatch P q x) := by
    refine lr_congr fun i hi => ?_
    by_cases hiZ : i ∈ Z
    · simp only [ext, r, dite_eq_left hiZ]
    · have hiP : i ∈ P := (Finset.mem_union.mp hi).resolve_left hiZ
      simp [ext, hiZ, probPatch, hiP]
  rw [this]

/-- Replacing a prescribed law by the free law on a window where the log ratio is small. -/
theorem abs_integral_given_sub_law (h : Increments v C c) {W P : v.Sites} (hWP : Disjoint W P)
    (q : v.Array) {ε : ℝ} (hε : ∀ z, |lr (v := v) W P z| ≤ ε) {f : v.Array → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (hfW : ∀ z z' : v.Array, (∀ x ∈ W, z x = z' x) → f z = f z') :
    |(∫ z, f z ∂v.given P q) - ∫ z, f z ∂v.law| ≤ M * (Real.exp ε - 1) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε q)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM q)
  have hm := Prescribed.measurable_patch_right (X := fun _ : Site v.w v.w => X) P q
  have hdis : ∀ (x : v.Array), ∀ i ∈ W, probPatch P q x i = x i := fun x i hi => by
    simp [probPatch, Finset.disjoint_left.mp hWP hi]
  set d : v.Array → ℝ := fun x => Real.exp (lcd (v := v) W ∅ x) with hd
  have hdm : Measurable d := (measurable_lcd h _ _).exp
  have hdle : ∀ x, |d x| ≤ Real.exp (C * W.card) := fun x => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans (abs_lcd_le h (Finset.disjoint_empty_right _) x)
  have hπ : (∫ z, f z ∂v.given P q) =
      ∫ x, d x * f x * Real.exp (lr W P (probPatch P q x)) ∂baseArray v := by
    rw [integral_given h (Finset.subset_union_right (s₁ := W)) q hf hM
      (fun z z' hz => hfW z z' fun x hx => hz x (Finset.mem_union_left _ hx)),
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    have h1 : v.mass P q = v.mass P (probPatch P q x) :=
      mass_congr P fun i hi => by simp [probPatch, hi]
    have h2 : lcd (v := v) W ∅ (probPatch P q x) = lcd (v := v) W ∅ x :=
      lcd_congr fun i hi => hdis x i (by simpa using hi)
    rw [hfW _ _ (hdis x), h1, hd]
    simp only
    rw [← h2, lr, ← exp_lm h (W ∪ P), ← exp_lm h P, mul_right_comm, ← Real.exp_add,
      add_sub_cancel, lcd, Real.exp_sub]
    ring
  have hρ : (∫ z, f z ∂v.law) = ∫ x, d x * f x ∂baseArray v := by
    rw [integral_law h W q hf hM hfW, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hd, lcd, Finset.union_empty]
    rw [Real.exp_sub, exp_lm h, exp_lm h, mass_congr (∅ : v.Sites) (q := x) (q' := q)
      (by simp)]
    ring
  have hd1 : (∫ x, d x ∂baseArray v) = 1 := by
    have h1 := integral_law h W q (f := fun _ => (1 : ℝ)) measurable_const (M := 1)
      (by simp) (by simp)
    have := isProbabilityMeasure_law h
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
    have h2 : ∀ x, d x = v.mass W x / v.mass ∅ q := fun x => by
      simp only [hd, lcd, Finset.union_empty]
      rw [Real.exp_sub, exp_lm h, exp_lm h, mass_congr (∅ : v.Sites) (q := x) (q' := q)
        (by simp)]
    simp only [h2, integral_div]
    exact h1.symm
  have hdint : Integrable d (baseArray v) := integrable_of_abs_le hdm hdle
  have hdf : Integrable (fun x => d x * f x) (baseArray v) :=
    hdint.mul_bdd hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hdfe : Integrable (fun x => d x * f x * Real.exp (lr W P (probPatch P q x)))
      (baseArray v) := by
    refine hdf.mul_bdd (c := Real.exp ε) ((measurable_lr h W P).comp hm).exp.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact (le_abs_self _).trans (hε _)
  have hexp : ∀ t : ℝ, |t| ≤ ε → |Real.exp t - 1| ≤ Real.exp ε - 1 := by
    intro t ht
    have h1 := abs_le.mp ht
    have h2 : Real.exp t ≤ Real.exp ε := Real.exp_le_exp.mpr h1.2
    have h3 : Real.exp (-ε) ≤ Real.exp t := Real.exp_le_exp.mpr h1.1
    have h4 := Real.add_one_le_exp ε
    have h5 := Real.add_one_le_exp (-ε)
    have h6 : 2 ≤ Real.exp ε + Real.exp (-ε) := by linarith
    rw [abs_le]
    constructor <;> linarith
  rw [hπ, hρ, ← integral_sub hdfe hdf]
  calc |∫ x, d x * f x * Real.exp (lr W P (probPatch P q x)) - d x * f x ∂baseArray v|
      ≤ ∫ x, d x * (M * (Real.exp ε - 1)) ∂baseArray v := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hdint.mul_const _) (ae_of_all _ fun x => ?_)
        have h1 : d x * f x * Real.exp (lr W P (probPatch P q x)) - d x * f x =
            d x * (f x * (Real.exp (lr W P (probPatch P q x)) - 1)) := by ring
        rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _ : 0 < d x), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hM x) (hexp _ (hε _)) (abs_nonneg _) hM0) (Real.exp_pos _).le
    _ = M * (Real.exp ε - 1) := by rw [integral_mul_const, hd1, one_mul]

/-- The mean of the conditional log density over an independent copy outside `Y`. -/
theorem measurable_resampled (h : Increments v C c) (Y : v.Sites) {f : v.Array → ℝ}
    (hf : Measurable f) : Measurable fun z => ∫ u, f (probPatch Y z u) ∂v.law := by
  have := isProbabilityMeasure_law h
  have h1 : StronglyMeasurable fun p : v.Array × v.Array => f (probPatch Y p.1 p.2) :=
    (hf.comp (Prescribed.measurable_patch Y)).stronglyMeasurable
  exact (h1.integral_prod_right' (ν := v.law)).measurable

theorem abs_resampled_le (h : Increments v C c) (Y : v.Sites) {f : v.Array → ℝ} {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (z : v.Array) : |∫ u, f (probPatch Y z u) ∂v.law| ≤ M := by
  have := isProbabilityMeasure_law h
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun u => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  rw [Real.norm_eq_abs]
  exact hM _

/-- The Jensen step, P2:L5871–5874. -/
theorem integral_lr_le (h : Increments v C c) {Y P U : v.Sites} (hPU : P ⊆ U)
    (hYU : Disjoint Y U) (q : v.Array) :
    (∫ z, lr Y P z ∂v.given P q) ≤
      (∫ z, lcd (v := v) Y U z ∂v.given P q) -
        ∫ z, (∫ u, lcd (v := v) Y U (probPatch Y z u) ∂v.law) ∂v.given P q := by
  have := isProbabilityMeasure_given h P q
  have := isProbabilityMeasure_law h
  have hYP : Disjoint Y P := hYU.mono_right hPU
  have hm := Prescribed.measurable_patch_right (X := fun _ : Site v.w v.w => X) P q
  have hbP := abs_lcd_le h hYP
  have hbU := abs_lcd_le h hYU
  have hb0 := abs_lcd_le h (Finset.disjoint_empty_right Y)
  have hintP : Integrable (lcd (v := v) Y P) (v.given P q) :=
    integrable_of_abs_le (measurable_lcd h _ _) hbP
  have hintU : Integrable (lcd (v := v) Y U) (v.given P q) :=
    integrable_of_abs_le (measurable_lcd h _ _) hbU
  have hint0 : Integrable (lcd (v := v) Y ∅) (v.given P q) :=
    integrable_of_abs_le (measurable_lcd h _ _) hb0
  have hintR : Integrable (fun z => ∫ u, lcd (v := v) Y U (probPatch Y z u) ∂v.law)
      (v.given P q) :=
    integrable_of_abs_le (measurable_resampled h Y (measurable_lcd h _ _))
      (abs_resampled_le h Y hbU)
  -- first comparison: mean of `lcd Y P - lcd Y U` is nonpositive
  set e : v.Array → ℝ := fun z => Real.exp (lcd (v := v) Y P z - lcd (v := v) Y U z) with he
  have hem : Measurable e := ((measurable_lcd h _ _).sub (measurable_lcd h _ _)).exp
  have heb : ∀ z, |e z| ≤ Real.exp (C * Y.card + C * Y.card) := fun z => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 := abs_le.mp (hbP z)
    have h2 := abs_le.mp (hbU z)
    linarith
  have he1 : (∫ z, e z ∂v.given P q) = 1 := by
    have heY : ∀ z z' : v.Array, (∀ x ∈ Y ∪ U, z x = z' x) → e z = e z' := by
      intro z z' hz
      have h1 : lcd (v := v) Y P z = lcd (v := v) Y P z' := lcd_congr fun x hx => hz x (by
        exact Finset.union_subset_union_right hPU hx)
      simp only [he, h1, lcd_congr hz]
    rw [integral_given h (hPU.trans Finset.subset_union_right) q hem heb heY,
      div_eq_one_iff_eq (mass_pos h P q).ne']
    set a : v.Array → ℝ := fun x => v.mass (Y ∪ P) (probPatch P q x) with ha
    set b : v.Array → ℝ := fun x => v.mass U (probPatch P q x) with hb
    have hab : ∀ x, v.mass (Y ∪ U) (probPatch P q x) * e (probPatch P q x) =
        a x * b x / v.mass P q := by
      intro x
      have h1 : v.mass P q = v.mass P (probPatch P q x) :=
        mass_congr P fun i hi => by simp [probPatch, hi]
      rw [h1]
      simp only [ha, hb, he, lcd]
      rw [← exp_lm h (Y ∪ U), ← exp_lm h (Y ∪ P), ← exp_lm h U, ← exp_lm h P,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      ring_nf
    simp only [hab, integral_div]
    rw [div_eq_iff (mass_pos h P q).ne']
    have ham : Measurable a := (measurable_mass h _).comp hm
    have hbm : Measurable b := (measurable_mass h _).comp hm
    have hbnd : ∀ (S : v.Sites) (x : v.Array), |v.mass S (probPatch P q x)| ≤
        Real.exp (C * (Finset.univ : v.Sites).card - v.energy q) := by
      intro S x
      rw [abs_of_pos (mass_pos h _ _)]
      refine (integral_mono (integrable_fibre h S _) (integrable_const
        (Real.exp (C * (Finset.univ : v.Sites).card - v.energy q))) fun y => ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      rw [Real.exp_le_exp]
      have h1 := GapDirectInfluence.abs_piecewise_sub_le v.energy C h.inc.1 Finset.univ
        (probPatch S (probPatch P q x) y) q
      rw [Finset.piecewise_univ, abs_le] at h1
      linarith [h1.1]
    have hint : Integrable (fun x => a x * b x) (baseArray v) :=
      (integrable_of_abs_le ham (hbnd _)).mul_bdd hbm.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbnd _ x)
    rw [← integral_patch (v := v) Y hint]
    have hsplit : ∀ x u : v.Array, a (probPatch Y x u) * b (probPatch Y x u) = a x * b u := by
      intro x u
      have h1 : a (probPatch Y x u) = a x := by
        refine mass_congr _ fun i hi => ?_
        by_cases hiP : i ∈ P
        · simp [probPatch, hiP]
        · have hiY : i ∈ Y := (Finset.mem_union.mp hi).resolve_right hiP
          simp [probPatch, hiP, hiY]
      have h2 : b (probPatch Y x u) = b u := by
        refine mass_congr _ fun i hi => ?_
        have : i ∉ Y := fun hiY => Finset.disjoint_left.mp hYU hiY hi
        by_cases hiP : i ∈ P <;> simp [probPatch, hiP, this]
      rw [h1, h2]
    simp only [hsplit, integral_const_mul, integral_mul_const]
    rw [show (∫ x, a x ∂baseArray v) = v.mass P q from
        integral_mass_patch h Finset.subset_union_right q,
      show (∫ x, b x ∂baseArray v) = v.mass P q from integral_mass_patch h hPU q]
  have hfirst : (∫ z, lcd (v := v) Y P z ∂v.given P q) ≤
      ∫ z, lcd (v := v) Y U z ∂v.given P q := by
    have hei : Integrable e (v.given P q) := integrable_of_abs_le hem heb
    have h1 : (∫ z, lcd (v := v) Y P z - lcd (v := v) Y U z ∂v.given P q) ≤
        ∫ z, (e z - 1) ∂v.given P q := by
      refine integral_mono (hintP.sub hintU) (hei.sub (integrable_const 1)) fun z => ?_
      have := Real.add_one_le_exp (lcd (v := v) Y P z - lcd (v := v) Y U z)
      simp only [he]
      linarith
    rw [integral_sub hintP hintU, integral_sub hei (integrable_const 1), he1, integral_const,
      probReal_univ, one_smul] at h1
    linarith
  -- second comparison: the resampled mean is at most `lcd Y ∅`
  have hsecond : ∀ z, (∫ u, lcd (v := v) Y U (probPatch Y z u) ∂v.law) ≤ lcd (v := v) Y ∅ z := by
    intro z
    have hmz := Prescribed.measurable_patch_right (X := fun _ : Site v.w v.w => X) Y z
    set f : v.Array → ℝ := fun u =>
      Real.exp (lcd (v := v) Y U (probPatch Y z u) - lcd (v := v) Y ∅ z) with hf
    have hfm : Measurable f := (((measurable_lcd h _ _).comp hmz).sub_const _).exp
    have hfb : ∀ u, |f u| ≤ Real.exp (C * Y.card + C * Y.card) := fun u => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have h1 := abs_le.mp (hbU (probPatch Y z u))
      have h2 := abs_le.mp (hb0 z)
      linarith
    have hfU : ∀ u u' : v.Array, (∀ x ∈ U, u x = u' x) → f u = f u' := by
      intro u u' hu
      have : lcd (v := v) Y U (probPatch Y z u) = lcd (v := v) Y U (probPatch Y z u') := by
        refine lcd_congr fun x hx => ?_
        by_cases hxY : x ∈ Y
        · simp [probPatch, hxY]
        · simp [probPatch, hxY, hu x ((Finset.mem_union.mp hx).resolve_left hxY)]
      simp only [hf, this]
    have hf1 : (∫ u, f u ∂v.law) = 1 := by
      rw [integral_law h U q hfm hfb hfU, div_eq_one_iff_eq (mass_pos h ∅ q).ne']
      have h1 : ∀ x, v.mass U x * f x =
          v.mass (Y ∪ U) (probPatch Y z x) * Real.exp (-lcd (v := v) Y ∅ z) := by
        intro x
        have h2 : v.mass U x = v.mass U (probPatch Y z x) :=
          mass_congr U fun i hi => by
            have : i ∉ Y := fun hiY => Finset.disjoint_left.mp hYU hiY hi
            simp [probPatch, this]
        rw [h2]
        simp only [hf]
        rw [← exp_lm h U, ← exp_lm h (Y ∪ U), ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [lcd]
        ring
      simp only [h1, integral_mul_const]
      rw [integral_mass_patch h Finset.subset_union_left z, ← exp_lm h Y, ← exp_lm h ∅ q,
        ← Real.exp_add, lcd, Finset.union_empty, lm_congr (∅ : v.Sites) (q := z) (q' := q)
          (by simp)]
      ring_nf
    have hfi : Integrable f v.law := integrable_of_abs_le hfm hfb
    have hgi : Integrable (fun u => lcd (v := v) Y U (probPatch Y z u)) v.law :=
      integrable_of_abs_le (M := C * Y.card) ((measurable_lcd h _ _).comp hmz) fun u => hbU _
    have h1 : (∫ u, lcd (v := v) Y U (probPatch Y z u) - lcd (v := v) Y ∅ z ∂v.law) ≤
        ∫ u, (f u - 1) ∂v.law := by
      refine integral_mono (hgi.sub (integrable_const _)) (hfi.sub (integrable_const 1))
        fun u => ?_
      have := Real.add_one_le_exp (lcd (v := v) Y U (probPatch Y z u) - lcd (v := v) Y ∅ z)
      simp only [hf]
      linarith
    rw [integral_sub hgi (integrable_const _), integral_sub hfi (integrable_const 1), hf1,
      integral_const, integral_const, probReal_univ, one_smul, one_smul] at h1
    linarith
  have h2 := integral_mono hintR hint0 hsecond
  unfold lr
  rw [integral_sub hintP hint0]
  linarith

/-- One local term of the Jensen bound: the ratio estimate on the window `Y ∪ U` and on `Y`,
and the independence of `Y` and `U`. P2:L5875–5889. -/
theorem local_term_le (h : Increments v C c) {Y U P : v.Sites} (hYU : Disjoint Y U)
    (hWP : Disjoint (Y ∪ U) P) (q : v.Array) {ε τ : ℝ} (hτ : 0 ≤ τ)
    (hεW : ∀ z, |lr (v := v) (Y ∪ U) P z| ≤ ε) (hεY : ∀ z, |lr (v := v) Y P z| ≤ ε)
    (htv : jointTV v.law Y U ≤ ENNReal.ofReal τ) :
    (∫ z, lcd (v := v) Y U z ∂v.given P q) -
        (∫ z, (∫ u, lcd (v := v) Y U (probPatch Y z u) ∂v.law) ∂v.given P q) ≤
      C * Y.card * (2 * (Real.exp ε - 1) + 2 * τ) := by
  have := isProbabilityMeasure_law h
  set M := C * Y.card with hMd
  set g : v.Array → ℝ := lcd (v := v) Y U with hg
  have hgm : Measurable g := measurable_lcd h _ _
  have hgb : ∀ z, |g z| ≤ M := abs_lcd_le h hYU
  set F : v.Array → ℝ := fun z => ∫ u, g (probPatch Y z u) ∂v.law with hF
  have hFm : Measurable F := measurable_resampled h Y hgm
  have hFb : ∀ z, |F z| ≤ M := abs_resampled_le h Y hgb
  have hFY : ∀ z z' : v.Array, (∀ x ∈ Y, z x = z' x) → F z = F z' := by
    intro z z' hz
    simp only [hF, Prescribed.patch_eq_of_agree Y hz]
  have h1 := abs_integral_given_sub_law h hWP q hεW hgm hgb fun z z' hz => lcd_congr hz
  have h2 := abs_integral_given_sub_law h (hWP.mono_left Finset.subset_union_left) q hεY
    hFm hFb hFY
  -- the joint law of the two restrictions against their product
  let rY : v.Array → (Y → X) := Y.restrict
  let rU : v.Array → (U → X) := U.restrict
  have hrY : Measurable rY := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hrU : Measurable rU := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let glue : (Y → X) × (U → X) → v.Array := fun p x =>
    if hx : x ∈ Y then p.1 ⟨x, hx⟩ else if hx' : x ∈ U then p.2 ⟨x, hx'⟩ else q x
  have hglue : Measurable glue := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases hx : x ∈ Y
    · simp only [glue, dite_eq_left hx]
      exact (measurable_pi_apply (⟨x, hx⟩ : Y)).comp measurable_fst
    · by_cases hx' : x ∈ U
      · simp only [glue, dite_eq_right hx, dite_eq_left hx']
        exact (measurable_pi_apply (⟨x, hx'⟩ : U)).comp measurable_snd
      · simp only [glue, dite_eq_right hx, dite_eq_right hx', measurable_const]
  set G : (Y → X) × (U → X) → ℝ := fun p => g (glue p) with hG
  have hGm : Measurable G := hgm.comp hglue
  have hGz : ∀ z u : v.Array, G (rY z, rU u) = g (probPatch Y z u) := by
    intro z u
    refine lcd_congr fun x hx => ?_
    by_cases hxY : x ∈ Y
    · simp [glue, probPatch, hxY, rY]
    · have hxU : x ∈ U := (Finset.mem_union.mp hx).resolve_left hxY
      simp [glue, probPatch, hxY, hxU, rU]
  have hGg : ∀ z : v.Array, G (rY z, rU z) = g z := by
    intro z
    rw [hGz]
    congr 1
    funext x
    simp [probPatch]
  have hprob1 : IsProbabilityMeasure (v.law.map fun z => (rY z, rU z)) :=
    isProbabilityMeasure_map' (hrY.prodMk hrU)
  have hprobY : IsProbabilityMeasure (marginal v.law Y) := isProbabilityMeasure_map' hrY
  have hprobU : IsProbabilityMeasure (marginal v.law U) := isProbabilityMeasure_map' hrU
  have h3 := (Bg.TotalVariationReal.proof _
    ⟨v.law.map fun z => (rY z, rU z), hprob1⟩
    ⟨(marginal v.law Y).prod (marginal v.law U), inferInstance⟩ τ hτ).2 htv ℝ G M
    hGm.stronglyMeasurable fun p => by rw [Real.norm_eq_abs]; exact hgb _
  change ‖(∫ p, G p ∂v.law.map fun z => (rY z, rU z)) -
    ∫ p, G p ∂(marginal v.law Y).prod (marginal v.law U)‖ ≤ 2 * M * τ at h3
  have h4 : (∫ p, G p ∂v.law.map fun z => (rY z, rU z)) = ∫ z, g z ∂v.law := by
    rw [integral_map (hrY.prodMk hrU).aemeasurable hGm.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hGg)
  have h5 : (∫ p, G p ∂(marginal v.law Y).prod (marginal v.law U)) = ∫ z, F z ∂v.law := by
    have hGi : Integrable G ((marginal v.law Y).prod (marginal v.law U)) :=
      integrable_of_abs_le hGm fun p => hgb _
    rw [integral_prod _ hGi]
    change (∫ a, ∫ b, G (a, b) ∂v.law.map rU ∂v.law.map rY) = _
    have hin : StronglyMeasurable fun a => ∫ b, G (a, b) ∂v.law.map rU :=
      hGm.stronglyMeasurable.integral_prod_right'
    rw [integral_map hrY.aemeasurable hin.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hsec : Measurable fun b => G (rY z, b) := hGm.comp measurable_prodMk_left
    change (∫ b, G (rY z, b) ∂v.law.map rU) = F z
    rw [integral_map hrU.aemeasurable hsec.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun u => hGz z u)
  rw [h4, h5, Real.norm_eq_abs] at h3
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2).1
  have e3 := (abs_le.mp h3).2
  change (∫ z, g z ∂v.given P q) - (∫ z, F z ∂v.given P q) ≤ _
  linarith

end SigmaModel.GapRingEntropyStep
