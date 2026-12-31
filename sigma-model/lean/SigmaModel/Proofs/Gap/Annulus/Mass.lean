module

public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Masses and marginal densities of a finite vertex law

General facts used by GapRingEntropyBase (P2:L5778, L5966–5974): the integral with fixed
coordinates is bounded and measurable, satisfies the tower identity, and gives the density of
every marginal of a prescribed law with respect to the product base measure.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapAnnulus

open Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

/-- Overwriting a set of coordinates of one fresh array by another preserves the product law. -/
theorem measurePreserving_patch (S : v.Sites) :
    MeasurePreserving (fun p : v.Array × v.Array => probPatch S p.1 p.2)
      ((Measure.pi fun _ => v.base).prod (Measure.pi fun _ => v.base))
      (Measure.pi fun _ => v.base) := by
  have hm := Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) S
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  have hpre : (fun p : v.Array × v.Array => probPatch S p.1 p.2) ⁻¹' Set.univ.pi t =
      (Set.univ.pi fun i => if i ∈ S then t i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ S then Set.univ else t i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, probPatch]
    constructor
    · intro h
      constructor <;> intro i <;> have := h i <;> split_ifs at * <;> simp_all
    · intro h i
      have h1 := h.1 i
      have h2 := h.2 i
      split_ifs at * <;> simp_all
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- A marginal of the product base law is the product base law. -/
theorem map_restrict_base (S : v.Sites) :
    (Measure.pi fun _ : Site v.w v.w => v.base).map (fun q => S.restrict q) =
      Measure.pi fun _ : S => v.base := by
  refine (Measure.pi_eq fun t ht => ?_).symm
  have hpre : (fun q : v.Array => S.restrict q) ⁻¹' Set.univ.pi t =
      Set.univ.pi fun i => if h : i ∈ S then t ⟨i, h⟩ else Set.univ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Finset.restrict]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simpa [hi] using h ⟨i, hi⟩
      · simp [hi]
    · intro h i
      simpa [i.2] using h i.1
  rw [Measure.map_apply (Finset.measurable_restrict S) (MeasurableSet.univ_pi ht), hpre,
    Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ S), ← Finset.prod_coe_sort S]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    simp [hi]

theorem measurable_exp : Measurable fun x : v.Array => Real.exp (-v.energy x) :=
  v.measurable_energy.neg.exp

theorem measurable_mass (S : v.Sites) : Measurable (v.mass S) := by
  have h : Measurable fun p : v.Array × v.Array =>
      Real.exp (-v.energy (probPatch S p.1 p.2)) :=
    (measurable_exp v).comp (Prescribed.measurable_patch S)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem mass_congr {S : v.Sites} {x y : v.Array} (h : ∀ i ∈ S, x i = y i) :
    v.mass S x = v.mass S y := by
  unfold VertexLaw.mass
  rw [Prescribed.patch_eq_of_agree S h]

theorem mass_univ (x : v.Array) : v.mass Finset.univ x = Real.exp (-v.energy x) := by
  have h : probPatch (Finset.univ : v.Sites) x = fun _ => x := by
    funext z i
    simp [probPatch]
  simp [VertexLaw.mass, h]

variable {v}

/-- A measurable function with values in a bounded interval is integrable. -/
theorem integrable_of_between {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {f : Y → ℝ} {a b : ℝ} (hf : Measurable f)
    (h : ∀ y, a ≤ f y ∧ f y ≤ b) : Integrable f μ :=
  Integrable.of_mem_Icc a b hf.aemeasurable (Filter.Eventually.of_forall h)

/-- The masses share the bounds of the Gibbs weight. -/
theorem Bounded.mass_bounds (h : Bounded v) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ (S : v.Sites) (x : v.Array), lo ≤ v.mass S x ∧ v.mass S x ≤ hi := by
  obtain ⟨lo, hi, hlo, hb⟩ := h.exp_bounds
  refine ⟨lo, hi, hlo, fun S x => ?_⟩
  have hm : Measurable fun z => Real.exp (-v.energy (probPatch S x z)) :=
    (measurable_exp v).comp (Prescribed.measurable_patch_right S x)
  have hi' : Integrable (fun z => Real.exp (-v.energy (probPatch S x z)))
      (Measure.pi fun _ => v.base) := integrable_of_between hm fun z => hb _
  constructor
  · simpa [VertexLaw.mass] using integral_mono (integrable_const lo) hi' fun z => (hb _).1
  · simpa [VertexLaw.mass] using integral_mono hi' (integrable_const hi) fun z => (hb _).2

theorem Bounded.integrable_mass (h : Bounded v) (S : v.Sites)
    {g : v.Array → v.Array} (hg : Measurable g) :
    Integrable (fun u => v.mass S (g u)) (Measure.pi fun _ => v.base) := by
  obtain ⟨lo, hi, _, hb⟩ := h.mass_bounds
  exact integrable_of_between ((measurable_mass v S).comp hg) fun u => hb _ _

/-- Integrating a finer mass over the added coordinates gives the coarser one. -/
theorem Bounded.mass_tower (h : Bounded v) {S T : v.Sites} (hST : S ⊆ T) (x : v.Array) :
    ∫ u, v.mass T (probPatch S x u) ∂Measure.pi (fun _ => v.base) = v.mass S x := by
  obtain ⟨lo, hi, _, hb⟩ := h.exp_bounds
  have hf : Measurable fun z => Real.exp (-v.energy (probPatch S x z)) :=
    (measurable_exp v).comp (Prescribed.measurable_patch_right S x)
  have hp := measurePreserving_patch v T
  have hint : Integrable (fun p : v.Array × v.Array =>
      Real.exp (-v.energy (probPatch S x (probPatch T p.1 p.2))))
      ((Measure.pi fun _ => v.base).prod (Measure.pi fun _ => v.base)) :=
    integrable_of_between (hf.comp hp.measurable) fun p => hb _
  have key : ∀ u z : v.Array, probPatch T (probPatch S x u) z =
      probPatch S x (probPatch T u z) := by
    intro u z
    funext i
    by_cases hS : i ∈ S
    · simp [probPatch, hS, hST hS]
    · by_cases hT : i ∈ T <;> simp [probPatch, hS, hT]
  unfold VertexLaw.mass
  simp only [key]
  rw [← integral_prod _ hint]
  conv_rhs => rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm

/-- The density of the marginal on `S` of the law given `q` on `P`. -/
@[expose] noncomputable def ratio (v : VertexLaw X) (S P : v.Sites) (q x : v.Array) : ℝ :=
  v.mass (S ∪ P) (probPatch P q x) / v.mass P q

theorem measurable_ratio (S P : v.Sites) (q : v.Array) : Measurable (ratio v S P q) :=
  (((measurable_mass v _).comp (Prescribed.measurable_patch_right P q)).div_const _ :
    Measurable fun x => v.mass (S ∪ P) (probPatch P q x) / v.mass P q)

theorem ratio_congr {S P : v.Sites} {q x y : v.Array} (h : ∀ i ∈ S, x i = y i) :
    ratio v S P q x = ratio v S P q y := by
  unfold ratio
  congr 1
  refine mass_congr v fun i hi => ?_
  by_cases hP : i ∈ P
  · simp [probPatch, hP]
  · simp [probPatch, hP, h i ((Finset.mem_union.mp hi).resolve_right hP)]

theorem Bounded.ratio_bounds (h : Bounded v) :
    ∃ a b : ℝ, 0 < a ∧ ∀ (S P : v.Sites) (q x : v.Array),
      a ≤ ratio v S P q x ∧ ratio v S P q x ≤ b := by
  obtain ⟨lo, hi, hlo, hb⟩ := h.mass_bounds
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨x₀⟩ : Nonempty v.Array := inferInstance
  have hhi : 0 < hi := hlo.trans_le ((hb ∅ x₀).1.trans (hb ∅ x₀).2)
  refine ⟨lo / hi, hi / lo, div_pos hlo hhi, fun S P q x => ?_⟩
  have h1 := hb (S ∪ P) (probPatch P q x)
  have h2 := hb P q
  exact ⟨div_le_div₀ (hlo.le.trans h1.1) h1.1 (hlo.trans_le h2.1) h2.2,
    div_le_div₀ hhi.le h1.2 hlo h2.1⟩

/-- A test of the free coordinates `S` against the law given `q` on `P`. -/
theorem Bounded.lintegral_given_restrict (h : Bounded v) {S P : v.Sites}
    (hSP : Disjoint S P) (q : v.Array) {φ : (S → X) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ (S.restrict x) ∂v.given P q = (ENNReal.ofReal (v.mass P q))⁻¹ *
      ∫⁻ y, v.weight (probPatch P q y) * φ (S.restrict y) ∂Measure.pi (fun _ => v.base) := by
  obtain ⟨lo, hi, _, hexp⟩ := h.exp_bounds
  have hR : Measurable fun x : v.Array => S.restrict x := Finset.measurable_restrict S
  have hmassw : ∫⁻ y, v.weight (probPatch P q y) ∂Measure.pi (fun _ => v.base) =
      ENNReal.ofReal (v.mass P q) := by
    refine (ofReal_integral_eq_lintegral_ofReal ?_
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
    exact integrable_of_between
      ((measurable_exp v).comp (Prescribed.measurable_patch_right P q)) fun _ => hexp _
  have hres : ∀ y, S.restrict (probPatch P q y) = S.restrict y := by
    intro y
    funext i
    simp [probPatch, Finset.disjoint_left.mp hSP i.2]
  have := Prescribed.lintegral_law (fun _ : Site v.w v.w => v.base) v.weight
    (measurable_weight v) P q (f := fun x => φ (S.restrict x)) (hφ.comp hR)
  simp only [hres, hmassw] at this
  exact this

/-- Integrating out all coordinates off `S ∪ P`. -/
theorem Bounded.lintegral_weight_restrict (h : Bounded v) (S P : v.Sites)
    (q : v.Array) {φ : (S → X) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, v.weight (probPatch P q y) * φ (S.restrict y) ∂Measure.pi (fun _ => v.base) =
      ∫⁻ u, ENNReal.ofReal (v.mass (S ∪ P) (probPatch P q u)) * φ (S.restrict u)
        ∂Measure.pi (fun _ => v.base) := by
  obtain ⟨lo, hi, _, hexp⟩ := h.exp_bounds
  have hR : Measurable fun x : v.Array => S.restrict x := Finset.measurable_restrict S
  have hG : Measurable fun y => v.weight (probPatch P q y) * φ (S.restrict y) :=
    ((measurable_weight v).comp (Prescribed.measurable_patch_right P q)).mul (hφ.comp hR)
  have hp := measurePreserving_patch v S
  have hGp : Measurable fun p : v.Array × v.Array =>
      v.weight (probPatch P q (probPatch S p.1 p.2)) *
        φ (S.restrict (probPatch S p.1 p.2)) := hG.comp hp.measurable
  rw [← hp.lintegral_comp hG, lintegral_prod _ hGp.aemeasurable]
  refine lintegral_congr fun u => ?_
  have hrs : ∀ t, S.restrict (probPatch S u t) = S.restrict u := by
    intro t
    funext i
    simp [probPatch, i.2]
  have hpp : ∀ t, probPatch P q (probPatch S u t) =
      probPatch (S ∪ P) (probPatch P q u) t := by
    intro t
    funext i
    by_cases hP : i ∈ P
    · simp [probPatch, hP]
    · by_cases hS : i ∈ S <;> simp [probPatch, hP, hS]
  have hm : Measurable fun t => v.weight (probPatch (S ∪ P) (probPatch P q u) t) :=
    (measurable_weight v).comp (Prescribed.measurable_patch_right _ _)
  have hint : ∫⁻ t, v.weight (probPatch (S ∪ P) (probPatch P q u) t)
      ∂Measure.pi (fun _ => v.base) = ENNReal.ofReal (v.mass (S ∪ P) (probPatch P q u)) := by
    refine (ofReal_integral_eq_lintegral_ofReal ?_
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
    exact integrable_of_between ((measurable_exp v).comp
      (Prescribed.measurable_patch_right _ _)) fun _ => hexp _
  simp only [hrs, hpp]
  rw [lintegral_mul_const _ hm, hint]

/-- Marginals of prescribed laws have the mass ratio as density. -/
theorem Bounded.marginal_given (h : Bounded v) {S P : v.Sites} (hSP : Disjoint S P)
    (q x₀ : v.Array) :
    marginal (v.given P q) S = (Measure.pi fun _ : S => v.base).withDensity
      (fun z => ENNReal.ofReal
        (ratio v S P q (fun i => if hi : i ∈ S then z ⟨i, hi⟩ else x₀ i))) := by
  obtain ⟨mlo, mhi, hmlo, hmass⟩ := h.mass_bounds
  have hm : 0 < v.mass P q := hmlo.trans_le (hmass P q).1
  let ext : (S → X) → v.Array := fun z i => if hi : i ∈ S then z ⟨i, hi⟩ else x₀ i
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ S
    · have he : (fun z => ext z i) = fun z => z ⟨i, hi⟩ := funext fun z => by simp [ext, hi]
      rw [he]
      exact measurable_pi_apply _
    · have he : (fun z => ext z i) = fun _ => x₀ i := funext fun z => by simp [ext, hi]
      rw [he]
      exact measurable_const
  have hR : Measurable fun x : v.Array => S.restrict x := Finset.measurable_restrict S
  have hratio : Measurable fun z => ENNReal.ofReal (ratio v S P q (ext z)) :=
    ((measurable_ratio S P q).comp hext).ennreal_ofReal
  have hm0 : (ENNReal.ofReal (v.mass P q))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have key : ∀ φ : (S → X) → ℝ≥0∞, Measurable φ →
      ∫⁻ x, φ (S.restrict x) ∂v.given P q =
        ∫⁻ z, ENNReal.ofReal (ratio v S P q (ext z)) * φ z
          ∂Measure.pi (fun _ : S => v.base) := by
    intro φ hφ
    have hFm : Measurable fun z => ENNReal.ofReal (ratio v S P q (ext z)) * φ z :=
      hratio.mul hφ
    have hbase : ∫⁻ z, ENNReal.ofReal (ratio v S P q (ext z)) * φ z
          ∂Measure.pi (fun _ : S => v.base) =
        ∫⁻ u, ENNReal.ofReal (ratio v S P q (ext (S.restrict u))) * φ (S.restrict u)
          ∂Measure.pi (fun _ : Site v.w v.w => v.base) := by
      rw [← map_restrict_base v S]
      exact lintegral_map hFm hR
    rw [hbase, h.lintegral_given_restrict hSP q hφ, h.lintegral_weight_restrict S P q hφ,
      ← lintegral_const_mul' _ _ hm0]
    refine lintegral_congr fun u => ?_
    have hratio_u : ratio v S P q (ext (S.restrict u)) = ratio v S P q u :=
      ratio_congr fun i hi => by simp [ext, hi]
    rw [hratio_u, ratio, ENNReal.ofReal_div_of_pos hm, ENNReal.div_eq_inv_mul, mul_assoc]
  have hmarg : marginal (v.given P q) S = (v.given P q).map (fun x => S.restrict x) := rfl
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [hmarg, lintegral_map hφ hR, lintegral_withDensity_eq_lintegral_mul _ hratio hφ]
  exact key φ hφ

end SigmaModel.GapAnnulus
