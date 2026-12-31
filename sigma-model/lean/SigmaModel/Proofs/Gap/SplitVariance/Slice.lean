module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Proofs.Prob.Prescribed.Basic
import SigmaModel.Proofs.Gap.ConditionalDensity.Product
import SigmaModel.Proofs.Gap.ConditionalDensity.Oscillation
import SigmaModel.Proofs.Cal.ReverseMGF.Variation

/-!
# The joint density of two free sets under a prescribed law, for `GapSplitVariance`, P2:L6117–6120

The exterior of `A` is fixed to `q`. The joint density of the coordinates in `P ⊆ A` and in
`Q ⊆ A`, relative to the product base, is the base integral of the weight with these coordinates
fixed. Its normalised rows are the densities of the law on `Q` given `P`, so a total variation
bound `ε` for these laws is an `L¹` bound `2ε` for the rows.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapSplitVariance

open Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

/-- The base law of the whole array. -/
noncomputable abbrev baseArray : Measure v.Array := Measure.pi fun _ => v.base

/-- The Boltzmann factor with the coordinates outside `A` fixed to `q`. -/
@[expose] noncomputable def extWeight (A : v.Sites) (q w : v.Array) : ℝ :=
  Real.exp (-v.energy (probPatch (Finset.univ \ A) q w))

/-- The joint density of the coordinates in `P` (read in `x`) and in `Q` (read in `y`). -/
@[expose] noncomputable def sliceDensity (A P Q : v.Sites) (q : v.Array)
    (p : v.Array × v.Array) : ℝ :=
  (∫ z, extWeight v A q (probPatch P p.1 (probPatch Q p.2 z)) ∂baseArray v) /
    ∫ w, extWeight v A q w ∂baseArray v

theorem energy_bounded {C : ℝ}
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C) :
    ∃ B : ℝ, ∀ q : v.Array, |v.energy q| ≤ B := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q₀⟩ : Nonempty v.Array := inferInstance
  refine ⟨|v.energy q₀| + C * (Finset.univ : v.Sites).card, fun q => ?_⟩
  have h1 := GapConditionalDensity.abs_sub_le_card v.energy C h Finset.univ q q₀ (by simp)
  have h2 := abs_sub_abs_le_abs_sub (v.energy q) (v.energy q₀)
  linarith

theorem extWeight_pos (A : v.Sites) (q w : v.Array) : 0 < extWeight v A q w := Real.exp_pos _

private lemma indicator_one_nonneg {α : Type*} (E : Set α) (a : α) :
    0 ≤ E.indicator (1 : α → ℝ) a :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

private lemma abs_indicator_one_le {α : Type*} (E : Set α) (a : α) :
    |E.indicator (1 : α → ℝ) a| ≤ 1 := by
  rw [abs_of_nonneg (indicator_one_nonneg E a)]
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) _

theorem measurable_extWeight (A : v.Sites) (q : v.Array) : Measurable (extWeight v A q) :=
  (v.measurable_energy.comp (Prescribed.measurable_patch_right _ q)).neg.exp

variable {B : ℝ} (hB : ∀ q : v.Array, |v.energy q| ≤ B)
include hB

theorem extWeight_mem (A : v.Sites) (q w : v.Array) :
    Real.exp (-B) ≤ extWeight v A q w ∧ extWeight v A q w ≤ Real.exp B := by
  have h := abs_le.mp (hB (probPatch (Finset.univ \ A) q w))
  constructor <;> refine Real.exp_le_exp.mpr ?_ <;> linarith [h.1, h.2]

/-- A bounded multiple of the weight is integrable along any measurable reading. -/
theorem integrable_extWeight_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : v.Sites) (q : v.Array) {a : Ω → v.Array} (ha : Measurable a)
    {g : Ω → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun x => extWeight v A q (a x) * g x) μ := by
  refine Integrable.of_bound (C := Real.exp B * M)
    (((measurable_extWeight v A q).comp ha).mul hg).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (extWeight_pos v A q (a x)).le]
  exact mul_le_mul (extWeight_mem v hB A q _).2 (hM x) (abs_nonneg _) (Real.exp_pos _).le

theorem integrable_extWeight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : v.Sites) (q : v.Array) {a : Ω → v.Array} (ha : Measurable a) :
    Integrable (fun x => extWeight v A q (a x)) μ := by
  simpa only [mul_one] using
    integrable_extWeight_mul v hB μ A q ha (g := fun _ => 1) measurable_const (M := 1)
      (fun _ => by simp)

theorem integral_extWeight_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : v.Sites) (q : v.Array) {a : Ω → v.Array} (ha : Measurable a) :
    Real.exp (-B) ≤ (∫ x, extWeight v A q (a x) ∂μ) ∧
      (∫ x, extWeight v A q (a x) ∂μ) ≤ Real.exp B := by
  have hi := integrable_extWeight v hB μ A q ha
  constructor
  · simpa using integral_mono (integrable_const _) hi fun x => (extWeight_mem v hB A q (a x)).1
  · simpa using integral_mono hi (integrable_const _) fun x => (extWeight_mem v hB A q (a x)).2

omit hB in
/-- Resampling the coordinates in `s` does not change a base integral. -/
theorem integral_resample (s : v.Sites) {F : v.Array → ℝ} (hF : Integrable F (baseArray v)) :
    (∫ w, F w ∂baseArray v) =
      ∫ y, ∫ z, F (probPatch s y z) ∂baseArray v ∂baseArray v := by
  have hm := Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) s
  have hp : MeasurePreserving (fun p : v.Array × v.Array => probPatch s p.1 p.2)
      ((baseArray v).prod (baseArray v)) (baseArray v) :=
    ⟨hm, GapConditionalDensity.map_prod_probPatch _ s⟩
  have hc : Integrable (fun p : v.Array × v.Array => F (probPatch s p.1 p.2))
      ((baseArray v).prod (baseArray v)) := hp.integrable_comp_of_integrable hF
  rw [← integral_prod _ hc]
  conv_lhs => rw [← hp.map_eq]
  exact integral_map hm.aemeasurable (by rw [hp.map_eq]; exact hF.aestronglyMeasurable)

omit hB in
private theorem measurable_patch_two (P Q : v.Sites) :
    Measurable fun t : (v.Array × v.Array) × v.Array =>
      probPatch P t.1.1 (probPatch Q t.1.2 t.2) := by
  have h1 : Measurable fun t : (v.Array × v.Array) × v.Array => probPatch Q t.1.2 t.2 :=
    (Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) Q).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) P).comp
    ((measurable_fst.comp measurable_fst).prodMk h1)

omit hB in
theorem measurable_sliceDensity (A P Q : v.Sites) (q : v.Array) :
    Measurable (sliceDensity v A P Q q) := by
  have h : StronglyMeasurable fun t : (v.Array × v.Array) × v.Array =>
      extWeight v A q (probPatch P t.1.1 (probPatch Q t.1.2 t.2)) :=
    ((measurable_extWeight v A q).comp (measurable_patch_two v P Q)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := baseArray v)).measurable.div_const _

theorem sliceDensity_mem (A P Q : v.Sites) (q : v.Array) (p : v.Array × v.Array) :
    Real.exp (-B) / Real.exp B ≤ sliceDensity v A P Q q p ∧
      sliceDensity v A P Q q p ≤ Real.exp B / Real.exp (-B) := by
  have hm : Measurable fun z => probPatch P p.1 (probPatch Q p.2 z) :=
    (Prescribed.measurable_patch_right P p.1).comp (Prescribed.measurable_patch_right Q p.2)
  have h1 := integral_extWeight_mem v hB (baseArray v) A q hm
  have h0 : Real.exp (-B) ≤ (∫ w, extWeight v A q w ∂baseArray v) ∧
      (∫ w, extWeight v A q w ∂baseArray v) ≤ Real.exp B :=
    integral_extWeight_mem v hB (baseArray v) A q measurable_id
  have h00 := (Real.exp_pos _).trans_le h0.1
  exact ⟨div_le_div₀ ((Real.exp_pos _).le.trans h1.1) h1.1 h00 h0.2,
    div_le_div₀ (Real.exp_pos _).le h1.2 (Real.exp_pos _) h0.1⟩

omit hB in
/-- Exchanging the two sets exchanges the variables. -/
theorem sliceDensity_swap (A : v.Sites) {P Q : v.Sites} (hPQ : Disjoint P Q) (q x y : v.Array) :
    sliceDensity v A P Q q (x, y) = sliceDensity v A Q P q (y, x) := by
  have h : ∀ z : v.Array, probPatch P x (probPatch Q y z) = probPatch Q y (probPatch P x z) := by
    intro z
    funext i
    by_cases hP : i ∈ P
    · simp [probPatch, hP, Finset.disjoint_left.mp hPQ hP]
    · simp [probPatch, hP]
  simp only [sliceDensity, h]

/-- The integral of a row: the coordinates in `Q` are integrated out. -/
theorem integral_sliceDensity_row (A P Q : v.Sites) (q x : v.Array) :
    (∫ y, sliceDensity v A P Q q (x, y) ∂baseArray v) =
      (∫ w, extWeight v A q (probPatch P x w) ∂baseArray v) /
        ∫ w, extWeight v A q w ∂baseArray v := by
  unfold sliceDensity
  rw [integral_div, ← integral_resample v Q
    (integrable_extWeight v hB (baseArray v) A q (Prescribed.measurable_patch_right P x))]

/-- The probability of an event of the coordinates in `Q`, given those in `P` and outside `A`. -/
private theorem real_given (A P Q : v.Sites) (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q)
    (q x : v.Array) {E : Set (Q → X)} (hE : MeasurableSet E) :
    (marginal (v.given (Finset.univ \ A ∪ P) (probPatch P x q)) Q).real E =
      (∫ w, extWeight v A q (probPatch P x w) * E.indicator 1 (fun i : Q => w i) ∂baseArray v) /
        ∫ w, extWeight v A q (probPatch P x w) ∂baseArray v := by
  set S := Finset.univ \ A ∪ P with hS
  set z := probPatch P x q with hz
  have hr : Measurable fun (w : v.Array) (i : Q) => w i :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hkey : ∀ w : v.Array,
      probPatch S z w = probPatch (Finset.univ \ A) q (probPatch P x w) := by
    intro w
    funext i
    by_cases hiP : i ∈ P
    · simp [probPatch, hS, hz, hiP, hP hiP]
    · by_cases hiA : i ∈ A <;> simp [probPatch, hS, hz, hiP, hiA]
  have hQr : ∀ w : v.Array,
      (fun i : Q => probPatch S z w i) = fun i : Q => w i := by
    intro w
    funext i
    have h1 : (i : Site v.w v.w) ∉ P := Finset.disjoint_right.mp hPQ i.2
    have h2 : (i : Site v.w v.w) ∈ A := hQ i.2
    simp [probPatch, hS, h1, h2]
  have hweight : ∀ w : v.Array,
      v.weight (probPatch S z w) = ENNReal.ofReal (extWeight v A q (probPatch P x w)) := by
    intro w
    rw [hkey]
    rfl
  have hmP := Prescribed.measurable_patch_right P x
  have hind : Measurable fun w : v.Array => E.indicator (1 : (Q → X) → ℝ) (fun i : Q => w i) :=
    (measurable_one.indicator hE).comp hr
  have hind0 : ∀ w : v.Array, 0 ≤ E.indicator (1 : (Q → X) → ℝ) (fun i : Q => w i) :=
    fun w => indicator_one_nonneg _ _
  have hind1 : ∀ w : v.Array, |E.indicator (1 : (Q → X) → ℝ) (fun i : Q => w i)| ≤ 1 :=
    fun w => abs_indicator_one_le _ _
  have hofReal : ∀ (g : v.Array → ℝ), Integrable g (baseArray v) → (∀ w, 0 ≤ g w) →
      (∫⁻ w, ENNReal.ofReal (g w) ∂baseArray v) = ENNReal.ofReal (∫ w, g w ∂baseArray v) :=
    fun g hg h0 => (ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ h0)).symm
  have hD : 0 < ∫ w, extWeight v A q (probPatch P x w) ∂baseArray v :=
    (Real.exp_pos _).trans_le (integral_extWeight_mem v hB (baseArray v) A q hmP).1
  have hN : 0 ≤ ∫ w, extWeight v A q (probPatch P x w) * E.indicator 1 (fun i : Q => w i)
      ∂baseArray v :=
    integral_nonneg fun w => mul_nonneg (Real.exp_pos _).le (hind0 w)
  have hmain : marginal (v.given S z) Q E =
      ENNReal.ofReal ((∫ w, extWeight v A q (probPatch P x w) *
          E.indicator 1 (fun i : Q => w i) ∂baseArray v) /
        ∫ w, extWeight v A q (probPatch P x w) ∂baseArray v) := by
    rw [marginal, Measure.map_apply hr hE, ← lintegral_indicator_one (hr hE), VertexLaw.given,
      Prescribed.lintegral_law (X := fun _ : Site v.w v.w => X) (fun _ => v.base) v.weight
        (v.measurable_energy.neg.exp).ennreal_ofReal S z (measurable_one.indicator (hr hE))]
    have h1 : ∀ w : v.Array,
        ((fun (u : v.Array) (i : Q) => u i) ⁻¹' E).indicator (1 : v.Array → ℝ≥0∞)
            (probPatch S z w) =
          ENNReal.ofReal (E.indicator 1 (fun i : Q => w i)) := by
      intro w
      classical
      simp only [Set.indicator_apply, Set.mem_preimage, hQr, Pi.one_apply]
      split_ifs <;> simp
    have hmul : ∀ w : v.Array,
        ENNReal.ofReal (extWeight v A q (probPatch P x w)) *
            ENNReal.ofReal (E.indicator 1 (fun i : Q => w i)) =
          ENNReal.ofReal (extWeight v A q (probPatch P x w) *
            E.indicator 1 (fun i : Q => w i)) :=
      fun w => (ENNReal.ofReal_mul (extWeight_pos v A q _).le).symm
    simp only [h1, hweight, hmul]
    rw [hofReal _ (integrable_extWeight v hB (baseArray v) A q hmP)
        (fun _ => (Real.exp_pos _).le),
      hofReal _ (integrable_extWeight_mul v hB (baseArray v) A q hmP hind hind1)
        (fun w => mul_nonneg (Real.exp_pos _).le (hind0 w)),
      ENNReal.ofReal_div_of_pos hD, ENNReal.div_eq_inv_mul]
  rw [measureReal_def, hmain, ENNReal.toReal_ofReal (div_nonneg hN hD.le)]

/-- The total variation hypothesis of `GapSplitVariance` as an `L¹` bound of the normalised rows,
P2:L6119. -/
theorem integral_abs_row_sub_le (A P Q : v.Sites) (hP : P ⊆ A) (hQ : Q ⊆ A)
    (hPQ : Disjoint P Q) (q : v.Array) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z z' : v.Array, (∀ x ∉ A, z x = z' x) →
      Bg.tv (marginal (v.given (Finset.univ \ A ∪ P) z) Q)
        (marginal (v.given (Finset.univ \ A ∪ P) z') Q) ≤ ENNReal.ofReal ε)
    (x x' : v.Array) :
    (∫ y, |sliceDensity v A P Q q (x, y) /
          (∫ t, sliceDensity v A P Q q (x, t) ∂baseArray v) -
        sliceDensity v A P Q q (x', y) /
          (∫ t, sliceDensity v A P Q q (x', t) ∂baseArray v)| ∂baseArray v) ≤ 2 * ε := by
  set N : v.Array → v.Array → ℝ := fun x y =>
    ∫ z, extWeight v A q (probPatch P x (probPatch Q y z)) ∂baseArray v with hN
  set D : v.Array → ℝ := fun x => ∫ w, extWeight v A q (probPatch P x w) ∂baseArray v with hD
  have hZ : 0 < ∫ w, extWeight v A q w ∂baseArray v :=
    (Real.exp_pos _).trans_le
      (integral_extWeight_mem v hB (baseArray v) A q (a := fun w => w) measurable_id).1
  have hD0 : ∀ x, 0 < D x := fun x =>
    (Real.exp_pos _).trans_le
      (integral_extWeight_mem v hB (baseArray v) A q (Prescribed.measurable_patch_right P x)).1
  have hnorm : ∀ x y, sliceDensity v A P Q q (x, y) /
      (∫ t, sliceDensity v A P Q q (x, t) ∂baseArray v) = N x y / D x := by
    intro x y
    rw [integral_sliceDensity_row v hB]
    exact div_div_div_cancel_right₀ hZ.ne' _ _
  simp only [hnorm]
  have hr : Measurable fun (w : v.Array) (i : Q) => w i :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hNm : ∀ x, Measurable (N x) := by
    intro x
    have h2 : Measurable fun p : v.Array × v.Array => probPatch P x (probPatch Q p.1 p.2) :=
      (Prescribed.measurable_patch_right P x).comp (Prescribed.measurable_patch Q)
    exact (((measurable_extWeight v A q).comp h2).stronglyMeasurable.integral_prod_right'
      (ν := baseArray v)).measurable
  have hNb : ∀ x y, |N x y| ≤ Real.exp B := by
    intro x y
    have h2 : Measurable fun z => probPatch P x (probPatch Q y z) :=
      (Prescribed.measurable_patch_right P x).comp (Prescribed.measurable_patch_right Q y)
    have h3 := integral_extWeight_mem v hB (baseArray v) A q h2
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans h3.1)]
    exact h3.2
  have hki : ∀ x, Integrable (fun y => N x y / D x) (baseArray v) := fun x =>
    (Integrable.of_bound (C := Real.exp B) (hNm x).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hNb x y)).div_const _
  -- Each normalised row has mass one.
  have hmass : ∀ x, (∫ y, N x y / D x ∂baseArray v) = 1 := by
    intro x
    rw [integral_div, ← integral_resample v Q
      (integrable_extWeight v hB (baseArray v) A q (Prescribed.measurable_patch_right P x))]
    exact div_self (hD0 x).ne'
  set g : v.Array → ℝ := fun y => N x y / D x - N x' y / D x' with hg
  have hgi : Integrable g (baseArray v) := (hki x).sub (hki x')
  have hg0 : (∫ y, g y ∂baseArray v) = 0 := by
    rw [integral_sub (hki x) (hki x'), hmass, hmass, sub_self]
  -- The rows depend on `y` through its coordinates in `Q` only.
  let ext : (Q → X) → v.Array := fun b i => if h : i ∈ Q then b ⟨i, h⟩ else q i
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ Q
    · simpa only [ext, dite_eq_left hi] using measurable_pi_apply (⟨i, hi⟩ : Q)
    · simp only [ext, dite_eq_right hi, measurable_const]
  have hgext : ∀ y, g (ext fun i : Q => y i) = g y := by
    intro y
    have h2 : ∀ z : v.Array, probPatch Q (ext fun i : Q => y i) z = probPatch Q y z := by
      intro z
      funext i
      by_cases hi : i ∈ Q <;> simp [probPatch, ext, hi]
    simp only [hg, hN, h2]
  let E : Set (Q → X) := {b | 0 ≤ g (ext b)}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const ((((hNm x).div_const _).sub ((hNm x').div_const _)).comp hext)
  -- The integral of a row over `E` is the conditional probability of `E`.
  have hprob : ∀ x, (∫ y, E.indicator 1 (fun i : Q => y i) * (N x y / D x) ∂baseArray v) =
      (marginal (v.given (Finset.univ \ A ∪ P) (probPatch P x q)) Q).real E := by
    intro x
    have hmP := Prescribed.measurable_patch_right P x
    have hind : Measurable fun w : v.Array => E.indicator (1 : (Q → X) → ℝ) (fun i : Q => w i) :=
      (measurable_one.indicator hE).comp hr
    have hind1 : ∀ w : v.Array, |E.indicator (1 : (Q → X) → ℝ) (fun i : Q => w i)| ≤ 1 :=
      fun w => abs_indicator_one_le _ _
    rw [real_given v hB A P Q hP hQ hPQ q x hE,
      integral_resample v Q (integrable_extWeight_mul v hB (baseArray v) A q hmP hind hind1),
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 : ∀ z : v.Array, (fun i : Q => probPatch Q y z i) = fun i : Q => y i :=
      fun z => funext fun i => by simp [probPatch]
    simp only [h2, integral_mul_const]
    change _ * (N x y / D x) = N x y * _ / D x
    ring
  have hprobability : ∀ z : v.Array,
      IsProbabilityMeasure (marginal (v.given (Finset.univ \ A ∪ P) z) Q) := by
    intro z
    refine ⟨?_⟩
    have hw : ∀ w : v.Array, ENNReal.ofReal (Real.exp (-B)) ≤ v.weight w ∧
        v.weight w ≤ ENNReal.ofReal (Real.exp B) := by
      intro w
      have h2 := abs_le.mp (hB w)
      constructor <;> refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_) <;>
        linarith [h2.1, h2.2]
    have hm := Prescribed.weight_mass (fun _ : Site v.w v.w => v.base) v.weight _ _
      (ENNReal.ofReal_pos.mpr (Real.exp_pos (-B))) ENNReal.ofReal_lt_top hw
      (Finset.univ \ A ∪ P) z
    rw [marginal, Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, VertexLaw.given,
      probPrescribedLaw,
      Measure.map_apply (Prescribed.measurable_patch_right _ z) MeasurableSet.univ,
      Set.preimage_univ, normalize, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hm.1 hm.2]
  have htv : (∫ y, E.indicator 1 (fun i : Q => y i) * g y ∂baseArray v) ≤ ε := by
    have hsplit : (∫ y, E.indicator 1 (fun i : Q => y i) * g y ∂baseArray v) =
        (marginal (v.given (Finset.univ \ A ∪ P) (probPatch P x q)) Q).real E -
          (marginal (v.given (Finset.univ \ A ∪ P) (probPatch P x' q)) Q).real E := by
      have hi : ∀ x, Integrable
          (fun y => E.indicator 1 (fun i : Q => y i) * (N x y / D x)) (baseArray v) := by
        intro x
        have hm : Measurable fun w : v.Array => E.indicator (1 : (Q → X) → ℝ) (fun i : Q => w i) :=
          (measurable_one.indicator hE).comp hr
        exact (hki x).bdd_mul (c := 1) hm.aestronglyMeasurable
          (ae_of_all _ fun w => abs_indicator_one_le _ _)
      rw [← hprob x, ← hprob x', ← integral_sub (hi x) (hi x')]
      exact integral_congr_ae (ae_of_all _ fun y => mul_sub _ _ _)
    have := hprobability (probPatch P x q)
    have := hprobability (probPatch P x' q)
    have hagree : ∀ i ∉ A, probPatch P x q i = probPatch P x' q i := by
      intro i hi
      have hiP : i ∉ P := fun h => hi (hP h)
      simp [probPatch, hiP]
    have h2 := (le_abs_self _).trans (CalReverseMGF.abs_real_sub_le_tv
      (marginal (v.given (Finset.univ \ A ∪ P) (probPatch P x q)) Q)
      (marginal (v.given (Finset.univ \ A ∪ P) (probPatch P x' q)) Q) hE)
    rw [hsplit]
    refine h2.trans ?_
    exact ENNReal.toReal_le_of_le_ofReal hε (h _ _ hagree)
  have habs : ∀ y, |g y| = 2 * (E.indicator 1 (fun i : Q => y i) * g y) - g y := by
    intro y
    have hmem : (fun i : Q => y i) ∈ E ↔ 0 ≤ g y := by
      change 0 ≤ g (ext fun i : Q => y i) ↔ 0 ≤ g y
      rw [hgext]
    by_cases hy : 0 ≤ g y
    · rw [Set.indicator_of_mem (hmem.mpr hy), abs_of_nonneg hy, Pi.one_apply]
      ring
    · rw [Set.indicator_of_notMem (mt hmem.mp hy), abs_of_neg (not_le.mp hy)]
      ring
  have hgE : Integrable (fun y => E.indicator 1 (fun i : Q => y i) * g y) (baseArray v) := by
    have hm : Measurable fun w : v.Array => E.indicator (1 : (Q → X) → ℝ) (fun i : Q => w i) :=
      (measurable_one.indicator hE).comp hr
    exact hgi.bdd_mul (c := 1) hm.aestronglyMeasurable
      (ae_of_all _ fun w => abs_indicator_one_le _ _)
  change (∫ y, |g y| ∂baseArray v) ≤ 2 * ε
  rw [integral_congr_ae (ae_of_all _ habs), integral_sub (hgE.const_mul 2) hgi,
    integral_const_mul, hg0, sub_zero]
  linarith

end SigmaModel.GapSplitVariance
