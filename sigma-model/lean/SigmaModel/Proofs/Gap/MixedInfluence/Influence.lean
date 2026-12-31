module

public import SigmaModel.Statements.Gap.Trials
import SigmaModel.Proofs.Gap.MixedInfluence.Domination
import SigmaModel.Proofs.Gap.DirectInfluence.Influence
import SigmaModel.Proofs.Gap.ConditionalDensity.Product
import SigmaModel.Proofs.Gap.ConditionalDensity.Proof
import SigmaModel.Proofs.Prob.Prescribed.Basic
import Mathlib.Tactic.Linarith

/-!
# `GapMixedInfluence` (`u.gap.across`)

P2:L5780–5785, L5938–5944, L6089: the influence on `Q ⊆ A` of the prescriptions which differ
behind `A` leaves a common mass `exp (-I(A, B))`. The free coordinates of `A` are fixed to `x`
and the others integrated, giving `K q x`. By the mixed increments
`K q' x · K q x' ≤ exp I · K q x · K q' x'`, and integration in `x` and `x'` shows that the two
laws of the coordinates in `A` dominate each other with the factor `exp (-I)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapMixedInfluence

open Gap

variable {X : Type*} [MeasurableSpace X] (v : VertexLaw X)

/-- The base integral of the weight with `q` prescribed on `S` and the free coordinates of `A`
fixed to those of `x`. -/
private noncomputable def sliceMass (S A : v.Sites) (q x : v.Array) : ℝ≥0∞ :=
  ∫⁻ y, v.weight (probPatch S q (probPatch A x y)) ∂Measure.pi fun _ => v.base

private theorem measurable_weight_patch (S : v.Sites) (q : v.Array) :
    Measurable fun z => v.weight (probPatch S q z) :=
  (v.measurable_energy.neg.exp).ennreal_ofReal.comp (Prescribed.measurable_patch_right S q)

private theorem measurable_slice_integrand (S A : v.Sites) (q : v.Array) :
    Measurable fun p : v.Array × v.Array => v.weight (probPatch S q (probPatch A p.1 p.2)) :=
  (measurable_weight_patch v S q).comp (Prescribed.measurable_patch A)

private theorem measurable_sliceMass (S A : v.Sites) (q : v.Array) :
    Measurable (sliceMass v S A q) :=
  (measurable_slice_integrand v S A q).lintegral_prod_right'

/-- Integrating first the coordinates outside `A` and then those of `A`. -/
private theorem lintegral_weight_mul (S A : v.Sites) (q : v.Array) {f : v.Array → ℝ≥0∞}
    (hf : Measurable f) (hfA : ∀ z z' : v.Array, (∀ i ∈ A, z i = z' i) → f z = f z') :
    (∫⁻ z, v.weight (probPatch S q z) * f z ∂Measure.pi fun _ => v.base) =
      ∫⁻ x, sliceMass v S A q x * f x ∂Measure.pi fun _ => v.base := by
  have hF : Measurable fun z => v.weight (probPatch S q z) * f z :=
    (measurable_weight_patch v S q).mul hf
  have hm := Prescribed.measurable_patch (X := fun _ : Site v.w v.w => X) A
  have htower : (∫⁻ x, ∫⁻ y, v.weight (probPatch S q (probPatch A x y)) * f (probPatch A x y)
        ∂Measure.pi (fun _ => v.base) ∂Measure.pi fun _ => v.base) =
      ∫⁻ z, v.weight (probPatch S q z) * f z ∂Measure.pi fun _ => v.base := by
    rw [← lintegral_prod (fun p : v.Array × v.Array =>
        v.weight (probPatch S q (probPatch A p.1 p.2)) * f (probPatch A p.1 p.2))
        (hF.comp hm).aemeasurable, ← lintegral_map hF hm,
      GapConditionalDensity.map_prod_probPatch]
  rw [← htower]
  refine lintegral_congr fun x => ?_
  have hmx : Measurable fun y => v.weight (probPatch S q (probPatch A x y)) :=
    (measurable_weight_patch v S q).comp (Prescribed.measurable_patch_right A x)
  rw [sliceMass, ← lintegral_mul_const _ hmx]
  refine lintegral_congr fun y => ?_
  rw [hfA (probPatch A x y) x fun i hi => by simp [probPatch, hi]]

/-- The four slice masses satisfy the mixed increment bound across `A` and `B`. -/
private theorem sliceMass_cross (C c : ℝ)
    (h : ∀ q x y u z, x ≠ y →
      |v.energy (Function.update (Function.update q x u) y z) -
        v.energy (Function.update q x u) - v.energy (Function.update q y z) +
        v.energy q| ≤ C * Real.exp (-c * siteDist x y))
    (A B S : v.Sites) (hAB : Disjoint A B) (hAS : Disjoint A S)
    (hU : A ∪ B ∪ S = Finset.univ) (q q' : v.Array) (hq : ∀ i ∈ S, i ∉ B → q i = q' i)
    (x x' : v.Array) :
    sliceMass v S A q' x * sliceMass v S A q x' ≤
      ENNReal.ofReal (Real.exp (interaction C c A B)) *
        (sliceMass v S A q x * sliceMass v S A q' x') := by
  have hmx : ∀ p z : v.Array, Measurable fun y => v.weight (probPatch S p (probPatch A z y)) :=
    fun p z => (measurable_weight_patch v S p).comp (Prescribed.measurable_patch_right A z)
  unfold sliceMass
  rw [mul_comm (∫⁻ y, v.weight (probPatch S q' (probPatch A x y)) ∂_),
    ← lintegral_lintegral_mul (hmx q x').aemeasurable (hmx q' x).aemeasurable,
    ← lintegral_lintegral_mul (hmx q x).aemeasurable (hmx q' x').aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y' => ?_
  set r := probPatch S q (probPatch A x y) with hr
  set r' := probPatch S q' (probPatch A x y') with hr'
  have hrr : ∀ i ∉ B, r i = r' i := by
    intro i hiB
    by_cases hiS : i ∈ S
    · simp [hr, hr', probPatch, hiS, hq i hiS hiB]
    · have hiA : i ∈ A := by
        have : i ∈ A ∪ B ∪ S := hU ▸ Finset.mem_univ i
        simpa [hiB, hiS] using this
      simp [hr, hr', probPatch, hiS, hiA]
  have hnot : ∀ i ∈ A, i ∉ S := fun i hi => Finset.disjoint_left.mp hAS hi
  have e1 : probPatch (Finset.univ \ A) r x = r := by
    funext i
    by_cases hi : i ∈ A <;> simp [hr, probPatch, hi, hnot]
  have e2 : probPatch (Finset.univ \ A) r' x = r' := by
    funext i
    by_cases hi : i ∈ A <;> simp [hr', probPatch, hi, hnot]
  have e3 : probPatch (Finset.univ \ A) r x' = probPatch S q (probPatch A x' y) := by
    funext i
    by_cases hi : i ∈ A
    · simp [probPatch, hi, hnot i hi]
    · simp [hr, probPatch, hi]
  have e4 : probPatch (Finset.univ \ A) r' x' = probPatch S q' (probPatch A x' y') := by
    funext i
    by_cases hi : i ∈ A
    · simp [probPatch, hi, hnot i hi]
    · simp [hr', probPatch, hi]
  have hosc := GapDirectInfluence.oscillation_le v C c h A B hAB r r' hrr x x'
  rw [e1, e2, e3, e4] at hosc
  unfold VertexLaw.weight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  linarith

/-- Ratio bound for the weighted integrals of a function of the coordinates in `A`. -/
private theorem lintegral_cross (C c : ℝ)
    (h : ∀ q x y u z, x ≠ y →
      |v.energy (Function.update (Function.update q x u) y z) -
        v.energy (Function.update q x u) - v.energy (Function.update q y z) +
        v.energy q| ≤ C * Real.exp (-c * siteDist x y))
    (A B S : v.Sites) (hAB : Disjoint A B) (hAS : Disjoint A S)
    (hU : A ∪ B ∪ S = Finset.univ) (q q' : v.Array) (hq : ∀ i ∈ S, i ∉ B → q i = q' i)
    {f : v.Array → ℝ≥0∞} (hf : Measurable f)
    (hfA : ∀ z z' : v.Array, (∀ i ∈ A, z i = z' i) → f z = f z') :
    (∫⁻ z, v.weight (probPatch S q' z) * f z ∂Measure.pi fun _ => v.base) *
        (∫⁻ z, v.weight (probPatch S q z) ∂Measure.pi fun _ => v.base) ≤
      ENNReal.ofReal (Real.exp (interaction C c A B)) *
        ((∫⁻ z, v.weight (probPatch S q z) * f z ∂Measure.pi fun _ => v.base) *
          ∫⁻ z, v.weight (probPatch S q' z) ∂Measure.pi fun _ => v.base) := by
  have htot : ∀ p : v.Array,
      (∫⁻ z, v.weight (probPatch S p z) ∂Measure.pi fun _ => v.base) =
        ∫⁻ x, sliceMass v S A p x ∂Measure.pi fun _ => v.base := by
    intro p
    have h1 := lintegral_weight_mul v S A p (f := fun _ => 1) measurable_const fun _ _ _ => rfl
    simpa only [mul_one] using h1
  have hs := measurable_sliceMass v S A
  have hsf : ∀ p : v.Array, Measurable fun x => sliceMass v S A p x * f x :=
    fun p => (hs p).mul hf
  rw [lintegral_weight_mul v S A q' hf hfA, lintegral_weight_mul v S A q hf hfA, htot q, htot q',
    ← lintegral_lintegral_mul (hsf q').aemeasurable (hs q).aemeasurable,
    ← lintegral_lintegral_mul (hsf q).aemeasurable (hs q').aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x' => ?_
  have h1 := mul_le_mul_left (sliceMass_cross v C c h A B S hAB hAS hU q q' hq x x') (f x)
  rw [mul_right_comm]
  refine h1.trans_eq ?_
  ring

/-- The two prescribed laws of an event of the coordinates in `A` dominate each other. -/
private theorem given_le (C c : ℝ) (hinc : v.increments C c)
    (A B S : v.Sites) (hAB : Disjoint A B) (hAS : Disjoint A S)
    (hU : A ∪ B ∪ S = Finset.univ) (q q' : v.Array) (hq : ∀ i ∈ S, i ∉ B → q i = q' i)
    {E : Set v.Array} (hE : MeasurableSet E)
    (hEA : ∀ z z' : v.Array, (∀ i ∈ A, z i = z' i) → (z ∈ E ↔ z' ∈ E)) :
    v.given S q' E ≤ ENNReal.ofReal (Real.exp (interaction C c A B)) * v.given S q E := by
  have hf : Measurable (E.indicator (1 : v.Array → ℝ≥0∞)) := measurable_one.indicator hE
  have hfA : ∀ z z' : v.Array, (∀ i ∈ A, z i = z' i) →
      E.indicator (1 : v.Array → ℝ≥0∞) z = E.indicator 1 z' := by
    intro z z' hz
    classical
    simp only [Set.indicator_apply, hEA z z' hz, Pi.one_apply]
  have hpatch : ∀ p z : v.Array,
      E.indicator (1 : v.Array → ℝ≥0∞) (probPatch S p z) = E.indicator 1 z := by
    intro p z
    exact hfA _ _ fun i hi => by simp [probPatch, Finset.disjoint_left.mp hAS hi]
  set Z : v.Array → ℝ≥0∞ := fun p =>
    ∫⁻ z, v.weight (probPatch S p z) ∂Measure.pi fun _ => v.base with hZ
  set N : v.Array → ℝ≥0∞ := fun p =>
    ∫⁻ z, v.weight (probPatch S p z) * E.indicator 1 z ∂Measure.pi fun _ => v.base with hN
  have hlaw : ∀ p, v.given S p E = (Z p)⁻¹ * N p := by
    intro p
    rw [← lintegral_indicator_one hE, VertexLaw.given,
      Prescribed.lintegral_law (X := fun _ : Site v.w v.w => X) (fun _ => v.base) v.weight
        (v.measurable_energy.neg.exp).ennreal_ofReal S p hf]
    simp only [hpatch, hZ, hN]
  have hmass : ∀ p, Z p = ENNReal.ofReal (v.mass S p) := fun p =>
    (ofReal_integral_eq_lintegral_ofReal
      (GapDirectInfluence.integrable_and_mass_pos v C hinc.1 S p).1
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  have h0 : ∀ p, Z p ≠ 0 := fun p => by
    rw [hmass]
    exact (ENNReal.ofReal_pos.mpr
      (GapDirectInfluence.integrable_and_mass_pos v C hinc.1 S p).2).ne'
  have htop : ∀ p, Z p ≠ ∞ := fun p => by
    rw [hmass]
    exact ENNReal.ofReal_ne_top
  have hcross : N q' * Z q ≤ ENNReal.ofReal (Real.exp (interaction C c A B)) * (N q * Z q') :=
    lintegral_cross v C c hinc.2 A B S hAB hAS hU q q' hq hf hfA
  rw [hlaw, hlaw, ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul]
  refine ENNReal.div_le_of_le_mul ?_
  have h1 : N q' = N q' * Z q / Z q := (ENNReal.mul_div_cancel_right (h0 q) (htop q)).symm
  rw [h1]
  refine ENNReal.div_le_of_le_mul (hcross.trans_eq ?_)
  have h2 : N q = N q / Z q * Z q := (ENNReal.div_mul_cancel (h0 q) (htop q)).symm
  conv_lhs => rw [h2]
  ring

end SigmaModel.GapMixedInfluence

namespace SigmaModel

open Gap GapMixedInfluence

/-- `u.gap.across`, influence of everything behind a matched collar, P2:L5938–5944. -/
theorem GapMixedInfluence.proof : GapMixedInfluence.Stmt := by
  intro X _ v C c hC hc hinc A B S Q hAB hAS hU hQA q q' hq
  have hprob : ∀ p : v.Array, IsProbabilityMeasure (v.given S p) := fun p =>
    (((GapConditionalDensity.proof X v C c hC hc hinc).2.2 ∅ S
      (Finset.disjoint_empty_left _)).2 p).1
  have hr : Measurable fun (z : v.Array) (x : Q) => z x :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmarg : ∀ p : v.Array, IsProbabilityMeasure (marginal (v.given S p) Q) := fun p => by
    have := hprob p
    exact (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have := hmarg q
  have := hmarg q'
  have hI : 0 ≤ interaction C c A B :=
    mul_nonneg hC.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  refine tv_le_of_ofReal_mul_le _ _ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hI)) fun F hF => ?_
  rw [marginal, marginal, Measure.map_apply hr hF, Measure.map_apply hr hF]
  have h := given_le v C c hinc A B S hAB hAS hU q q' hq (hr hF) fun z z' hz => by
    have : (fun x : Q => z x) = fun x : Q => z' x := funext fun x => hz x (hQA x.2)
    simp only [Set.mem_preimage, this]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul]

end SigmaModel
