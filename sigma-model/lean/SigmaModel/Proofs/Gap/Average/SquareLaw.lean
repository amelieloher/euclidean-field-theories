module

public import SigmaModel.Defs.Gap.Actual
import SigmaModel.Proofs.Cal.ForwardCompose.Product
import SigmaModel.Proofs.Prob.Prescribed.Basic
import SigmaModel.Proofs.Prob.Prescribed.Kernel
import SigmaModel.Proofs.Prob.Prescribed.Tower
import Mathlib.Tactic.Linarith

/-!
# `GapAverage`: the law of a square in local labels

P2:L5819–5831. The values of a finite vertex law on a square of side `h`, read in the local
labels `Fin h × Fin h`, so that squares of different periods are compared. Given the exterior the
law is the normalised Boltzmann weight on the product of `h^2` copies of the base. A bound on the
ratio of the conditional densities of two squares gives the same bound between these laws, and
averaging over the exterior gives it for the unconditional marginals.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapAverage

open Gap

/-- The place of the square at `o` with the local label `i`. -/
@[expose] def place {w h : ℕ} (o : Site w w) (i : Fin h × Fin h) : Site w w :=
  o + ((i.1.val : ZMod w), (i.2.val : ZMod w))

theorem injective_place {w h : ℕ} [NeZero w] (hh : h ≤ w) (o : Site w w) :
    Function.Injective (place (h := h) o) := by
  have key : ∀ a b : Fin h, (a.val : ZMod w) = (b.val : ZMod w) → a = b := fun a b hab => by
    have h2 := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (a.isLt.trans_le hh),
      ZMod.val_natCast_of_lt (b.isLt.trans_le hh)] at h2
    exact Fin.ext h2
  intro i j hij
  have h1 := add_left_cancel hij
  rw [Prod.mk.injEq] at h1
  exact Prod.ext (key _ _ h1.1) (key _ _ h1.2)

theorem mem_square_iff {w h : ℕ} (o x : Site w w) :
    x ∈ square o h ↔ ∃ i : Fin h × Fin h, place o i = x := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨(⟨k.1, h1⟩, ⟨k.2, h2⟩), rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(i.1.val, i.2.val), ⟨i.1.isLt, i.2.isLt⟩, rfl⟩

variable {X : Type*} [MeasurableSpace X]

theorem measurable_squareRead {w h : ℕ} (o : Site w w) :
    Measurable (squareRead (h := h) (X := X) o) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

variable (v : VertexLaw X) {h : ℕ} (o : Site v.w v.w)

/-- The array with the values `a` on the square and the values of `q` elsewhere. -/
@[expose] noncomputable def paste (q : v.Array) (a : Fin h × Fin h → X) : v.Array :=
  Function.extend (place o) a q

/-- The law of the square at `o` given the values of `q` elsewhere, in local labels. -/
@[expose] noncomputable def squareLaw (v : VertexLaw X) (h : ℕ) (o : Site v.w v.w)
    (q : v.Array) : Measure (Fin h × Fin h → X) :=
  normalize ((Measure.pi fun _ : Fin h × Fin h => v.base).withDensity
    fun a => v.weight (paste v o q a))

private theorem measurable_paste (q : v.Array) (hh : h ≤ v.w) :
    Measurable fun a : Fin h × Fin h → X => paste v o q a := by
  refine Measurable.of_eval fun x => ?_
  by_cases hx : ∃ j, place (h := h) o j = x
  · obtain ⟨j, rfl⟩ := hx
    simp only [paste, (injective_place hh o).extend_apply]
    exact measurable_pi_apply j
  · simp only [paste, Function.extend_apply' _ _ _ hx]
    exact measurable_const

private theorem measurable_weight : Measurable v.weight :=
  (v.measurable_energy.neg.exp).ennreal_ofReal

variable (hh : h ≤ v.w)

include hh

private theorem squareRead_paste (q : v.Array) (a : Fin h × Fin h → X) :
    squareRead (h := h) o (paste v o q a) = a := by
  funext i
  exact (injective_place hh o).extend_apply a q i

private theorem paste_paste (q : v.Array) (a b : Fin h × Fin h → X) :
    paste v o (paste v o q a) b = paste v o q b := by
  funext x
  by_cases hx : ∃ j, place (h := h) o j = x
  · obtain ⟨j, rfl⟩ := hx
    simp only [paste, (injective_place hh o).extend_apply]
  · simp only [paste, Function.extend_apply' _ _ _ hx]

private theorem probPatch_compl (q y : v.Array) :
    probPatch (Finset.univ \ square o h) q y = paste v o q (squareRead (h := h) o y) := by
  funext x
  by_cases hx : ∃ j, place (h := h) o j = x
  · obtain ⟨j, rfl⟩ := hx
    have hj : place o j ∈ square o h := (mem_square_iff o _).mpr ⟨j, rfl⟩
    simp only [probPatch, Finset.mem_sdiff, Finset.mem_univ, true_and, hj, not_true_eq_false,
      ite_false, paste, (injective_place hh o).extend_apply]
    rfl
  · have hj : x ∉ square o h := fun c => hx ((mem_square_iff o _).mp c)
    simp only [probPatch, Finset.mem_sdiff, Finset.mem_univ, true_and, hj, not_false_eq_true,
      ite_true, paste, Function.extend_apply' _ _ _ hx]

private theorem measurePreserving_squareRead :
    MeasurePreserving (squareRead (h := h) (X := X) o)
      (Measure.pi fun _ : Site v.w v.w => v.base)
      (Measure.pi fun _ : Fin h × Fin h => v.base) :=
  CalForwardCompose.measurePreserving_pi_comp_injective v.base (place (h := h) o)
    (injective_place hh o)

/-- The conditional law given the exterior, read on the square, is `squareLaw`. -/
theorem given_map_squareRead (q : v.Array) :
    (v.given (Finset.univ \ square o h) q).map (squareRead (h := h) o) = squareLaw v h o q := by
  have hr := measurePreserving_squareRead v o hh
  have hg : Measurable fun a => v.weight (paste v o q a) :=
    (measurable_weight v).comp (measurable_paste v o q hh)
  have hw : (fun y => v.weight (probPatch (Finset.univ \ square o h) q y)) =
      (fun a => v.weight (paste v o q a)) ∘ squareRead (h := h) o := by
    funext y
    rw [probPatch_compl v o hh]
    rfl
  have hc : squareRead (h := h) o ∘ probPatch (Finset.univ \ square o h) q =
      squareRead (h := h) (X := X) o := by
    funext y
    rw [Function.comp_apply, probPatch_compl v o hh, squareRead_paste v o hh]
  have hmap : ((Measure.pi fun _ : Site v.w v.w => v.base).withDensity
        ((fun a => v.weight (paste v o q a)) ∘ squareRead (h := h) o)).map
          (squareRead (h := h) o) =
      (Measure.pi fun _ : Fin h × Fin h => v.base).withDensity
        fun a => v.weight (paste v o q a) := by
    ext A hA
    rw [Measure.map_apply hr.measurable hA, withDensity_apply _ (hr.measurable hA),
      withDensity_apply _ hA]
    exact hr.setLIntegral_comp_preimage hA hg
  rw [VertexLaw.given, probPrescribedLaw,
    Measure.map_map (measurable_squareRead o) (Prescribed.measurable_patch_right _ _), hc, hw,
    squareLaw, normalize, normalize, Measure.map_smul, hmap, ← hmap,
    Measure.map_apply hr.measurable MeasurableSet.univ, Set.preimage_univ]
  exact hr.measurable.aemeasurable

variable {B : ℝ} (hB : ∀ q : v.Array, |v.energy q| ≤ B)

include hB

private theorem integrable_paste (q : v.Array) :
    Integrable (fun a => Real.exp (-v.energy (paste v o q a)))
      (Measure.pi fun _ : Fin h × Fin h => v.base) := by
  refine Integrable.of_bound (C := Real.exp B)
    (Real.measurable_exp.comp (v.measurable_energy.comp
      (measurable_paste v o q hh)).neg).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  exact (neg_le_abs _).trans (hB _)

private theorem integral_paste_pos (q : v.Array) :
    0 < ∫ a, Real.exp (-v.energy (paste v o q a))
      ∂Measure.pi (fun _ : Fin h × Fin h => v.base) :=
  integral_exp_pos (integrable_paste v o hh hB q)

private theorem squareLaw_eq (q : v.Array) :
    squareLaw v h o q = (Measure.pi fun _ : Fin h × Fin h => v.base).withDensity fun a =>
      ENNReal.ofReal (Real.exp (-v.energy (paste v o q a)) /
        ∫ b, Real.exp (-v.energy (paste v o q b))
          ∂Measure.pi (fun _ : Fin h × Fin h => v.base)) := by
  have hZ := integral_paste_pos v o hh hB q
  have hg : Measurable fun a => v.weight (paste v o q a) :=
    (measurable_weight v).comp (measurable_paste v o q hh)
  have hm : ((Measure.pi fun _ : Fin h × Fin h => v.base).withDensity
        fun a => v.weight (paste v o q a)) Set.univ =
      ENNReal.ofReal (∫ b, Real.exp (-v.energy (paste v o q b))
        ∂Measure.pi (fun _ : Fin h × Fin h => v.base)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal (integrable_paste v o hh hB q)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rfl
  rw [squareLaw, normalize, hm, ← withDensity_smul _ hg]
  congr 1
  funext a
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]
  rfl

omit hB in
private theorem conditionalDensity_paste (q : v.Array) (a : Fin h × Fin h → X) :
    v.conditionalDensity (square o h) (Finset.univ \ square o h) (paste v o q a) =
      Real.exp (-v.energy (paste v o q a)) /
        ∫ b, Real.exp (-v.energy (paste v o q b))
          ∂Measure.pi (fun _ : Fin h × Fin h => v.base) := by
  have hnum : v.mass (square o h ∪ Finset.univ \ square o h) (paste v o q a) =
      Real.exp (-v.energy (paste v o q a)) := by
    have h1 : ∀ y : v.Array, probPatch Finset.univ (paste v o q a) y = paste v o q a :=
      fun y => by
        funext x
        simp [probPatch]
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    simp [VertexLaw.mass, h1]
  have hden : v.mass (Finset.univ \ square o h) (paste v o q a) =
      ∫ b, Real.exp (-v.energy (paste v o q b))
        ∂Measure.pi (fun _ : Fin h × Fin h => v.base) := by
    have hr := measurePreserving_squareRead v o hh
    have hf : Measurable fun b => Real.exp (-v.energy (paste v o q b)) :=
      Real.measurable_exp.comp (v.measurable_energy.comp (measurable_paste v o q hh)).neg
    rw [← hr.map_eq, integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable,
      VertexLaw.mass]
    simp only [probPatch_compl v o hh, paste_paste v o hh]
  rw [VertexLaw.conditionalDensity, hnum, hden]

omit hh hB in
/-- A bound on the ratio of the conditional densities of two squares with the same local values
bounds the law of one square by a multiple of the law of the other, for all exteriors. -/
theorem squareLaw_le (v v' : VertexLaw X) {h : ℕ} (o : Site v.w v.w) (o' : Site v'.w v'.w)
    (hbase : v.base = v'.base) (hh : h ≤ v.w) (hh' : h ≤ v'.w) {B B' A : ℝ}
    (hB : ∀ q : v.Array, |v.energy q| ≤ B) (hB' : ∀ q : v'.Array, |v'.energy q| ≤ B')
    (hcomp : ∀ (z : v.Array) (z' : v'.Array), squareRead (h := h) o z = squareRead (h := h) o' z' →
      |Real.log (v.conditionalDensity (square o h) (Finset.univ \ square o h) z /
        v'.conditionalDensity (square o' h) (Finset.univ \ square o' h) z')| ≤ A)
    (q : v.Array) (y : v'.Array) :
    squareLaw v h o q ≤ ENNReal.ofReal (Real.exp A) • squareLaw v' h o' y := by
  have hm : Measurable fun a => ENNReal.ofReal (Real.exp (-v'.energy (paste v' o' y a)) /
      ∫ b, Real.exp (-v'.energy (paste v' o' y b))
        ∂Measure.pi (fun _ : Fin h × Fin h => v.base)) :=
    ((Real.measurable_exp.comp (v'.measurable_energy.comp
      (measurable_paste v' o' y hh')).neg).div_const _).ennreal_ofReal
  rw [squareLaw_eq v o hh hB q, squareLaw_eq v' o' hh' hB' y, ← hbase,
    ← withDensity_smul _ hm]
  refine withDensity_mono (ae_of_all _ fun a => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := hcomp (paste v o q a) (paste v' o' y a)
    (by rw [squareRead_paste v o hh, squareRead_paste v' o' hh'])
  rw [conditionalDensity_paste v o hh, conditionalDensity_paste v' o' hh'] at hc
  have hp := div_pos (Real.exp_pos (-v.energy (paste v o q a))) (integral_paste_pos v o hh hB q)
  have hp' := div_pos (Real.exp_pos (-v'.energy (paste v' o' y a)))
    (integral_paste_pos v' o' hh' hB' y)
  rw [← hbase] at hc hp'
  have h1 := (abs_le.mp hc).2
  rw [Real.log_le_iff_le_exp (div_pos hp hp'), div_le_iff₀ hp'] at h1
  exact h1

omit hh hB

private theorem weight_bounds {B : ℝ} (hB : ∀ q : v.Array, |v.energy q| ≤ B) (q : v.Array) :
    ENNReal.ofReal (Real.exp (-B)) ≤ v.weight q ∧ v.weight q ≤ ENNReal.ofReal (Real.exp B) := by
  have h := abs_le.mp (hB q)
  constructor <;> refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_) <;>
    linarith [h.1, h.2]

private theorem given_empty (q : v.Array) : v.given ∅ q = v.law := by
  have h : probPatch (∅ : Finset (Site v.w v.w)) q = id := by
    funext y x
    simp [probPatch]
  rw [VertexLaw.given, probPrescribedLaw, h, Measure.map_id]
  rfl

/-- A vertex law with bounded energy is a probability. -/
theorem isProbabilityMeasure_law {B : ℝ} (hB : ∀ q : v.Array, |v.energy q| ≤ B) :
    IsProbabilityMeasure v.law := by
  have h := Prescribed.withDensity_mass_regular (Measure.pi fun _ : Site v.w v.w => v.base)
    v.weight _ _ (ENNReal.ofReal_pos.mpr (Real.exp_pos (-B))) ENNReal.ofReal_lt_top
    (weight_bounds v hB)
  exact ⟨by rw [VertexLaw.law, normalize, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h.1 h.2]⟩

/-- All conditional laws of a vertex law with bounded energy are probabilities. -/
theorem isProbabilityMeasure_given {B : ℝ} (hB : ∀ q : v.Array, |v.energy q| ≤ B)
    (P : v.Sites) (q : v.Array) : IsProbabilityMeasure (v.given P q) := by
  have h := Prescribed.weight_mass (fun _ : Site v.w v.w => v.base) v.weight _ _
    (ENNReal.ofReal_pos.mpr (Real.exp_pos (-B))) ENNReal.ofReal_lt_top
    (weight_bounds v hB) P q
  have : IsProbabilityMeasure (normalize ((Measure.pi fun _ : Site v.w v.w => v.base).withDensity
      fun y => v.weight (probPatch P q y))) :=
    ⟨by rw [normalize, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1 h.2]⟩
  exact (Measure.isProbabilityMeasure_map_iff
    (Prescribed.measurable_patch_right P q).aemeasurable).mpr this

/-- The marginal of the law on a square is the average of the conditional laws. -/
theorem law_map_squareRead_apply (hh : h ≤ v.w) {B : ℝ}
    (hB : ∀ q : v.Array, |v.energy q| ≤ B) {A : Set (Fin h × Fin h → X)} (hA : MeasurableSet A) :
    v.law.map (squareRead (h := h) o) A = ∫⁻ q, squareLaw v h o q A ∂v.law := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨q₀⟩ : Nonempty v.Array := inferInstance
  have hlo := ENNReal.ofReal_pos.mpr (Real.exp_pos (-B))
  have hhi : ENNReal.ofReal (Real.exp B) < ∞ := ENNReal.ofReal_lt_top
  obtain ⟨K, hK, hKe⟩ := ProbPrescribedKernel.proof (Site v.w v.w) (fun _ => X)
    (fun _ => v.base) v.weight _ _ hlo hhi (measurable_weight v) (weight_bounds v hB)
  have := hK (Finset.univ \ square o h)
  have ht := ProbPrescribedTower.proof (Site v.w v.w) (fun _ => X)
    (fun _ => v.base) v.weight _ _ hlo hhi (measurable_weight v) (weight_bounds v hB)
    ∅ (Finset.univ \ square o h) (Finset.empty_subset _) q₀ (K (Finset.univ \ square o h))
    (fun y => hKe _ y)
  change (v.given ∅ q₀).bind (K (Finset.univ \ square o h)) = v.given ∅ q₀ at ht
  rw [given_empty] at ht
  have hm := measurable_squareRead (X := X) (h := h) o
  rw [Measure.map_apply hm hA]
  conv_lhs => rw [← ht]
  rw [Measure.bind_apply (hm hA) (Kernel.aemeasurable _)]
  refine lintegral_congr fun q => ?_
  rw [hKe, ← given_map_squareRead v o hh q, Measure.map_apply hm hA]
  rfl

end SigmaModel.GapAverage
