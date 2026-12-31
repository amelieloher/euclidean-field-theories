module

public import Phi44.Defs.S7.FirstEnergy
public import Phi44.Proofs.S1314.GaussDom.Geometry
import Phi44.Proofs.S1314.GaussDom.Kernel
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Ring

/-! Splitting the shifted Gibbs density across a bond plane for the FSS
argument cited at paper line 4611. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GaussDom

variable {n : ℕ} [NeZero n]

noncomputable def onsite (mass g u : ℝ) : ℝ := mass / 2 * u ^ 2 + g / 4 * u ^ 4

noncomputable def boltzmannWeight (E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-E))

private theorem measurable_boltzmannWeight : Measurable boltzmannWeight := by
  unfold boltzmannWeight
  fun_prop

noncomputable def shiftedGradientEnergy (mass g : ℝ) (a x : TorusField n) : ℝ :=
  (∑ e : Bond n, ((x - a) e.head - (x - a) e.1) ^ 2) / 2 +
    ∑ i, onsite mass g (x i)

noncomputable def shiftedGradientPartition (mass g : ℝ) (a : TorusField n) : ℝ≥0∞ :=
  ∫⁻ x, boltzmannWeight (shiftedGradientEnergy mass g a x)

theorem shiftedGradientEnergy_zero (mass g : ℝ) (x : TorusField n) :
    shiftedGradientEnergy mass g 0 x = gibbsEnergy n mass g x := by
  simp only [shiftedGradientEnergy, sub_zero, Fintype.sum_prod_type, Bond.head,
    gibbsEnergy, torusGrad, onsite, div_eq_mul_inv]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem shiftedGradientPartition_eq_zero_of_equal_bonds (mass g : ℝ) (a : TorusField n)
    (ha : ∀ e : Bond n, a e.1 = a e.head) :
    shiftedGradientPartition mass g a = shiftedGradientPartition mass g (0 : TorusField n) := by
  unfold shiftedGradientPartition shiftedGradientEnergy
  apply lintegral_congr
  intro x
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, ← ha, sub_sub_sub_cancel_right]

private theorem continuous_shiftedGradientEnergy (mass g : ℝ) (a : TorusField n) :
    Continuous (fun x => shiftedGradientEnergy mass g a x) := by
  simp only [shiftedGradientEnergy, Pi.sub_apply, onsite]
  fun_prop

theorem integrable_shiftedGradientWeight (mass g : ℝ) (hg : 0 < g) (a : TorusField n) :
    Integrable (fun x => Real.exp (-shiftedGradientEnergy mass g a x)) := by
  let c := (1 - mass / 2) ^ 2 / g
  let f (z : ℝ) := Real.exp (c - z ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hprod : Integrable (fun s : TorusField n => ∏ i, f (s i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => f) (fun _ => hf)
  apply hprod.mono'
  · exact (Real.continuous_exp.comp (continuous_shiftedGradientEnergy mass g a).neg).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    simp only [f, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hgrad : 0 ≤ (∑ e : Bond n, ((x - a) e.head - (x - a) e.1) ^ 2) / 2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    have hsite (i : TorusSite n) : -onsite mass g (x i) ≤ c - x i ^ 2 := by
      have hq : 0 ≤ g / 4 * (x i ^ 2 - 2 * (1 - mass / 2) / g) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hexp : g / 4 * (x i ^ 2 - 2 * (1 - mass / 2) / g) ^ 2 =
          g / 4 * x i ^ 4 - (1 - mass / 2) * x i ^ 2 + c := by
        dsimp only [c]
        field_simp
        ring
      rw [hexp] at hq
      dsimp only [onsite]
      linarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsite i)
    simp only [Finset.sum_neg_distrib] at hsum
    unfold shiftedGradientEnergy
    linarith

theorem shiftedGradientPartition_eq_ofReal (mass g : ℝ) (hg : 0 < g) (a : TorusField n) :
    shiftedGradientPartition mass g a =
      ENNReal.ofReal (∫ x, Real.exp (-shiftedGradientEnergy mass g a x)) := by
  symm
  exact ofReal_integral_eq_lintegral_ofReal (integrable_shiftedGradientWeight mass g hg a)
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)

theorem shiftedGradientPartition_lt_top (mass g : ℝ) (hg : 0 < g) (a : TorusField n) :
    shiftedGradientPartition mass g a < ∞ := by
  rw [shiftedGradientPartition_eq_ofReal mass g hg]
  exact ENNReal.ofReal_lt_top

private theorem measurable_shiftedGradientWeight (mass g : ℝ) (a : TorusField n) :
    Measurable (fun x => boltzmannWeight (shiftedGradientEnergy mass g a x)) :=
  measurable_boltzmannWeight.comp (continuous_shiftedGradientEnergy mass g a).measurable

private abbrev HalfConfig (hn : Even n) (i : Fin 4) (q : ZMod n) := {x : TorusSite n // midpointLeft hn i q x} → ℝ

private noncomputable def midpointSpinEquiv (hn : Even n) (i : Fin 4) (q : ZMod n) :
    TorusField n ≃ᵐ HalfConfig hn i q × HalfConfig hn i q :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (midpointLeft hn i q)).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (midpointHalfEquiv hn i q)))

private theorem midpointSpinEquiv_apply_left (hn : Even n) (i : Fin 4) (q : ZMod n)
    (y : TorusField n) (x : {x // midpointLeft hn i q x}) :
    (midpointSpinEquiv hn i q y).1 x = y x.val := rfl

private theorem midpointSpinEquiv_apply_right (hn : Even n) (i : Fin 4) (q : ZMod n)
    (y : TorusField n) (x : {x // midpointLeft hn i q x}) :
    (midpointSpinEquiv hn i q y).2 x = y (midpointReflection hn i q x.val) := by
  let e := midpointHalfEquiv hn i q
  have hh := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ)
    (fun z : {z // ¬ midpointLeft hn i q z} => y z.val) (e.symm x)
  rw [Equiv.apply_symm_apply] at hh
  exact hh

private theorem midpointSpinEquiv_preserving (hn : Even n) (i : Fin 4) (q : ZMod n) :
    MeasurePreserving (midpointSpinEquiv hn i q) volume
      ((volume : Measure (HalfConfig hn i q)).prod volume) := by
  exact ((MeasurePreserving.id volume).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (midpointHalfEquiv hn i q))).comp
    (volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) (midpointLeft hn i q))

/-- Extend a half-shift to the other half by reflecting it in the seam. -/
def midpointDuplicate (hn : Even n) (i : Fin 4) (q : ZMod n)
    (u : {x : TorusSite n // midpointLeft hn i q x} → ℝ) : TorusField n :=
  fun x => if hx : midpointLeft hn i q x then u ⟨x, hx⟩
    else u ⟨midpointReflection hn i q x, (midpointReflection_left_iff hn i q x).mpr hx⟩

theorem midpointDuplicate_apply_left (hn : Even n) (i : Fin 4) (q : ZMod n)
    (u : {x : TorusSite n // midpointLeft hn i q x} → ℝ) (x : {x // midpointLeft hn i q x}) :
    midpointDuplicate hn i q u x.val = u x := by
  rw [midpointDuplicate, dite_eq_left x.property]

theorem midpointDuplicate_apply_right (hn : Even n) (i : Fin 4) (q : ZMod n)
    (u : {x : TorusSite n // midpointLeft hn i q x} → ℝ) (x : {x // midpointLeft hn i q x}) :
    midpointDuplicate hn i q u (midpointReflection hn i q x.val) = u x := by
  have hn' : ¬ midpointLeft hn i q (midpointReflection hn i q x.val) :=
    fun h => (midpointReflection_left_iff hn i q _).mp h x.property
  rw [midpointDuplicate, dite_eq_right hn']
  congr 1
  exact Subtype.ext (midpointReflection_involutive hn _ _ _)

private noncomputable def midpointHalfEnergy (hn : Even n) (i : Fin 4) (q : ZMod n) (mass g : ℝ)
    (a y : HalfConfig hn i q) : ℝ :=
  (∑ e : {e : Bond n // midpointLeftBond hn i q e},
    (y ⟨e.val.head, e.property.2⟩ - y ⟨e.val.1, e.property.1⟩) ^ 2) / 2 +
    ∑ x, (onsite mass g (y x + a x))

private noncomputable def midpointHalfWeight (hn : Even n) (i : Fin 4) (q : ZMod n) (mass g : ℝ)
    (a : HalfConfig hn i q) : HalfConfig hn i q → ℝ≥0∞ :=
  fun y => boltzmannWeight (midpointHalfEnergy hn i q mass g a y)

private theorem measurable_midpointHalfWeight (hn : Even n) (i : Fin 4) (q : ZMod n) (mass g : ℝ)
    (a : HalfConfig hn i q) : Measurable (midpointHalfWeight hn i q mass g a) := by
  unfold midpointHalfWeight midpointHalfEnergy onsite
  apply measurable_boltzmannWeight.comp
  fun_prop

private abbrev Seam (hn : Even n) (i : Fin 4) (q : ZMod n) :=
  {e : Bond n // midpointCrossingBond hn i q e}

private def midpointRead (hn : Even n) (i : Fin 4) (q : ZMod n) (y : HalfConfig hn i q) (e : Seam hn i q) : ℝ :=
  y (midpointCrossingSite hn i q e)

private theorem midpointRead_measurable (hn : Even n) (i : Fin 4) (q : ZMod n) : Measurable (midpointRead hn i q) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem shiftedGradientEnergy_split (mass g : ℝ) (a y : TorusField n)
    (hn : Even n) (i : Fin 4) (q : ZMod n) :
    let x := midpointSpinEquiv hn i q y
    shiftedGradientEnergy mass g a (y + a) =
      midpointHalfEnergy hn i q mass g (fun j => a j.val) x.1 +
      midpointHalfEnergy hn i q mass g (fun j => a (midpointReflection hn i q j.val)) x.2 +
      (∑ e : Seam hn i q, (midpointRead hn i q x.1 e - midpointRead hn i q x.2 e) ^ 2) / 2 := by
  dsimp only
  unfold shiftedGradientEnergy midpointHalfEnergy
  rw [add_sub_cancel_right]
  simp only [midpointSpinEquiv_apply_left, midpointSpinEquiv_apply_right,
    midpointRead, Pi.add_apply]
  rw [midpoint_site_sum hn i q (fun j => onsite mass g (y j + a j)),
    midpoint_bond_sum hn i q y (fun x z => (z - x) ^ 2) (fun _ _ => by ring)]
  have he : (∑ e : Seam hn i q, (y (midpointReflection hn i q (midpointCrossingSite hn i q e).val) -
      y (midpointCrossingSite hn i q e).val) ^ 2) =
      ∑ e : Seam hn i q, (y (midpointCrossingSite hn i q e).val -
        y (midpointReflection hn i q (midpointCrossingSite hn i q e).val)) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [he, add_div, add_div]
  abel

private theorem shiftedGradientPartition_pair (mass g : ℝ) (a : TorusField n)
    (hn : Even n) (i : Fin 4) (q : ZMod n) :
    shiftedGradientPartition mass g a =
      gaussianReflectionPair volume (midpointRead hn i q)
        (midpointHalfWeight hn i q mass g (fun j => a j.val))
        (midpointHalfWeight hn i q mass g (fun j => a (midpointReflection hn i q j.val)))
        (midpointRead_measurable hn i q)
        (measurable_midpointHalfWeight hn i q mass g _)
        (measurable_midpointHalfWeight hn i q mass g _) := by
  let e := midpointSpinEquiv hn i q
  let Z (x : TorusField n) := boltzmannWeight (shiftedGradientEnergy mass g a x)
  let F (p : HalfConfig hn i q × HalfConfig hn i q) :=
    midpointHalfWeight hn i q mass g (fun j => a j.val) p.1 *
      midpointHalfWeight hn i q mass g (fun j => a (midpointReflection hn i q j.val)) p.2 *
      ENNReal.ofReal (Real.exp (-(∑ j : Seam hn i q,
        (midpointRead hn i q p.1 j - midpointRead hn i q p.2 j) ^ 2) / 2))
  have hZ : Measurable Z := measurable_shiftedGradientWeight mass g a
  have ha : MeasurePreserving (fun y : TorusField n => y + a) volume volume :=
    measurePreserving_add_right volume a
  change (∫⁻ y, Z y) = ∫⁻ p, F p ∂volume.prod volume
  calc
    _ = ∫⁻ y, Z (y + a) := by
      rw [← lintegral_map hZ ha.measurable, ha.map_eq]
    _ = ∫⁻ y, F (e y) := by
      apply lintegral_congr
      intro y
      unfold Z F midpointHalfWeight boltzmannWeight
      rw [shiftedGradientEnergy_split mass g a y hn i q]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ = _ := (midpointSpinEquiv_preserving hn i q).lintegral_comp_emb e.measurableEmbedding F

/-- Reflection Cauchy–Schwarz for the two duplicated shifts of
the FSS argument cited at paper line 4611. -/
theorem shiftedGradientPartition_reflection (mass g : ℝ) (a : TorusField n)
    (hn : Even n) (i : Fin 4) (q : ZMod n) :
    shiftedGradientPartition mass g a ^ 2 ≤
      shiftedGradientPartition mass g (midpointDuplicate hn i q fun j => a j.val) *
        shiftedGradientPartition mass g
          (midpointDuplicate hn i q fun j => a (midpointReflection hn i q j.val)) := by
  let a₁ : HalfConfig hn i q := fun j => a j.val
  let a₂ : HalfConfig hn i q := fun j => a (midpointReflection hn i q j.val)
  rw [shiftedGradientPartition_pair mass g a hn i q,
    shiftedGradientPartition_pair mass g (midpointDuplicate hn i q a₁) hn i q,
    shiftedGradientPartition_pair mass g (midpointDuplicate hn i q a₂) hn i q]
  simp_rw [gaussianReflectionPair, midpointDuplicate_apply_left, midpointDuplicate_apply_right]
  exact gaussianReflectionPair_sq_le (midpointRead_measurable hn i q)
    (measurable_midpointHalfWeight hn i q mass g a₁) (measurable_midpointHalfWeight hn i q mass g a₂)

end Phi44.Proofs.GaussDom
