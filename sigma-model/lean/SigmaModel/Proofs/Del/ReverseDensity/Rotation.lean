module

public import SigmaModel.Defs.Spins
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The shortest rotation of one spin into another, for u.del.reverseDensity
The composition of two reflections takes `a` to `b`, is at operator distance the
chord from the identity, and depends measurably on `a`, `b` and the argument, also
at antipodal pairs (P2:L3776, Paper 1 L3830).
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.DelReverseDensity

variable {n : ℕ}

/-- Reflect in the hyperplane orthogonal to `a`, then in the one orthogonal to `-a - b`. -/
@[expose] noncomputable def shortRot (a b : Sph n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  (ℝ ∙ (a : Amb n))ᗮ.reflection.trans (ℝ ∙ (-(a : Amb n) - (b : Amb n)))ᗮ.reflection

theorem reflection_orth_singleton (u v : Amb n) :
    (ℝ ∙ u)ᗮ.reflection v = v - (2 * (⟪u, v⟫ / ‖u‖^2)) • u := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [two_smul, two_mul, add_smul]
  abel

theorem shortRot_apply (a b : Sph n) (v : Amb n) :
    shortRot a b v = (v - (2 * ⟪(a : Amb n), v⟫) • (a : Amb n)) -
      (2 * (⟪(a : Amb n) + b, v - (2 * ⟪(a : Amb n), v⟫) • (a : Amb n)⟫ /
        ‖(a : Amb n) + b‖^2)) • ((a : Amb n) + b) := by
  have ha : ‖(a : Amb n)‖ = 1 := norm_eq_of_mem_sphere a
  have h : -(a : Amb n) - (b : Amb n) = -((a : Amb n) + b) := by abel
  simp only [shortRot, LinearIsometryEquiv.trans_apply]
  rw [reflection_orth_singleton, reflection_orth_singleton, ha, h]
  simp only [one_pow, div_one, inner_neg_left, norm_neg, neg_div, mul_neg, neg_smul,
    smul_neg, neg_neg]

theorem shortRot_spin (a b : Sph n) : shortRot a b (a : Amb n) = b := by
  have ha : ‖(a : Amb n)‖ = 1 := norm_eq_of_mem_sphere a
  have hb : ‖(b : Amb n)‖ = 1 := norm_eq_of_mem_sphere b
  have h1 : (ℝ ∙ (a : Amb n))ᗮ.reflection (a : Amb n) = -(a : Amb n) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  simp only [shortRot, LinearIsometryEquiv.trans_apply, h1]
  exact Submodule.reflection_sub (by rw [norm_neg, ha, hb])

theorem rotSpin_shortRot (a b : Sph n) : rotSpin (shortRot a b) a = b :=
  Subtype.ext (shortRot_spin a b)

private theorem gram_nonneg (a b v : Amb n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ⟪a, b⟫^2 < 1) :
    ⟪a, v⟫^2 + ⟪b, v⟫^2 - 2 * ⟪a, b⟫ * ⟪a, v⟫ * ⟪b, v⟫ ≤ (1 - ⟪a, b⟫^2) * ‖v‖^2 := by
  set c := ⟪a, b⟫ with hcd
  set α := ⟪a, v⟫ with hα
  set β := ⟪b, v⟫ with hβ
  have hw : 0 ≤ ‖(1 - c^2) • v - (α - c * β) • a - (β - c * α) • b‖^2 := sq_nonneg _
  have he : ‖(1 - c^2) • v - (α - c * β) • a - (β - c * α) • b‖^2 =
      (1 - c^2) * ((1 - c^2) * ‖v‖^2 - (α^2 + β^2 - 2 * c * α * β)) := by
    have hva : ⟪v, a⟫ = α := by rw [real_inner_comm]
    have hvb : ⟪v, b⟫ = β := by rw [real_inner_comm]
    have hba : ⟪b, a⟫ = c := by rw [real_inner_comm]
    have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
    have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
    have hvv : ⟪v, v⟫ = ‖v‖^2 := real_inner_self_eq_norm_sq v
    rw [← real_inner_self_eq_norm_sq ((1 - c^2) • v - (α - c * β) • a - (β - c * α) • b)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hva, hvb, hba, haa, hbb, hvv, ← hα, ← hβ, ← hcd]
    ring
  rw [he] at hw
  have := nonneg_of_mul_nonneg_right hw (by linarith : (0 : ℝ) < 1 - c^2)
  linarith

private theorem shortRot_sub_le (a b : Sph n) (v : Amb n) :
    ‖shortRot a b v - v‖ ≤ dist a b * ‖v‖ := by
  have ha : ‖(a : Amb n)‖ = 1 := norm_eq_of_mem_sphere a
  have hb : ‖(b : Amb n)‖ = 1 := norm_eq_of_mem_sphere b
  have hd : dist a b = ‖(a : Amb n) - b‖ := by rw [Subtype.dist_eq, dist_eq_norm]
  by_cases hu : (a : Amb n) + b = 0
  · have hab : (b : Amb n) = -a := eq_neg_of_add_eq_zero_right hu
    have h2 : dist a b = 2 := by
      rw [hd, hab, sub_neg_eq_add, ← two_smul ℝ, norm_smul, ha]; simp
    rw [shortRot_apply, hu, smul_zero, sub_zero, h2, sub_sub_cancel_left, norm_neg,
      norm_smul, ha, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_real_inner_le_norm (a : Amb n) v
    rw [ha, one_mul] at this
    linarith
  set c := ⟪(a : Amb n), (b : Amb n)⟫ with hc
  set α := ⟪(a : Amb n), v⟫ with hα
  set β := ⟪(b : Amb n), v⟫ with hβ
  have hba : ⟪(b : Amb n), (a : Amb n)⟫ = c := by rw [real_inner_comm]
  have hu2 : ‖(a : Amb n) + b‖^2 = 2 + 2 * c := by
    rw [norm_add_sq_real, ha, hb]; ring
  have hcm : -1 < c := by
    have : 0 < ‖(a : Amb n) + b‖^2 := pow_pos (norm_pos_iff.2 hu) 2
    linarith
  have h1c : (1 + c) ≠ 0 := by linarith
  have hinner : ⟪(a : Amb n) + b, v - (2 * α) • (a : Amb n)⟫ =
      α + β - 2 * α * (1 + c) := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hba, ← hα, ← hβ]
    ring
  have hD : shortRot a b v - v =
      (2 * α) • (b : Amb n) - ((α + β) / (1 + c)) • ((a : Amb n) + b) := by
    rw [shortRot_apply, ← hα, hinner, hu2]
    have : 2 * ((α + β - 2 * α * (1 + c)) / (2 + 2 * c)) = (α + β) / (1 + c) - 2 * α := by
      have : (2 + 2 * c) ≠ 0 := by intro h; apply h1c; linarith
      field_simp
    rw [this]
    module
  have hsq : ‖shortRot a b v - v‖^2 =
      2 * (α^2 + β^2 - 2 * c * α * β) / (1 + c) := by
    rw [hD, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, hu2, hb,
      real_inner_smul_left, real_inner_smul_right, inner_add_right, hba,
      real_inner_self_eq_norm_sq, hb, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    ring
  have hab2 : ‖(a : Amb n) - b‖^2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, ha, hb, ← hc]; ring
  have hcle : c ≤ 1 := by
    have := real_inner_le_norm (a : Amb n) (b : Amb n)
    rwa [ha, hb, mul_one] at this
  have hfin : ‖shortRot a b v - v‖^2 ≤ (dist a b * ‖v‖)^2 := by
    rw [hsq, mul_pow, hd, hab2]
    rcases eq_or_lt_of_le hcle with h1 | h1
    · have hab : (a : Amb n) = b := by
        have : ‖(a : Amb n) - b‖^2 = 0 := by rw [hab2, h1]; ring
        exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 this))
      have hαβ : α = β := by rw [hα, hβ, hab]
      rw [h1, hαβ]
      ring_nf
      exact le_refl _
    · have hg := gram_nonneg (a : Amb n) b v ha hb (by rw [← hc]; nlinarith)
      rw [← hc, ← hα, ← hβ] at hg
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hfin

theorem norm_shortRot_sub_id (a b : Sph n) :
    ‖(shortRot a b).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (Amb n)‖ = dist a b := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun v => ?_
    exact shortRot_sub_le a b v
  · have h := ContinuousLinearMap.le_opNorm
      ((shortRot a b).toContinuousLinearEquiv.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Amb n)) (a : Amb n)
    have ha : ‖(a : Amb n)‖ = 1 := norm_eq_of_mem_sphere a
    have hv : ((shortRot a b).toContinuousLinearEquiv.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Amb n)) (a : Amb n) = (b : Amb n) - a := by
      change shortRot a b (a : Amb n) - (a : Amb n) = _
      rw [shortRot_spin]
    rw [hv, ha, mul_one] at h
    rwa [Subtype.dist_eq, dist_comm, dist_eq_norm]

/-- Joint measurability in the two spins and the argument. -/
theorem measurable_shortRot {α : Type*} [MeasurableSpace α] {a b v : α → Sph n}
    (ha : Measurable a) (hb : Measurable b) (hv : Measurable v) :
    Measurable (fun z => rotSpin (shortRot (a z) (b z)) (v z)) := by
  refine Measurable.subtype_mk ?_
  have h : (fun z => shortRot (a z) (b z) (v z : Amb n)) = fun z =>
      ((v z : Amb n) - (2 * ⟪(a z : Amb n), v z⟫) • (a z : Amb n)) -
      (2 * (⟪(a z : Amb n) + b z, (v z : Amb n) - (2 * ⟪(a z : Amb n), v z⟫) • (a z : Amb n)⟫ /
        ‖(a z : Amb n) + b z‖^2)) • ((a z : Amb n) + b z) :=
    funext fun z => shortRot_apply _ _ _
  change Measurable (fun z => shortRot (a z) (b z) (v z : Amb n))
  rw [h]
  have ha' : Measurable (fun z => (a z : Amb n)) := measurable_subtype_coe.comp ha
  have hb' : Measurable (fun z => (b z : Amb n)) := measurable_subtype_coe.comp hb
  have hv' : Measurable (fun z => (v z : Amb n)) := measurable_subtype_coe.comp hv
  have hi : Measurable (fun z => ⟪(a z : Amb n), v z⟫) := ha'.inner (𝕜 := ℝ) hv'
  have h1 : Measurable (fun z => (v z : Amb n) - (2 * ⟪(a z : Amb n), v z⟫) • (a z : Amb n)) :=
    hv'.sub ((hi.const_mul 2).smul ha')
  have hj : Measurable (fun z => ⟪(a z : Amb n) + b z,
      (v z : Amb n) - (2 * ⟪(a z : Amb n), v z⟫) • (a z : Amb n)⟫) :=
    (ha'.add hb').inner (𝕜 := ℝ) h1
  exact h1.sub (((hj.div ((ha'.add hb').norm.pow_const 2)).const_mul 2).smul (ha'.add hb'))

end SigmaModel.DelReverseDensity
