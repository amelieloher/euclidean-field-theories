module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Disintegration into aliases under multiplication on the momentum torus,
for the change of variables in paper line 3085. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus
open scoped ENNReal

private abbrev Torus := UnitAddTorus (Fin 4)

private def circleQuot (x : Fin 4 → ℝ) : Torus := fun i => x i

private theorem circleQuot_surj : Function.Surjective circleQuot := by
  intro p
  choose x hx using fun i : Fin 4 => QuotientAddGroup.mk_surjective (p i)
  exact ⟨x, funext hx⟩

private theorem circleQuot_nsmul (s : ℕ) (x : Fin 4 → ℝ) :
    circleQuot (s • x) = s • circleQuot x := by
  funext i
  exact AddCircle.coe_nsmul _

private theorem torus_nsmul_surj (s : ℕ) [NeZero s] :
    Function.Surjective (fun p : Torus => s • p) := by
  intro p
  obtain ⟨x, rfl⟩ := circleQuot_surj p
  refine ⟨circleQuot ((s : ℝ)⁻¹ • x), ?_⟩
  change s • circleQuot ((s : ℝ)⁻¹ • x) = circleQuot x
  rw [← circleQuot_nsmul]
  congr 1
  funext i
  simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s) : (s : ℝ) ≠ 0), one_mul]

/-- Multiplication by a positive integer preserves Haar measure on the momentum torus. -/
public theorem covariance_fold_measurePreserving (s : ℕ) [NeZero s] :
    MeasurePreserving (fun p : UnitAddTorus (Fin 4) => s • p) volume volume := by
  let f : Torus →+ Torus := nsmulAddMonoidHom s
  exact AddMonoidHom.measurePreserving (f := f) (μ := (volume : Measure Torus))
    (ν := (volume : Measure Torus)) (continuous_nsmul s) (torus_nsmul_surj s) rfl

/-- A measurable real representative in the unit half-open cube for each coarse momentum. -/
@[expose] public noncomputable def covariance_unitRepresentative (q : UnitAddTorus (Fin 4)) : Fin 4 → ℝ :=
  (measurableEquivPiIoc (0 : Fin 4 → ℝ) q).val

public theorem covariance_unitRepresentative_measurable : Measurable covariance_unitRepresentative :=
  measurable_subtype_coe.comp (measurableEquivPiIoc (0 : Fin 4 → ℝ)).measurable

private theorem representative_spec (q : Torus) : circleQuot (covariance_unitRepresentative q) = q :=
  (measurableEquivPiIoc (0 : Fin 4 → ℝ)).symm_apply_apply q

@[expose] public noncomputable def covariance_kernelPoint (s : ℕ) (k : Fin 4 → ZMod s) : UnitAddTorus (Fin 4) :=
  fun i => (((k i).val / (s : ℝ) : ℝ) : UnitAddCircle)

private theorem kernelPoint_fold (s : ℕ) [NeZero s] (k : Fin 4 → ZMod s) : s • covariance_kernelPoint s k = 0 := by
  change s • circleQuot (fun i => (k i).val / (s : ℝ)) = 0
  rw [← circleQuot_nsmul]
  funext i
  simp only [circleQuot, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne s))]
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(k i).val, by simp⟩

private theorem kernelPoint_spec (s : ℕ) [NeZero s] (p : Torus) (hp : s • p = 0) :
    ∃ k : Fin 4 → ZMod s, covariance_kernelPoint s k = p := by
  obtain ⟨x, rfl⟩ := circleQuot_surj p
  rw [← circleQuot_nsmul] at hp
  have hh (i : Fin 4) : ∃ n : ℤ, (n : ℝ) = (s : ℝ) * x i := by
    have hc := congrFun hp i
    exact ((AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hc).imp fun n hn => by simpa [nsmul_eq_mul] using hn
  choose a ha using hh
  refine ⟨fun i => (a i : ZMod s), funext fun i => ?_⟩
  let k := (a i : ZMod s)
  have he : x i = (k.val : ℝ) / s + ((a i / (s : ℤ) : ℤ) : ℝ) := by
    have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    have hdiv := Int.emod_add_mul_ediv (a i) (s : ℤ)
    rw [← ZMod.val_intCast] at hdiv
    have hc : (k.val : ℝ) + (s : ℝ) * ((a i / (s : ℤ) : ℤ) : ℝ) = (a i : ℝ) := by
      exact_mod_cast hdiv
    field_simp [hs]
    nlinarith only [ha i, hc]
  change (((k.val : ℝ) / s : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [he, QuotientAddGroup.mk_add]
  have hz : ((((a i / (s : ℤ) : ℤ) : ℝ)) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(a i / (s : ℤ)), by simp⟩
  rw [hz, add_zero]

private theorem kernelPoint_add (s : ℕ) [NeZero s] (k l : Fin 4 → ZMod s) :
    covariance_kernelPoint s (k + l) = covariance_kernelPoint s k + covariance_kernelPoint s l := by
  funext i
  let a := (k i).val + (l i).val
  have hcast : k i + l i = (a : ZMod s) := by simp [a, Nat.cast_add]
  have he : ((k i).val : ℝ) / s + ((l i).val : ℝ) / s =
      ((k i + l i).val : ℝ) / s + ((a / s : ℕ) : ℝ) := by
    have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    have hdiv := Nat.mod_add_div a s
    rw [← ZMod.val_natCast, ← hcast] at hdiv
    have hc : ((k i + l i).val : ℝ) + (s : ℝ) * ((a / s : ℕ) : ℝ) =
        ((k i).val : ℝ) + (l i).val := by exact_mod_cast hdiv
    field_simp [hs]
    linarith only [hc]
  change ((((k i + l i).val : ℝ) / s : ℝ) : UnitAddCircle) =
    (((k i).val / (s : ℝ) : ℝ) : UnitAddCircle) + (((l i).val / (s : ℝ) : ℝ) : UnitAddCircle)
  rw [← QuotientAddGroup.mk_add, he, QuotientAddGroup.mk_add]
  have hz : ((((a / s : ℕ) : ℝ)) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨((a / s : ℕ) : ℤ), by simp only [zsmul_eq_mul, Int.cast_natCast, mul_one]⟩
  rw [hz, add_zero]

@[expose] public noncomputable def covariance_aliasRoot (s : ℕ) (q : UnitAddTorus (Fin 4)) : UnitAddTorus (Fin 4) :=
  fun i => (((s : ℝ)⁻¹ * covariance_unitRepresentative q i : ℝ) : UnitAddCircle)

private theorem aliasRoot_fold (s : ℕ) [NeZero s] (q : Torus) :
    s • covariance_aliasRoot s q = q := by
  change s • circleQuot ((s : ℝ)⁻¹ • covariance_unitRepresentative q) = q
  rw [← circleQuot_nsmul]
  refine Eq.trans (congrArg circleQuot ?_) (representative_spec q)
  funext i
  simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s) : (s : ℝ) ≠ 0), one_mul]

/-- Average over the `s⁴` aliases on the fine torus. -/
@[expose] public noncomputable def covariance_aliasAverage (s : ℕ) [NeZero s]
    (F : UnitAddTorus (Fin 4) → ℝ) (q : UnitAddTorus (Fin 4)) : ℝ :=
  (s : ℝ)⁻¹ ^ 4 * ∑ k : Fin 4 → ZMod s, F (covariance_aliasRoot s q + covariance_kernelPoint s k)

public theorem covariance_aliasAverage_fold (s : ℕ) [NeZero s] (F : UnitAddTorus (Fin 4) → ℝ) (p : UnitAddTorus (Fin 4)) :
    covariance_aliasAverage s F (s • p) = (s : ℝ)⁻¹ ^ 4 * ∑ k : Fin 4 → ZMod s, F (p + covariance_kernelPoint s k) := by
  have hz : s • (p - covariance_aliasRoot s (s • p)) = 0 := by rw [nsmul_sub, aliasRoot_fold, sub_self]
  obtain ⟨l, hl⟩ := kernelPoint_spec s _ hz
  have hroot : p = covariance_aliasRoot s (s • p) + covariance_kernelPoint s l := by rw [hl, add_sub_cancel]
  unfold covariance_aliasAverage
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight (-l))
  intro k
  change F (covariance_aliasRoot s (s • p) + covariance_kernelPoint s k) = F (p + covariance_kernelPoint s (k + -l))
  conv_rhs => rw [hroot]
  rw [add_assoc, ← kernelPoint_add, add_left_comm, add_neg_cancel, add_zero]

private theorem average_comp_integrable (s : ℕ) [NeZero s] {F : Torus → ℝ} (hF : Integrable F) :
    Integrable (fun p => covariance_aliasAverage s F (s • p)) := by
  simp_rw [covariance_aliasAverage_fold]
  exact (integrable_finsetSum _ fun k _ => (measurePreserving_add_right volume (covariance_kernelPoint s k)).integrable_comp_of_integrable hF).const_mul _

/-- The average over aliases of a measurable function is measurable. -/
public theorem covariance_aliasAverage_measurable (s : ℕ) [NeZero s]
    {F : UnitAddTorus (Fin 4) → ℝ} (hF : Measurable F) :
    Measurable (covariance_aliasAverage s F) := by
  have hmroot : Measurable (covariance_aliasRoot s) := Measurable.of_eval fun i =>
    AddCircle.measurable_mk'.comp (measurable_const.mul
      ((measurable_pi_apply i).comp covariance_unitRepresentative_measurable))
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    hF.comp (hmroot.add_const (covariance_kernelPoint s k)))

/-- The averaging operator preserves integrability. -/
public theorem covariance_aliasAverage_integrable (s : ℕ) [NeZero s]
    {F : UnitAddTorus (Fin 4) → ℝ} (hFm : Measurable F) (hF : Integrable F) :
    Integrable (covariance_aliasAverage s F) :=
  ((covariance_fold_measurePreserving s).integrable_comp
    (covariance_aliasAverage_measurable s hFm).aestronglyMeasurable).mp (average_comp_integrable s hF)

/-- A fine-torus integral against a coarse test is the integral of the alias average
against that test on the coarse torus. -/
public theorem covariance_aliasAverage_integral (s : ℕ) [NeZero s]
    {F : UnitAddTorus (Fin 4) → ℝ} (hFm : Measurable F) (hF : Integrable F)
    (ϑ : C(UnitAddTorus (Fin 4), ℝ)) :
    ∫ p, ϑ (s • p) * F p = ∫ q, ϑ q * covariance_aliasAverage s F q := by
  classical
  have hpres := covariance_fold_measurePreserving s
  have hmavg := covariance_aliasAverage_measurable s hFm
  have hb : ∫ q, ϑ q * covariance_aliasAverage s F q =
      ∫ p, ϑ (s • p) * covariance_aliasAverage s F (s • p) := by
    have hh := integral_map (μ := (volume : Measure Torus)) hpres.measurable.aemeasurable
      (ϑ.continuous.measurable.mul hmavg).aestronglyMeasurable
    rwa [hpres.map_eq] at hh
  rw [hb]
  simp only [covariance_aliasAverage_fold]
  simp_rw [mul_left_comm (ϑ _) ((s : ℝ)⁻¹ ^ 4), Finset.mul_sum]
  have hterm (k : Fin 4 → ZMod s) :
      Integrable (fun p => ϑ (s • p) * F (p + covariance_kernelPoint s k)) :=
    ((measurePreserving_add_right volume (covariance_kernelPoint s k)).integrable_comp_of_integrable hF).bdd_mul
      (ϑ.continuous.comp (continuous_nsmul s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ϑ.norm_coe_le_norm (s • p))
  rw [integral_finsetSum _ (fun k _ => (hterm k).const_mul ((s : ℝ)⁻¹ ^ 4))]
  simp_rw [integral_const_mul]
  have heq (k : Fin 4 → ZMod s) :
      (∫ p, ϑ (s • p) * F (p + covariance_kernelPoint s k)) = ∫ p, ϑ (s • p) * F p := by
    simpa only [nsmul_add, kernelPoint_fold, add_zero] using
      integral_add_right_eq_self (μ := (volume : Measure Torus)) (fun p => ϑ (s • p) * F p) (covariance_kernelPoint s k)
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card (Fin 4 → ZMod s) = s ^ 4 by simp [ZMod.card]]
  push_cast
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s)), one_pow, one_mul]

end Phi44.Proofs
