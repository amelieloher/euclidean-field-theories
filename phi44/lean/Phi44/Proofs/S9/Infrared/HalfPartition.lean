module

public import Phi44.Proofs.S9.Infrared.ReflectionCopy
public import Phi44.Proofs.S9.Infrared.ShiftedPartition
import Phi44.Proofs.S9.Infrared.ReflectionInequality
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Half-volume spin configurations and the crossing partition -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace Phi44.Proofs.Infrared

variable {N : ℕ} [NeZero N]
variable (i : Fin 4) (a : ZMod N) (hi : Even N)

private abbrev Half := {x : TorusSite N // inPositiveHalf i a x} → ℝ
private abbrev Inside := {b : Bond N // interior i a true b}
private abbrev Across := {b : Bond N // crossing i a b}

private def joinHalves (p : Half i a × Half i a) (x : TorusSite N) : ℝ :=
  if hx : inPositiveHalf i a x then p.1 ⟨x, hx⟩
  else p.2 ⟨reflectSite i a x, (inPositiveHalf_reflectSite i a hi x).2 hx⟩

private theorem joinHalves_pos (p : Half i a × Half i a) (x : TorusSite N)
    (hx : inPositiveHalf i a x) :
    joinHalves i a hi p x = p.1 ⟨x, hx⟩ := dite_eq_left hx

private theorem joinHalves_reflect (p : Half i a × Half i a) (x : TorusSite N)
    (hx : inPositiveHalf i a x) : joinHalves i a hi p (reflectSite i a x) = p.2 ⟨x, hx⟩ := by
  have hn : ¬ inPositiveHalf i a (reflectSite i a x) := fun h =>
    (inPositiveHalf_reflectSite i a hi x).1 h hx
  unfold joinHalves
  rw [dite_eq_right hn]
  apply congrArg p.2
  apply Subtype.ext
  exact reflectSite_involutive i a x

private theorem measurable_joinHalves :
    Measurable (joinHalves i a hi) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : inPositiveHalf i a x
  · simpa only [joinHalves, dite_eq_left hx, Function.comp_def] using
      (measurable_pi_apply (⟨x, hx⟩ : {x : TorusSite N // inPositiveHalf i a x})).comp
        (measurable_fst : Measurable (Prod.fst : Half i a × Half i a → Half i a))
  · simpa only [joinHalves, dite_eq_right hx, Function.comp_def] using
      (measurable_pi_apply (⟨reflectSite i a x, (inPositiveHalf_reflectSite i a hi x).2 hx⟩ :
        {x : TorusSite N // inPositiveHalf i a x})).comp
        (measurable_snd : Measurable (Prod.snd : Half i a × Half i a → Half i a))

private theorem map_joinHalves (ν : Measure ℝ) [IsFiniteMeasure ν] :
    let η : Measure (Half i a) := Measure.pi (fun _ => ν)
    Measure.map (joinHalves i a hi) (η.prod η) = Measure.pi (fun _ => ν) := by
  dsimp only
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_joinHalves i a hi) (MeasurableSet.univ_pi hs)]
  have hpre : joinHalves i a hi ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun x : {x : TorusSite N // inPositiveHalf i a x} => s x.1) ×ˢ
      (Set.univ.pi fun x : {x : TorusSite N // inPositiveHalf i a x} => s (reflectSite i a x.1)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun x => joinHalves_pos i a hi p x x.property ▸ h x,
        fun x => joinHalves_reflect i a hi p x x.property ▸ h (reflectSite i a x)⟩
    · rintro ⟨hl, hr⟩ x
      by_cases hx : inPositiveHalf i a x
      · rw [joinHalves_pos i a hi p x hx]
        exact hl ⟨x, hx⟩
      · have hp := (inPositiveHalf_reflectSite i a hi x).2 hx
        have hh := hr ⟨reflectSite i a x, hp⟩
        change p.2 ⟨reflectSite i a x, hp⟩ ∈ s (reflectSite i a (reflectSite i a x)) at hh
        rw [reflectSite_involutive] at hh
        simpa only [joinHalves, dite_eq_right hx] using hh
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  let e : {x : TorusSite N // inPositiveHalf i a x} ≃ {x : TorusSite N // ¬ inPositiveHalf i a x} :=
    ⟨fun x => ⟨reflectSite i a x, fun h => (inPositiveHalf_reflectSite i a hi x).1 h x.property⟩,
      fun x => ⟨reflectSite i a x, (inPositiveHalf_reflectSite i a hi x).2 x.property⟩,
      fun x => Subtype.ext (reflectSite_involutive i a x),
      fun x => Subtype.ext (reflectSite_involutive i a x)⟩
  rw [← Fintype.prod_subtype_mul_prod_subtype (inPositiveHalf i a) (fun x => ν (s x))]
  congr 1
  exact Equiv.prod_comp e (fun x => ν (s x.1))

private noncomputable def insideShift (s : Bool) (h : Bond N → ℝ) (b : Inside i a) : ℝ :=
  if s then h b.val else reflectSign i b.val * h (reflectBond i a b.val)

include hi in
private theorem insideShift_copy (s t : Bool) (h : Bond N → ℝ) (b : Inside i a) :
    insideShift i a t (copyShift i a s h) b = insideShift i a s h b := by
  have hr : interior i a false (reflectBond i a b.val) :=
    (interior_reflectBond i a hi false b.val).2 b.property
  cases s <;> cases t
  · simp only [insideShift, Bool.false_eq_true, ite_false]
    rw [copyShift_of_interior i a false h hr]
  · simp only [insideShift, Bool.false_eq_true, ite_false, ite_true]
    exact copyShift_of_other i a false h b.property
  · simp only [insideShift, Bool.false_eq_true, ite_false, ite_true]
    rw [copyShift_of_other i a true h hr, reflectSign_reflectBond, reflectBond_involutive,
      ← mul_assoc, ← pow_two, reflectSign_sq, one_mul]
  · exact copyShift_of_interior i a true h b.property

private noncomputable def innerExponent (J : ℝ) (s : Bool) (h : Bond N → ℝ)
    (u : Half i a) : ℝ :=
  -(J / 2) * ∑ b : Inside i a,
    (u ⟨bondHead b.val, b.property.2.mpr rfl⟩ - u ⟨b.val.1, b.property.1.mpr rfl⟩ -
      insideShift i a s h b)^2

private def front (b : Across i a) : {x : TorusSite N // inPositiveHalf i a x} :=
  if hx : inPositiveHalf i a b.val.1 then ⟨b.val.1, hx⟩
  else ⟨bondHead b.val, by
    by_contra hn
    apply b.property
    exact ⟨fun hp => (hx hp).elim, fun hp => (hn hp).elim⟩⟩

private noncomputable def crossShift (h : Bond N → ℝ) (b : Across i a) : ℝ :=
  if inPositiveHalf i a b.val.1 then -h b.val else h b.val

private theorem crossEnergy (h : Bond N → ℝ) (p : Half i a × Half i a)
    (b : Across i a) :
    (Bond.gradient (joinHalves i a hi p) b.val - h b.val)^2 =
      (p.1 (front i a b) - p.2 (front i a b) - crossShift i a h b)^2 := by
  have hxy := (reflectSite_eq_head_of_cross i a hi _ _ b.property).2
  change reflectSite i a b.val.1 = bondHead b.val at hxy
  change (joinHalves i a hi p (bondHead b.val) - joinHalves i a hi p b.val.1 - h b.val)^2 = _
  by_cases hx : inPositiveHalf i a b.val.1
  · simp only [front, dite_eq_left hx, crossShift, ite_eq_left hx]
    rw [← hxy, joinHalves_pos i a hi p _ hx, joinHalves_reflect i a hi p _ hx]
    ring
  · have hp := (inPositiveHalf_reflectSite i a hi b.val.1).2 hx
    rw [hxy] at hp
    have hr : reflectSite i a (bondHead b.val) = b.val.1 := by rw [← hxy, reflectSite_involutive]
    simp only [front, dite_eq_right hx, crossShift, ite_eq_right hx]
    rw [← hr, joinHalves_pos i a hi p _ hp, joinHalves_reflect i a hi p _ hp]

private theorem leftEnergy (h : Bond N → ℝ) (p : Half i a × Half i a)
    (b : Inside i a) :
    (Bond.gradient (joinHalves i a hi p) b.val - h b.val)^2 =
      (p.1 ⟨bondHead b.val, b.property.2.mpr rfl⟩ -
        p.1 ⟨b.val.1, b.property.1.mpr rfl⟩ - insideShift i a true h b)^2 := by
  change (joinHalves i a hi p (bondHead b.val) - joinHalves i a hi p b.val.1 - h b.val)^2 = _
  rw [joinHalves_pos i a hi p _ (b.property.2.mpr rfl),
    joinHalves_pos i a hi p _ (b.property.1.mpr rfl)]
  rfl

private theorem rightEnergy (h : Bond N → ℝ) (p : Half i a × Half i a)
    (b : Inside i a) :
    (Bond.gradient (joinHalves i a hi p) (reflectBond i a b.val) - h (reflectBond i a b.val))^2 =
      (p.2 ⟨bondHead b.val, b.property.2.mpr rfl⟩ -
        p.2 ⟨b.val.1, b.property.1.mpr rfl⟩ - insideShift i a false h b)^2 := by
  rw [gradient_reflectBond]
  change (reflectSign i b.val * (joinHalves i a hi p (reflectSite i a (bondHead b.val)) -
    joinHalves i a hi p (reflectSite i a b.val.1)) - h (reflectBond i a b.val))^2 = _
  rw [joinHalves_reflect i a hi p _ (b.property.2.mpr rfl),
    joinHalves_reflect i a hi p _ (b.property.1.mpr rfl)]
  simp only [insideShift, Bool.false_eq_true, ite_false, reflectSign]
  split <;> ring

private def boundRead (u : Half i a) (b : Across i a) : ℝ := u (front i a b)

private noncomputable def boundShift (h : Bond N → ℝ) : Across i a → ℝ :=
  fun b => crossShift i a h b / 2

private theorem sum_shifted_bond_exponents (J : ℝ) (h : Bond N → ℝ)
    (p : Half i a × Half i a) :
    -(J / 2) * (∑ b : Bond N, (Bond.gradient (joinHalves i a hi p) b - h b)^2) =
      innerExponent i a J true h p.1 + innerExponent i a J false h p.2 +
      (-(J / 2) * ∑ b : Across i a,
        ((boundRead i a p.1 - boundShift i a h) b -
          (boundRead i a p.2 + boundShift i a h) b)^2) := by
  rw [sum_bonds_by_cut i a]
  conv_lhs =>
    rw [← (reflectInterior i a hi).sum_comp (fun b =>
      (Bond.gradient (joinHalves i a hi p) b.val - h b.val)^2)]
  have hb (b : Inside i a) : ((reflectInterior i a hi) b).val = reflectBond i a b.val := rfl
  simp only [hb, leftEnergy i a hi, rightEnergy i a hi, crossEnergy i a hi,
    innerExponent, mul_add]
  congr 2
  apply Finset.sum_congr rfl
  intro b _
  simp only [boundRead, boundShift, Pi.sub_apply, Pi.add_apply]
  ring

private theorem measurable_innerExponent (J : ℝ) (s : Bool) (h : Bond N → ℝ) :
    Measurable (innerExponent i a J s h) := by
  unfold innerExponent
  fun_prop

private noncomputable def halfMeasure (ν : Measure ℝ) (J : ℝ) (s : Bool)
    (h : Bond N → ℝ) : Measure (Half i a) :=
  (Measure.pi fun _ => ν).withDensity fun u => ENNReal.ofReal (Real.exp (innerExponent i a J s h u))

private theorem halfMeasure_finite (ν : Measure ℝ) [IsFiniteMeasure ν] {J : ℝ} (hJ : 0 ≤ J)
    (s : Bool) (h : Bond N → ℝ) : IsFiniteMeasure (halfMeasure i a ν J s h) := by
  unfold halfMeasure
  apply isFiniteMeasure_withDensity
  have hb (u : Half i a) : ENNReal.ofReal (Real.exp (innerExponent i a J s h u)) ≤ 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, Real.exp_le_one_iff]
    unfold innerExponent
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hh := lintegral_mono (μ := Measure.pi fun _ => ν) hb
  rw [lintegral_const] at hh
  have hfinite := measure_lt_top (Measure.pi (fun _ => ν) : Measure (Half i a)) Set.univ
  rw [one_mul] at hh
  exact (hh.trans_lt hfinite).ne

include hi in
private theorem halfMeasure_copy (ν : Measure ℝ) (J : ℝ) (s t : Bool)
    (h : Bond N → ℝ) :
    halfMeasure i a ν J t (copyShift i a s h) = halfMeasure i a ν J s h := by
  unfold halfMeasure innerExponent
  simp_rw [insideShift_copy i a hi]

omit [NeZero N] in
private theorem boundShift_copy (s : Bool) (h : Bond N → ℝ) :
    boundShift i a (copyShift i a s h) = 0 := by
  funext b
  rw [boundShift, crossShift, copyShift_of_crossing i a s h b.property]
  split <;> simp

omit [NeZero N] in
private theorem measurable_boundRead :
    Measurable (boundRead i a) :=
  Measurable.of_eval fun b => measurable_pi_apply (front i a b)

include hi in
private theorem partition_ofReal_eq_coupled (ν : Measure ℝ) [IsFiniteMeasure ν] {J : ℝ}
    (hJ : 0 ≤ J) (h : Bond N → ℝ) :
    ENNReal.ofReal (shiftedPartition (Measure.pi fun _ => ν)
      (fun v b => Bond.gradient v b) J h) =
      coupledPartition J (halfMeasure i a ν J true h) (halfMeasure i a ν J false h)
        (fun u => boundRead i a u - boundShift i a h)
        (fun u => boundRead i a u + boundShift i a h) := by
  have hD : Measurable (fun (v : TorusField N) (b : Bond N) => Bond.gradient v b) := by
    apply Measurable.of_eval
    intro b
    exact (measurable_pi_apply (bondHead b)).sub (measurable_pi_apply b.1)
  rw [shiftedPartition_ofReal_eq _ _ hD hJ, ← map_joinHalves i a hi ν]
  have hM : Measurable (fun (v : TorusField N) =>
      ENNReal.ofReal (Real.exp (-(J / 2) * ∑ b, (Bond.gradient v b - h b)^2))) := by
    have hb (b : Bond N) : Measurable (fun v : TorusField N => Bond.gradient v b) :=
      (measurable_pi_apply b).comp hD
    fun_prop
  rw [lintegral_map hM (measurable_joinHalves i a hi)]
  unfold coupledPartition halfMeasure
  have hl : Measurable (fun u : Half i a =>
    ENNReal.ofReal (Real.exp (innerExponent i a J true h u))) :=
    (measurable_innerExponent i a J true h).exp.ennreal_ofReal
  have hr : Measurable (fun u : Half i a =>
    ENNReal.ofReal (Real.exp (innerExponent i a J false h u))) :=
    (measurable_innerExponent i a J false h).exp.ennreal_ofReal
  rw [prod_withDensity hl hr]
  have hV : Measurable (fun p : Half i a × Half i a => ENNReal.ofReal (Real.exp
      (-(J / 2) * ∑ b, ((boundRead i a p.1 - boundShift i a h) b -
        (boundRead i a p.2 + boundShift i a h) b)^2))) := by
    have hread (b : Across i a) : Measurable (fun u : Half i a => boundRead i a u b) :=
      measurable_pi_apply (front i a b)
    simp only [Pi.add_apply, Pi.sub_apply]
    fun_prop
  have hW : Measurable (fun p : Half i a × Half i a =>
      ENNReal.ofReal (Real.exp (innerExponent i a J true h p.1)) *
      ENNReal.ofReal (Real.exp (innerExponent i a J false h p.2))) :=
    (hl.comp measurable_fst).mul (hr.comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hV]
  apply lintegral_congr
  intro p
  rw [sum_shifted_bond_exponents i a hi, Real.exp_add, Real.exp_add,
    ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

include hi in
/-- A shifted bond partition is bounded by the geometric mean of its two reflected copies. -/
theorem shiftedPartition_sq_le_copy (ν : Measure ℝ) [IsFiniteMeasure ν] {J : ℝ} (hJ : 0 < J)
    (h : Bond N → ℝ) :
    (shiftedPartition (Measure.pi fun _ => ν) (fun v b => Bond.gradient v b) J h)^2 ≤
      shiftedPartition (Measure.pi fun _ => ν) (fun v b => Bond.gradient v b) J
          (copyShift i a true h) *
      shiftedPartition (Measure.pi fun _ => ν) (fun v b => Bond.gradient v b) J
          (copyShift i a false h) := by
  let μ := halfMeasure i a ν J true h
  let η := halfMeasure i a ν J false h
  have : IsFiniteMeasure μ := halfMeasure_finite i a ν hJ.le true h
  have : IsFiniteMeasure η := halfMeasure_finite i a ν hJ.le false h
  have hu : Measurable (fun u : Half i a => boundRead i a u - boundShift i a h) :=
    (measurable_boundRead i a).sub measurable_const
  have hv : Measurable (fun u : Half i a => boundRead i a u + boundShift i a h) :=
    (measurable_boundRead i a).add measurable_const
  have hb := coupledPartition_sq_le hJ μ η hu hv
  have hbμ : coupledPartition J μ μ (fun u => boundRead i a u - boundShift i a h)
      (fun u => boundRead i a u - boundShift i a h) =
        coupledPartition J μ μ (boundRead i a) (boundRead i a) := by
    simpa only [sub_eq_add_neg] using coupledPartition_add_same J μ μ
      (boundRead i a) (boundRead i a) (-boundShift i a h)
  rw [hbμ, coupledPartition_add_same J η η] at hb
  have hcopy (s : Bool) :
      ENNReal.ofReal (shiftedPartition (Measure.pi fun _ => ν)
        (fun v b => Bond.gradient v b) J (copyShift i a s h)) =
      coupledPartition J (halfMeasure i a ν J s h) (halfMeasure i a ν J s h)
        (boundRead i a) (boundRead i a) := by
    rw [partition_ofReal_eq_coupled i a hi ν hJ.le, boundShift_copy i a s h,
      halfMeasure_copy i a hi ν J s true h, halfMeasure_copy i a hi ν J s false h]
    simp only [sub_zero, add_zero]
  rw [← hcopy true, ← hcopy false, ← partition_ofReal_eq_coupled i a hi ν hJ.le h] at hb
  have hnonneg (k : Bond N → ℝ) :
      0 ≤ shiftedPartition (Measure.pi fun _ => ν) (fun v b => Bond.gradient v b) J k :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  rw [← ENNReal.ofReal_pow (hnonneg h),
    ← ENNReal.ofReal_mul (hnonneg (copyShift i a true h))] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hnonneg _) (hnonneg _))).mp hb

end Phi44.Proofs.Infrared
