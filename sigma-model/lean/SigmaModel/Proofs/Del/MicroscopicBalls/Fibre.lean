module

public import SigmaModel.Statements.Del.Balls

/-!
# Fibres over a patch and the energy oscillation, for l.del.balls (P2:L3927–3932)

`att P w e` has the spins `w` in the patch `P` and the spins of `e` outside. Resampling the patch
preserves the uniform product measure, and the normalized torus energy changes by at most a
constant times the sup distance when only the patch moves.
-/

public section

namespace SigmaModel.DelMicroscopicBalls

open Compact Del MeasureTheory Set
open scoped ENNReal

variable {R : ℕ} (P : Finset (Site R R))

/-- The spins `w` on the patch and the spins of `e` outside it. -/
@[expose] def att (w : Config P 3) (e : Spins R 3) : Spins R 3 :=
  fun x => if h : x ∈ P then w ⟨x, h⟩ else e x

theorem continuous_att : Continuous (fun z : Config P 3 × Spins R 3 => att P z.1 z.2) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ P
  · simp only [att, dite_eq_left hx]
    exact (continuous_apply (⟨x, hx⟩ : P)).comp continuous_fst
  · simp only [att, dite_eq_right hx]
    exact (continuous_apply x).comp continuous_snd

theorem att_self (q : Spins R 3) : att P (fun i => q i) q = q := by
  funext x
  by_cases hx : x ∈ P <;> simp [att, hx]

theorem att_congr (w : Config P 3) {e e' : Spins R 3} (h : agreesOff P e e') :
    att P w e = att P w e' := by
  funext x
  by_cases hx : x ∈ P
  · simp [att, hx]
  · simp [att, hx, h x hx]

theorem att_of_agreesOff {e q : Spins R 3} (h : agreesOff P q e) :
    att P (fun i => q i) e = q := by
  rw [← att_congr P _ h, att_self]

theorem att_agrees (w w' : Config P 3) (e : Spins R 3) :
    agreesOff P (att P w e) (att P w' e) := by
  intro x hx
  simp [att, hx]

theorem att_restrict (w : Config P 3) (e : Spins R 3) : (fun i : P => att P w e i) = w := by
  funext i
  simp [att, i.property]

theorem att_agrees_left (w : Config P 3) (e : Spins R 3) : agreesOff P (att P w e) e := by
  intro x hx
  simp [att, hx]

variable [NeZero R]

theorem dist_att_le (w w' : Config P 3) (e : Spins R 3) :
    dist (att P w e) (att P w' e) ≤ dist w w' := by
  refine (dist_pi_le_iff dist_nonneg).2 fun x => ?_
  by_cases hx : x ∈ P
  · simpa [att, hx] using dist_le_pi_dist w w' ⟨x, hx⟩
  · simp [att, hx]

instance isProbabilityMeasure_sphUnif_three : IsProbabilityMeasure (sphUnif 3) :=
  SigmaModel.isProbabilityMeasure_sphUnif (by decide)

instance isProbabilityMeasure_productUnif_three (I : Type*) [Fintype I] :
    IsProbabilityMeasure (productUnif I 3) := by
  unfold productUnif
  infer_instance

/-- Resampling the spins of the patch preserves the uniform product measure. -/
theorem map_att : ((productUnif (Site R R) 3).prod (productUnif P 3)).map
    (fun z => att P z.2 z.1) = productUnif (Site R R) 3 := by
  have hm : Measurable (fun z : Spins R 3 × Config P 3 => att P z.2 z.1) :=
    ((continuous_att P).comp continuous_swap).measurable
  refine (Measure.pi_eq (μ := fun _ : Site R R => sphUnif 3) fun s hs => ?_).symm
  have hpre : (fun z : Spins R 3 × Config P 3 => att P z.2 z.1) ⁻¹' (univ.pi s) =
      (univ.pi fun x => if x ∈ P then univ else s x) ×ˢ (univ.pi fun i : P => s i) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      constructor
      · intro x
        split_ifs with hx
        · trivial
        · simpa [att, hx] using h x
      · intro i
        simpa [att, i.property] using h i
    · rintro ⟨h1, h2⟩ x
      by_cases hx : x ∈ P
      · simpa [att, hx] using h2 ⟨x, hx⟩
      · simpa [att, hx] using h1 x
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod]
  unfold productUnif
  rw [Measure.pi_pi, Measure.pi_pi, Finset.prod_coe_sort P (fun x => sphUnif 3 (s x)),
    ← Finset.prod_compl_mul_prod P (fun x => sphUnif 3 (s x))]
  congr 1
  rw [← Finset.prod_compl_mul_prod P]
  have h1 : ∏ x ∈ P, sphUnif 3 (if x ∈ P then univ else s x) = 1 :=
    Finset.prod_eq_one fun x hx => by rw [ite_eq_left hx, measure_univ]
  rw [h1, mul_one]
  exact Finset.prod_congr rfl fun x hx => by
    rw [ite_eq_right (Finset.mem_compl.1 hx)]

/-- Integration over the exterior and then over the patch. -/
theorem integral_att {F : Spins R 3 → ℝ} (hF : Integrable F (productUnif (Site R R) 3)) :
    Integrable (fun e => ∫ w, F (att P w e) ∂productUnif P 3) (productUnif (Site R R) 3) ∧
      ∫ q, F q ∂productUnif (Site R R) 3 =
        ∫ e, ∫ w, F (att P w e) ∂productUnif P 3 ∂productUnif (Site R R) 3 := by
  have hm : Measurable (fun z : Spins R 3 × Config P 3 => att P z.2 z.1) :=
    ((continuous_att P).comp continuous_swap).measurable
  have hF' : Integrable F (((productUnif (Site R R) 3).prod (productUnif P 3)).map
      (fun z => att P z.2 z.1)) := by rwa [map_att P]
  have hi := hF'.comp_measurable hm
  refine ⟨hi.integral_prod_left, ?_⟩
  conv_lhs => rw [← map_att P]
  rw [integral_map hm.aemeasurable hF'.aestronglyMeasurable]
  exact integral_prod _ hi

/-- The normalized energy of the whole torus. -/
@[expose] noncomputable def energy (q : Spins R 3) : ℝ := energyOn 1 Finset.univ q

theorem continuous_energy : Continuous (energy (R := R)) := by
  unfold energy energyOn bondEnergy
  fun_prop

theorem torusEnergy_eq (β : ℝ) (q : Spins R 3) : torusEnergy β q = β * energy q := by
  unfold torusEnergy energy energyOn bondEnergy
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

omit [NeZero R] in
private theorem bond_change {a b a' b' : Sph 3} {r : ℝ} (ha : dist a a' ≤ r)
    (hb : dist b b' ≤ r) :
    |1 / 2 * ‖(a : Amb 3) - b‖ ^ 2 - 1 / 2 * ‖(a' : Amb 3) - b'‖ ^ 2| ≤ 4 * r := by
  have h2 : ∀ u v : Sph 3, ‖(u : Amb 3) - v‖ ≤ 2 := by
    intro u v
    refine (norm_sub_le _ _).trans ?_
    simp [one_add_one_eq_two]
  have hd : |‖(a : Amb 3) - b‖ - ‖(a' : Amb 3) - b'‖| ≤ 2 * r := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have he : ((a : Amb 3) - b) - ((a' : Amb 3) - b') = ((a : Amb 3) - a') - (b - b') := by
      abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm, two_mul]
    exact add_le_add ha hb
  have hr : 0 ≤ r := dist_nonneg.trans ha
  have hs : |‖(a : Amb 3) - b‖ + ‖(a' : Amb 3) - b'‖| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [h2 a b, h2 a' b']
  have he : 1 / 2 * ‖(a : Amb 3) - b‖ ^ 2 - 1 / 2 * ‖(a' : Amb 3) - b'‖ ^ 2 =
      1 / 2 * ((‖(a : Amb 3) - b‖ - ‖(a' : Amb 3) - b'‖) *
        (‖(a : Amb 3) - b‖ + ‖(a' : Amb 3) - b'‖)) := by ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := mul_le_mul hd hs (abs_nonneg _) (by positivity)
  linarith

omit [NeZero R] in
private theorem card_bondsMeeting_le (i : Fin 2) : (bondsMeeting P i).card ≤ 2 * P.card := by
  unfold bondsMeeting
  refine (Finset.card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add_left Finset.card_image_le _

/-- Energy oscillation when only the patch moves. -/
theorem abs_energy_sub_le {q q' : Spins R 3} (h : agreesOff P q q') {r : ℝ}
    (hr : dist q q' ≤ r) : |energy q - energy q'| ≤ 16 * P.card * r := by
  have hr0 : 0 ≤ r := dist_nonneg.trans hr
  have hb : ∀ i : Fin 2,
      |∑ x, (bondEnergy 1 q x i - bondEnergy 1 q' x i)| ≤ 8 * P.card * r := by
    intro i
    have hs : ∑ x ∈ bondsMeeting P i, (bondEnergy 1 q x i - bondEnergy 1 q' x i) =
        ∑ x, (bondEnergy 1 q x i - bondEnergy 1 q' x i) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [bondsMeeting, Finset.mem_union, Finset.mem_image, not_or, not_exists,
        not_and] at hx
      have h1 : x + step R R i ∉ P := fun hm => hx.2 _ hm (add_sub_cancel_right _ _)
      simp only [bondEnergy, h x hx.1, h _ h1, sub_self]
    rw [← hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ bondsMeeting P i, 4 * r := Finset.sum_le_sum fun x _ =>
          bond_change ((dist_le_pi_dist q q' _).trans hr) ((dist_le_pi_dist q q' _).trans hr)
      _ ≤ 8 * P.card * r := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((bondsMeeting P i).card : ℝ) ≤ 2 * P.card := by
            exact_mod_cast card_bondsMeeting_le P i
          have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4 * r by positivity)
          linarith
  have he : energy q - energy q' =
      ∑ i : Fin 2, ∑ x, (bondEnergy 1 q x i - bondEnergy 1 q' x i) := by
    have hu : ∀ i, bondsMeeting (Finset.univ : Finset (Site R R)) i = Finset.univ :=
      fun i => by simp [bondsMeeting]
    simp only [energy, energyOn, hu, Finset.sum_sub_distrib]
  rw [he, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  linarith [hb 0, hb 1]

end SigmaModel.DelMicroscopicBalls
