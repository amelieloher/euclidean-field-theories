module

public import SigmaModel.Proofs.Hist.InverseEnergy.Retained
public import SigmaModel.Proofs.Hist.InverseEnergy.WeightedSchur

/-! # Rate interaction for HistoryInverseEnergy (P2:L2072–2080, P2:L2095–2103) -/

public section

open MeasureTheory

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact
open HistoryInverseOscillation (insertionAllowed)

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

@[expose] def wordCard (g : d.Word) : ℝ := g.sites.card

def rowWeight (d : StepData X Y (Site R R) J n) (x : Site R R) (u : ℝ) (g : d.Word) : ℝ :=
  max (wordCard g) 1 / spatialWeight d x u g

omit [Fintype X] [Fintype Y] [LinearOrder J] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_shape_fun (f : Shape J d.budget → ℝ) :
    BoundedMeasurable (fun g : d.Word => f g.1) := by
  classical
  let : Fintype (Shape J d.budget) := Fintype.ofFinite _
  exact .range_finite (measurable_shape_fun f)
    ((Set.finite_range f).subset (Set.range_comp_subset_range _ _))

omit [Fintype X] [Fintype Y] [LinearOrder J] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_spatialWeight (x : Site R R) (u : ℝ) :
    BoundedMeasurable (spatialWeight d x u) :=
  bounded_shape_fun (d := d) (fun s => Real.exp (-u * (s.1.biUnion fun j =>
    (d.rules j).patch).sup (siteDist x)))

omit [Fintype X] [Fintype Y] [LinearOrder J] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem bounded_rowWeight (x : Site R R) (u : ℝ) (f : ℝ → ℝ) :
    BoundedMeasurable (fun g => f (rowWeight d x u g)) :=
  bounded_shape_fun (d := d) (fun s => f (max (↑(s.1.biUnion fun j =>
    (d.rules j).patch).card : ℝ) 1 / Real.exp (-u * (s.1.biUnion fun j =>
      (d.rules j).patch).sup (siteDist x))))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem card_pos_of_history
    (hm : ∀ j, (d.rules j).moving.Nonempty ∧ (d.rules j).moving ⊆ (d.rules j).patch)
    {g : d.Word} (hg : g.IsHistory d.cap) : 1 ≤ wordCard g := by
  classical
  obtain ⟨j, hj⟩ := hg.2.1.1
  obtain ⟨x, hx⟩ := (hm j).1
  have hxg : x ∈ g.sites :=
    Finset.mem_biUnion.mpr ⟨j, failure_mem_pending hg hj, (hm j).2 hx⟩
  have hc : 1 ≤ g.sites.card := Finset.card_pos.mpr ⟨x, hxg⟩
  change (1 : ℝ) ≤ (g.sites.card : ℝ)
  exact_mod_cast hc

@[expose] def interaction (d : StepData X Y (Site R R) J n) (E : Set d.Word)
    (r : State X Y n) (G : d.Collection → ℂ) (γ : d.Collection) (g : d.Word) : ℂ :=
  ∫ h, (rateDiff d E r γ g h : ℂ) * edgeDiff G γ h ∂wordMeasure d

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem bounded_interaction_integrand {A : Type*} [MeasurableSpace A]
    (H : Context d E r) {η : A → d.Collection} {g h : A → d.Word}
    (hη : Measurable η) (hg : Measurable g) (hh : Measurable h)
    {G : d.Collection → ℂ} (hG : BoundedMeasurable G) :
    BoundedMeasurable (fun a => (rateDiff d E r (η a) (g a) (h a) : ℂ) *
      edgeDiff G (η a) (h a)) := by
  have hi := measurable_insert (d := d) |>.comp (hη.prodMk hg)
  have h₁ := H.rate.comp (g := fun a => (Collection.insert (η a) (g a), h a)) (hi.prodMk hh)
  have h₂ := H.rate.comp (g := fun a => (η a, h a)) (hη.prodMk hh)
  exact ((h₁.sub h₂).ofReal).mul
    ((bounded_edgeDiff hG).comp (g := fun a => (η a, h a)) (hη.prodMk hh))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem bounded_rate_kernel (H : Context d E r) (γ : d.Collection) :
    BoundedMeasurable (fun z : d.Word × d.Word =>
      d.rate E r γ z.1 * |rateDiff d E r γ z.1 z.2|) := by
  let m : d.Word × d.Word → d.Collection × d.Word := fun z => (γ, z.1)
  have hm : Measurable m := measurable_const.prodMk measurable_fst
  have hi : Measurable ((fun z : d.Collection × d.Word => Collection.insert z.1 z.2) ∘ m) :=
    (measurable_insert (d := d)).comp hm
  have hrate := H.rate.comp (g := fun z : d.Word × d.Word => (Collection.insert γ z.1, z.2))
    (hi.prodMk measurable_snd)
  have hr : BoundedMeasurable (fun g => d.rate E r γ g) :=
    H.rate.comp (g := fun g : d.Word => (γ, g)) (measurable_const.prodMk measurable_id)
  exact (hr.comp measurable_fst).mul ((hrate.sub (hr.comp measurable_snd)).abs)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem interaction_bound (H : Context d E r)
    (hm : ∀ j, (d.rules j).moving.Nonempty ∧ (d.rules j).moving ⊆ (d.rules j).patch)
    (x : Site R R) (u : ℝ)
    (hrow : ∀ γ g, insertionAllowed d E r γ g →
      (∫ h, |rateDiff d E r γ g h| * (wordCard h / spatialWeight d x u h) ∂wordMeasure d) ≤
        (wordCard g / spatialWeight d x u g) / 2)
    (hcol : ∀ γ g, insertionAllowed d E r γ g →
      (∫ h, |rateDiff d E r γ g h| * wordCard h ∂wordMeasure d) ≤ wordCard g / 2)
    {G : d.Collection → ℂ} (hG : BoundedMeasurable G) (γ : d.Collection) :
    (∫ g, spatialWeight d x u g * d.rate E r γ g *
      pairing (edgeDiff G γ g) (interaction d E r G γ g) ∂wordMeasure d) ≤
      (∫ g, spatialWeight d x u g * d.rate E r γ g * ‖edgeDiff G γ g‖ ^ 2 ∂wordMeasure d) / 2 := by
  have := H.finite
  let t := spatialWeight d x u
  let w := rowWeight d x u
  let Z := fun g => edgeDiff G γ g
  let K := fun g h => d.rate E r γ g * |rateDiff d E r γ g h|
  have ht₀ (g : d.Word) : 0 < t g := Real.exp_pos _
  have hw₀ (g : d.Word) : 0 < w g := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (ht₀ g)
  have hr : BoundedMeasurable (fun g => d.rate E r γ g) :=
    H.rate.comp (g := fun g : d.Word => (γ, g)) (measurable_const.prodMk measurable_id)
  have hz : BoundedMeasurable Z := (bounded_edgeDiff hG).comp
    (g := fun g : d.Word => (γ, g)) (measurable_const.prodMk measurable_id)
  have hK : BoundedMeasurable (Function.uncurry K) := bounded_rate_kernel H γ
  have hsym (g h : d.Word) : K g h = K h g := by
    have he : d.rate E r γ g * rateDiff d E r γ g h =
        d.rate E r γ h * rateDiff d E r γ h g := by
      dsimp [rateDiff]
      rw [mul_sub, mul_sub, rate_commute H γ g h, mul_comm (d.rate E r γ g) (d.rate E r γ h)]
    dsimp only [K]
    simpa only [abs_mul, abs_of_nonneg (rate_nonneg (E := E) (r := r) γ g),
      abs_of_nonneg (rate_nonneg γ h)] using congrArg abs he
  have hcard {g h : d.Word} (he : rateDiff d E r γ g h ≠ 0) : 1 ≤ wordCard h := by
    by_contra hn
    have hn' (ξ : d.Collection) : ¬insertionAllowed d E r ξ h := fun ha =>
      hn (card_pos_of_history hm ha.2.1)
    exact he (by simp [rateDiff, rate_zero _ _ (hn' _)])
  have hrow' (g : d.Word) : (∫ h, K g h * w h ∂wordMeasure d) ≤ w g * d.rate E r γ g / 2 := by
    by_cases hg : insertionAllowed d E r γ g
    · have he (h : d.Word) : K g h * w h =
          d.rate E r γ g * (|rateDiff d E r γ g h| * (wordCard h / t h)) := by
        by_cases hz' : rateDiff d E r γ g h = 0
        · simp [K, hz']
        · simp [K, w, rowWeight, t, max_eq_left (hcard hz'), mul_assoc]
      simp_rw [he, integral_const_mul]
      have hb := mul_le_mul_of_nonneg_left (hrow γ g hg) (rate_nonneg (E := E) (r := r) γ g)
      have heq : w g = wordCard g / t g := by
        simp [w, rowWeight, t, max_eq_left (card_pos_of_history hm hg.2.1)]
      rw [heq]
      linarith only [hb]
    · simp [K, rate_zero _ _ hg]
  have hcol' (g : d.Word) : (∫ h, K g h * (t h * w h) ∂wordMeasure d) ≤
      t g * w g * d.rate E r γ g / 2 := by
    by_cases hg : insertionAllowed d E r γ g
    · have htw (h : d.Word) (hh : 1 ≤ wordCard h) : t h * w h = wordCard h := by
        change t h * (max (wordCard h) 1 / t h) = wordCard h
        rw [max_eq_left hh, mul_div_cancel₀ _ (ne_of_gt (ht₀ h))]
      have he (h : d.Word) : K g h * (t h * w h) =
          d.rate E r γ g * (|rateDiff d E r γ g h| * wordCard h) := by
        by_cases hz' : rateDiff d E r γ g h = 0
        · simp [K, hz']
        · simp [K, htw h (hcard hz'), mul_assoc]
      simp_rw [he, integral_const_mul]
      rw [htw g (card_pos_of_history hm hg.2.1)]
      have hb := mul_le_mul_of_nonneg_left (hcol γ g hg) (rate_nonneg (E := E) (r := r) γ g)
      linarith only [hb]
    · simp [K, rate_zero _ _ hg]
  have hSchur := weighted_schur (ν := wordMeasure d) hK hsym
    (fun g h => mul_nonneg (rate_nonneg (E := E) (r := r) γ g) (abs_nonneg _))
    (bounded_spatialWeight x u)
    (fun g => (ht₀ g).le) (bounded_rowWeight x u id)
    (bounded_rowWeight x u Inv.inv) hw₀ hz.norm hr hrow' hcol'
  have htarget : (∫ g, ∫ h, t g * K g h * (‖Z g‖ * ‖Z h‖) ∂wordMeasure d ∂wordMeasure d) ≤
      (∫ g, t g * d.rate E r γ g * ‖Z g‖ ^ 2 ∂wordMeasure d) / 2 := by
    have he (g : d.Word) :
        t g * d.rate E r γ g * ‖Z g‖ ^ 2 = t g * ‖Z g‖ ^ 2 * d.rate E r γ g :=
      mul_right_comm _ _ _
    simp_rw [he]
    exact hSchur
  apply le_trans ?_ htarget
  have hIz := bounded_interaction_integrand H
    (η := fun _ : d.Word × d.Word => γ) (g := Prod.fst) (h := Prod.snd)
    measurable_const measurable_fst measurable_snd hG
  have hI : BoundedMeasurable (fun g => interaction d E r G γ g) :=
    hIz.integral_right _
  have ht := bounded_spatialWeight (d := d) x u
  have hL := (ht.mul hr).mul (hz.pairing hI)
  have hR : BoundedMeasurable (fun z : d.Word × d.Word =>
      t z.1 * K z.1 z.2 * (‖Z z.1‖ * ‖Z z.2‖)) :=
    ((ht.comp measurable_fst).mul hK).mul
      ((hz.norm.comp measurable_fst).mul (hz.norm.comp measurable_snd))
  apply integral_mono (hL.integrable _) ((hR.integral_right _).integrable _)
  intro g
  have hIg : BoundedMeasurable (fun h => (rateDiff d E r γ g h : ℂ) * edgeDiff G γ h) :=
    hIz.comp (g := fun h : d.Word => (g, h)) (measurable_const.prodMk measurable_id)
  change t g * d.rate E r γ g * pairing (Z g) (interaction d E r G γ g) ≤ _
  rw [interaction, pairing_integral _ (hIg.integrable _), ← integral_const_mul]
  have hP := (BoundedMeasurable.const (t g * d.rate E r γ g)).mul
    ((BoundedMeasurable.const (Z g)).pairing hIg)
  have hRg := hR.comp (g := fun h : d.Word => (g, h)) (measurable_const.prodMk measurable_id)
  apply integral_mono (hP.integrable _) (hRg.integrable _)
  intro h
  change t g * d.rate E r γ g * pairing (Z g) ((rateDiff d E r γ g h : ℂ) * Z h) ≤
    t g * K g h * (‖Z g‖ * ‖Z h‖)
  rw [pairing_real_mul]
  have hp := pairing_le_norm (Z g) (Z h)
  have hv : rateDiff d E r γ g h * pairing (Z g) (Z h) ≤
      |rateDiff d E r γ g h| * (‖Z g‖ * ‖Z h‖) := by
    calc
      _ ≤ |rateDiff d E r γ g h * pairing (Z g) (Z h)| := le_abs_self _
      _ = _ * |pairing (Z g) (Z h)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  calc
    _ ≤ (t g * d.rate E r γ g) * (|rateDiff d E r γ g h| * (‖Z g‖ * ‖Z h‖)) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (ht₀ g).le (rate_nonneg (E := E) (r := r) γ g))
    _ = _ := by dsimp [K]; ring

end

end SigmaModel.HistoryInverseEnergy
