module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Compact.Laws.Density
public import SigmaModel.Proofs.Hist.Balance.Insertion
public import SigmaModel.Proofs.Hist.Moments.Palm
public import SigmaModel.Proofs.Moves.Mixture

/-! # HistoryMoments (P2:L2011–2016, L2037–2045, L2054–2059)

Insertion balance gives the moment recurrence. The word sum absorbs the weights of repeated
members, with the order fixed before the strength threshold.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryMoments

noncomputable section

variable {X Y J : Type} {n R : ℕ} (d : StepData X Y (Site R R) J n)

section

variable [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]

private theorem mass_le_one (E : Set d.Word) (r : State X Y n) :
    d.π E r Set.univ ≤ 1 := by
  have hn : ∀ γ, 0 ≤ d.weight E r γ := by
    intro γ
    classical
    unfold StepData.weight
    split
    next h =>
      exact mul_nonneg (Real.exp_pos _).le (List.prod_nonneg fun a ha => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
        exact (h.2.2 g hg).2.le)
    next => exact le_rfl
  let μ := (d.weights E).reference
  let w := d.weight E r
  change (μ.withDensity fun γ => ENNReal.ofReal (w γ / ∫ η, w η ∂μ)) Set.univ ≤ 1
  by_cases hz : 0 < ∫ η, w η ∂μ
  · have hi : Integrable w μ := by
      by_contra h
      rw [integral_undef h] at hz
      exact (lt_irrefl _ hz)
    let := probability_withDensity_integral hi (.of_forall hn) hz
    exact le_of_eq measure_univ
  · have he : (∫ η, w η ∂μ) = 0 := le_antisymm (le_of_not_gt hz) (integral_nonneg hn)
    rw [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp

end

private def siteWeight (x : Site R R) (p : ℝ) (g : d.Word) : ℝ :=
  if x ∈ g.sites then Real.exp (p * (g.1.count + setDiameter g.sites)) else 0

private theorem siteWeight_nonneg (x : Site R R) (p : ℝ) (g : d.Word) :
    0 ≤ siteWeight d x p g := by
  unfold siteWeight
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem siteWeight_measurable (x : Site R R) (p : ℝ) :
    Measurable (siteWeight d x p) := by
  apply Compact.measurable_sigma_iff
  intro s
  let S := s.1.biUnion fun j => (d.rules j).patch
  change Measurable (fun _ => if x ∈ S then Real.exp (p * (s.count + setDiameter S)) else 0)
  exact measurable_const

private theorem measurableSet_site (x : Site R R) :
    MeasurableSet {g : d.Word | x ∈ g.sites} := by
  have he : {g : d.Word | x ∈ g.sites} = siteWeight d x 0 ⁻¹' Set.Ioi 0 := by
    ext g
    by_cases hx : x ∈ g.sites <;> simp [siteWeight, hx]
  rw [he]
  exact measurableSet_Ioi.preimage (siteWeight_measurable d x 0)

section

variable [Fintype J] [LinearOrder J]

private theorem birth_power_bound (x : Site R R) {p : ℝ} (hp : 0 ≤ p) {q t : ℕ}
    (ht : 0 < t) (htq : t ≤ q) (a : ℝ) {rate : d.Word → ℝ}
    (hrate : ∀ g, 0 ≤ rate g ∧ rate g ≤ Real.exp (-a * g.1.count)) :
    (∫⁻ g, ENNReal.ofReal (rate g) * ENNReal.ofReal (siteWeight d x p g) ^ t
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap) ≤
    ∫⁻ g in {g : d.Word | x ∈ g.sites},
      ENNReal.ofReal (Real.exp (-a * g.1.count + (p * q) * (g.1.count + setDiameter g.sites)))
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap := by
  rw [← lintegral_indicator (measurableSet_site d x)]
  apply lintegral_mono
  intro g
  dsimp only
  by_cases hx : x ∈ g.sites
  · rw [Set.indicator_of_mem (show g ∈ {g : d.Word | x ∈ g.sites} from hx),
      siteWeight, ite_eq_left hx, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (hrate g).1]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-a * g.1.count) *
          Real.exp (t * (p * (g.1.count + setDiameter g.sites))) :=
        mul_le_mul_of_nonneg_right (hrate g).2 (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have htq' : (t : ℝ) ≤ q := by exact_mod_cast htq
        rw [mul_left_comm (t : ℝ), ← mul_assoc]
        gcongr
  · simp [siteWeight, hx, ht.ne']

end

variable [Fintype J]

private def siteTotal (x : Site R R) (p : ℝ) (γ : d.Collection) : ℝ :=
  ∑ j, Sum.elim (fun _ => 0) (siteWeight d x p) (γ j)

private theorem siteTotal_eq_members (x : Site R R) (p : ℝ) (γ : d.Collection) :
    siteTotal d x p γ = ∑ j ∈ members γ, match γ j with
      | Sum.inl _ => 0
      | Sum.inr g => siteWeight d x p g := by
  rw [siteTotal, members, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by cases γ j <;> rfl

omit [Fintype J] in
private theorem slotWeight_nonneg (x : Site R R) (p : ℝ) (z : Unit ⊕ d.Word) :
    0 ≤ Sum.elim (fun _ => 0) (siteWeight d x p) z := by
  cases z
  · exact le_rfl
  · exact siteWeight_nonneg d x p _

private theorem siteTotal_zero_or_one_le (x : Site R R) {p : ℝ} (hp : 0 ≤ p) (γ : d.Collection) :
    siteTotal d x p γ = 0 ∨ 1 ≤ siteTotal d x p γ := by
  classical
  let w := Sum.elim (fun _ : Unit => (0 : ℝ)) (siteWeight d x p)
  by_cases h : ∃ j, 1 ≤ w (γ j)
  · obtain ⟨j, hj⟩ := h
    exact Or.inr (hj.trans (Finset.single_le_sum
      (f := fun k => w (γ k)) (fun k _ => slotWeight_nonneg d x p (γ k)) (Finset.mem_univ j)))
  · left
    apply Finset.sum_eq_zero
    intro j _
    cases he : γ j with
    | inl u => simp
    | inr g =>
      by_cases hx : x ∈ g.sites
      · exact False.elim (h ⟨j, by
          simp only [he, w, Sum.elim_inr, siteWeight, ite_eq_left hx, Real.one_le_exp_iff]
          positivity⟩)
      · simp [siteWeight, hx]

private theorem ofReal_siteTotal (x : Site R R) (p : ℝ) (γ : d.Collection) :
    ENNReal.ofReal (siteTotal d x p γ) =
      ∑ j, Sum.elim (fun _ => 0) (fun g => ENNReal.ofReal (siteWeight d x p g)) (γ j) := by
  rw [siteTotal, ENNReal.ofReal_sum_of_nonneg (fun j _ => slotWeight_nonneg d x p (γ j))]
  exact Finset.sum_congr rfl fun j _ => by cases γ j <;> simp

private theorem site_rpow_le_of_lintegral (x : Site R R) {p : ℝ} (hp : 0 < p)
    {q : ℕ} (hpq : p ≤ q) {μ : Measure d.Collection} {M : ℝ} (hM : 0 ≤ M)
    (hq : (∫⁻ γ, (∑ j, Sum.elim (fun _ => 0)
      (fun g => ENNReal.ofReal (siteWeight d x p g)) (γ j)) ^ q ∂μ) ≤ ENNReal.ofReal M) :
    ∫ γ, siteTotal d x p γ ^ p ∂μ ≤ M := by
  have hn (γ : d.Collection) : 0 ≤ siteTotal d x p γ :=
    Finset.sum_nonneg fun j _ => slotWeight_nonneg d x p (γ j)
  have hpnonneg : 0 ≤ᵐ[μ] fun γ => siteTotal d x p γ ^ p :=
    .of_forall fun γ => Real.rpow_nonneg (hn γ) _
  have hbound : (∫⁻ γ, ENNReal.ofReal (siteTotal d x p γ ^ p) ∂μ) ≤ ENNReal.ofReal M := by
    refine (lintegral_mono fun (γ : d.Collection) => ?_).trans hq
    change ENNReal.ofReal (siteTotal d x p γ ^ p) ≤ _
    rw [← ofReal_siteTotal, ← ENNReal.ofReal_pow (hn γ)]
    apply ENNReal.ofReal_le_ofReal
    rcases siteTotal_zero_or_one_le d x hp.le γ with h | h
    · rw [h, Real.zero_rpow hp.ne']
      positivity
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h hpq
  have hm : Measurable (siteTotal d x p) :=
    Finset.measurable_sum _ fun j _ =>
      (measurable_const.sumElim (siteWeight_measurable d x p)).comp (measurable_pi_apply j)
  have hi : Integrable (fun γ => siteTotal d x p γ ^ p) μ :=
    ⟨(hm.pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpnonneg).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hpnonneg]
  exact hbound

/-- P2:L2011–2016 and L2059, from the named word-sum and birth-rate inputs. -/
theorem proof_of (hSum : HistoryWordSum.Stmt) (hRates : HistoryBirthRates.Stmt) :
    HistoryMoments.Stmt := by
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath p hp
  obtain ⟨q, hq⟩ := exists_nat_gt p
  have hpq : p ≤ ((q + 1 : ℕ) : ℝ) :=
    hq.le.trans (by exact_mod_cast Nat.le_succ q)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨_, c, bRate, _, hc, hbRate, hrate⟩ :=
    hRates n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B, bSum, hB, hbSum, hsum⟩ :=
    hSum n hn C P c₀ cPath hC hc₀ hcPath (p * (q + 1 : ℕ)) (2 * c) (by positivity) (by positivity)
  obtain ⟨A, hA⟩ := exists_nat_gt B
  obtain ⟨D, hD, hpalm⟩ := exists_lintegral_sum_pow_succ_le_of_palm A q
  refine ⟨D * B, c, max bRate bSum, by positivity, hc, hbRate.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hprops hsmooth hin E hE r hr x
  have hbR := (le_max_left bRate bSum).trans hb
  have hbS := (le_max_right bRate bSum).trans hb
  have hbpos : 0 ≤ d.b := zero_le_one.trans (hbRate.trans hbR)
  obtain ⟨hrateBound, hrateMeas, _⟩ :=
    hrate R hR X Y J d hbR hprops hsmooth hin E hE r hr
  have hbalance :=
    HistoryInsertionBalance.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hprops hsmooth E hE r hr
  let δ := ENNReal.ofReal (B * Real.exp (-c * d.b))
  let ν := historyReference (rules := d.rules) (budget := d.budget) d.cap
  have hδ : δ ≤ A := by
    have he : Real.exp (-c * d.b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hbpos)
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_of_le_one_right hB.le he).trans hA.le
  have hbirth (i : ℕ) (hi : i ≤ q) (γ : d.Collection) :
      (∫⁻ g, ENNReal.ofReal (d.rate E r γ g) *
        ENNReal.ofReal (siteWeight d x p g) ^ (i + 1) ∂ν) ≤ δ := by
    refine (birth_power_bound d x hp₀ (Nat.succ_pos i) (Nat.succ_le_succ hi) (2 * c * d.b)
      (rate := d.rate E r γ) (fun g => ?_)).trans ?_
    · simpa only [neg_mul] using hrateBound γ g
    · have hx := hsum R hR X Y J d hbS hprops hsmooth x
      rw [show -(2 * c) * d.b / 2 = -c * d.b by ring] at hx
      simpa only [δ, neg_mul] using hx
  have hlin := hpalm (μ := d.π E r) (ν := ν) (siteWeight_measurable d x p).ennreal_ofReal
    hrateMeas.ennreal_ofReal (mass_le_one d E r) hδ
    (fun F hF => by
      change _ = ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * F (γ, g) ∂ν ∂d.π E r
      rw [← hbalance F hF]
      apply lintegral_congr
      intro γ
      apply Finset.sum_congr rfl
      intro j _
      cases γ j <;> rfl) hbirth
  have hbound : (D : ℝ≥0∞) * δ = ENNReal.ofReal ((D * B) * Real.exp (-c * d.b)) := by
    rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg D), ENNReal.ofReal_natCast]
  rw [hbound] at hlin
  have hmoment := site_rpow_le_of_lintegral d x (zero_lt_one.trans_le hp) hpq
    (by positivity) hlin
  simp only [siteTotal_eq_members] at hmoment
  refine (le_of_eq ?_).trans hmoment
  unfold StepData.moment
  apply integral_congr_ae
  refine .of_forall fun γ => ?_
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases γ j <;> rfl

end

end SigmaModel.HistoryMoments
