module

public import SigmaModel.Proofs.Del.InitialRecovery.Conditioned
import SigmaModel.Proofs.Hist.LocalAgreement.Coverage

/-!
# The bias of the restricted history law of the first change (P2:L3887–3894, L3997–4001)

The probability of a history meeting `Q`, the factor two between the restricted and the full law,
and the pointwise estimate of the bias by the deletion covariance inequality (e.del.bias).
The latter inequality and the moment bound are taken as hypotheses here; the final theorem supplies
them from `SigmaModel.DelFinalHistories.covariance_bias` and `HistoryMoments.proof`.
-/

public section

namespace SigmaModel.DelInitialRecovery

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Del SigmaModel.Grad
open scoped ENNReal ComplexConjugate

variable {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
  {d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n}

/-! ### Sums over the members of a function of the word shape -/

/-- The sum over the members of a collection of a function of their shapes. -/
@[expose] def shapeSum (d : NoNoise R n (InitialLabel R))
    (h : Shape (InitialLabel R) d.budget → ℝ) (γ : d.Collection) : ℝ :=
  ∑ j, Sum.elim (fun _ => (0 : ℝ)) (fun g : d.Word => h g.1) (γ j)

theorem shapeSum_nonneg {h : Shape (InitialLabel R) d.budget → ℝ} (h0 : ∀ s, 0 ≤ h s)
    (γ : d.Collection) : 0 ≤ shapeSum d h γ := by
  refine Finset.sum_nonneg fun j _ => ?_
  rcases γ j with a | g
  · exact le_rfl
  · exact h0 g.1

theorem integrable_shapeSum (h : Shape (InitialLabel R) d.budget → ℝ)
    (μ : Measure d.Collection) [IsFiniteMeasure μ] : Integrable (shapeSum d h) μ := by
  have hm : Measurable (shapeSum d h) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (Measurable.sumElim measurable_const
      (HistoryLocalAgreement.measurable_shape d h)).comp (measurable_pi_apply j)
  refine .of_bound hm.aestronglyMeasurable (∑ _j : InitialLabel R, ∑ s, ‖h s‖)
    (.of_forall fun γ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rcases γ j with a | g
  · simpa using Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => norm_nonneg (h s)
  · exact Finset.single_le_sum (f := fun s => ‖h s‖) (fun s _ => norm_nonneg _)
      (Finset.mem_univ g.1)

/-- The shape term of `d.moment` at the site `x`, of order one. -/
@[expose] noncomputable def atSite (d : NoNoise R n (InitialLabel R)) (x : Site R R)
    (s : Shape (InitialLabel R) d.budget) : ℝ :=
  if x ∈ s.1.biUnion (fun j => (d.rules j).patch) then
    Real.exp (s.count + setDiameter (s.1.biUnion fun j => (d.rules j).patch)) else 0

/-- The shape term of the histories meeting `Q`, weighted by their diameters. -/
@[expose] noncomputable def atSet (d : NoNoise R n (InitialLabel R)) (Q : Finset (Site R R)) (u : ℝ)
    (s : Shape (InitialLabel R) d.budget) : ℝ :=
  if (s.1.biUnion (fun j => (d.rules j).patch) ∩ Q).Nonempty then
    Real.exp (u * setDiameter (s.1.biUnion fun j => (d.rules j).patch)) else 0

theorem atSite_nonneg (x : Site R R) (s : Shape (InitialLabel R) d.budget) :
    0 ≤ atSite d x s := by
  unfold atSite
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem atSet_nonneg (Q : Finset (Site R R)) (u : ℝ) (s : Shape (InitialLabel R) d.budget) :
    0 ≤ atSet d Q u s := by
  unfold atSet
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem moment_one (x : Site R R) (r : State (Site R R) Empty n) :
    d.moment ∅ r x 1 = ∫ γ, shapeSum d (atSite d x) γ ∂d.π ∅ r := by
  unfold StepData.moment
  refine integral_congr_ae (.of_forall fun γ => ?_)
  dsimp only
  rw [Real.rpow_one]
  refine (Finset.sum_subset (Finset.subset_univ (members γ)) fun j _ hj => ?_).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  · rcases h : γ j with a | g
    · rfl
    · exact absurd (by simp [members, h]) hj
  · rcases γ j with a | g
    · rfl
    · simp only [Sum.elim_inr, atSite, one_mul]
      rfl

theorem atSet_le_sum (Q : Finset (Site R R)) {u : ℝ} (hu : u ≤ 1)
    (s : Shape (InitialLabel R) d.budget) : atSet d Q u s ≤ ∑ x ∈ Q, atSite d x s := by
  unfold atSet
  split
  swap
  · exact Finset.sum_nonneg fun x _ => atSite_nonneg x s
  rename_i h
  obtain ⟨x, hx⟩ := h
  rw [Finset.mem_inter] at hx
  refine le_trans ?_ (Finset.single_le_sum (fun y _ => atSite_nonneg y s) hx.2)
  rw [atSite, ite_eq_left hx.1]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (0 : ℝ) ≤ s.count := Nat.cast_nonneg _
  have h2 := mul_le_of_le_one_left
    (Nat.cast_nonneg (α := ℝ) (setDiameter (s.1.biUnion fun j => (d.rules j).patch))) hu
  linarith

/-- The diameter-weighted number of histories meeting `Q` is bounded by the moments on `Q`. -/
theorem integral_atSet_le (L : Laws d) (Q : Finset (Site R R)) {u M : ℝ} (hu : u ≤ 1)
    (r : State (Site R R) Empty n) (hM : ∀ x, d.moment ∅ r x 1 ≤ M) :
    (∫ γ, shapeSum d (atSet d Q u) γ ∂d.π ∅ r) ≤ Q.card * M := by
  have := L.prob r
  have h1 : (∫ γ, shapeSum d (atSet d Q u) γ ∂d.π ∅ r) ≤
      ∫ γ, ∑ x ∈ Q, shapeSum d (atSite d x) γ ∂d.π ∅ r := by
    refine integral_mono (integrable_shapeSum _ _)
      (integrable_finsetSum _ fun x _ => integrable_shapeSum _ _) fun γ => ?_
    unfold shapeSum
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases γ j with a | g
    · simp
    · exact atSet_le_sum Q hu g.1
  rw [integral_finsetSum _ fun x _ => integrable_shapeSum _ _] at h1
  refine h1.trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => (moment_one x r).symm.trans_le (hM x)

/-! ### The probability of meeting `Q` -/

theorem half_le_missing (L : Laws d) (Q : Finset (Site R R)) {u : ℝ} (hu : 0 ≤ u)
    (r : State (Site R R) Empty n)
    (h : (∫ γ, shapeSum d (atSet d Q u) γ ∂d.π ∅ r) ≤ 1 / 2) :
    1 / 2 ≤ (d.π ∅ r).real (missing d Q) := by
  have := L.prob r
  have hc : (d.π ∅ r).real (missing d Q)ᶜ ≤ 1 / 2 := by
    refine le_trans ?_ h
    rw [← integral_indicator_one (measurableSet_missing Q).compl]
    refine integral_mono ((integrable_const 1).indicator (measurableSet_missing Q).compl)
      (integrable_shapeSum _ _) fun γ => ?_
    refine Set.indicator_le' (fun γ hγ => ?_) (fun γ _ => ?_) γ
    swap
    · exact shapeSum_nonneg (atSet_nonneg Q u) γ
    simp only [missing, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hγ
    obtain ⟨g, hg, hgQ⟩ := hγ
    obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      Sum.elim (fun _ => (0 : ℝ)) (fun g : d.Word => atSet d Q u g.1) (γ j))
      (fun k _ => ?_) (Finset.mem_univ j))
    · have hgQ' : (g.1.1.biUnion (fun j => (d.rules j).patch) ∩ Q).Nonempty := hgQ
      simp only [hj, Sum.elim_inr, atSet, ite_eq_left hgQ', Pi.one_apply]
      exact Real.one_le_exp (mul_nonneg hu (Nat.cast_nonneg _))
    · rcases γ k with a | g'
      · exact le_rfl
      · exact atSet_nonneg Q u g'.1
  rw [probReal_compl_eq_one_sub (measurableSet_missing Q)] at hc
  linarith

/-- The restricted law is at most twice the full law. -/
theorem π_le_two (L : Laws d) (Q : Finset (Site R R)) (r : State (Site R R) Empty n)
    (h : 1 / 2 ≤ (d.π ∅ r).real (missing d Q)) : d.π (avoiding d Q) r ≤ 2 • d.π ∅ r := by
  have hc : d.Z ∅ r / d.Z (avoiding d Q) r ≤ 2 := by
    rw [measureReal_missing L] at h
    rw [← inv_div]
    exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  rw [π_avoiding L, two_smul]
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, ← two_mul]
  refine mul_le_mul' ?_ (Measure.restrict_apply_le _ _)
  exact (ENNReal.ofReal_le_ofReal hc).trans_eq (by simp)

/-! ### The bias as a covariance -/

/-- The density of the restricted law with respect to the full one. -/
@[expose] noncomputable def tilt (d : NoNoise R n (InitialLabel R)) (Q : Finset (Site R R))
    (r : State (Site R R) Empty n) : d.Collection → ℂ :=
  (missing d Q).indicator fun _ => (((d.π ∅ r).real (missing d Q))⁻¹ : ℂ)

theorem norm_tilt_le {Q : Finset (Site R R)} {r : State (Site R R) Empty n}
    (h : 1 / 2 ≤ (d.π ∅ r).real (missing d Q)) (γ : d.Collection) : ‖tilt d Q r γ‖ ≤ 2 := by
  have h2 : ((d.π ∅ r).real (missing d Q))⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  refine (norm_indicator_le_norm_self _ γ).trans ?_
  rwa [norm_inv, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]

theorem measurable_tilt (Q : Finset (Site R R)) (r : State (Site R R) Empty n) :
    Measurable (tilt d Q r) :=
  measurable_const.indicator (measurableSet_missing Q)

theorem histCov_tilt (L : Laws d) (Q : Finset (Site R R)) (r : State (Site R R) Empty n)
    (h : 1 / 2 ≤ (d.π ∅ r).real (missing d Q)) {F : d.Collection → ℂ} (hF : Measurable F)
    (hFb : boundedTest F) :
    histCov (d.π ∅ r) (tilt d Q r) F =
      (∫ γ, F γ ∂d.π (avoiding d Q) r) - ∫ γ, F γ ∂d.π ∅ r := by
  have := L.prob r
  set p := (d.π ∅ r).real (missing d Q) with hp
  have hp0 : 0 < p := by linarith
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  obtain ⟨K, -, hK⟩ := hFb
  have hFi : Integrable F (d.π ∅ r) := .of_bound hF.aestronglyMeasurable K (.of_forall hK)
  have htF : (fun γ => tilt d Q r γ * F γ) =
      (missing d Q).indicator fun γ => (p : ℂ)⁻¹ * F γ := by
    funext γ
    unfold tilt
    rw [← hp]
    by_cases hm : γ ∈ missing d Q
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
  have ht1 : (∫ γ, tilt d Q r γ ∂d.π ∅ r) = 1 := by
    unfold tilt
    rw [integral_indicator_const _ (measurableSet_missing Q), ← hp, Complex.real_smul]
    exact mul_inv_cancel₀ hpc
  have htFi : Integrable (fun γ => tilt d Q r γ * F γ) (d.π ∅ r) := by
    rw [htF]
    exact (hFi.const_mul _).indicator (measurableSet_missing Q)
  have hQ : (∫ γ, F γ ∂d.π (avoiding d Q) r) = ∫ γ, tilt d Q r γ * F γ ∂d.π ∅ r := by
    rw [htF, integral_indicator (measurableSet_missing Q), integral_const_mul,
      π_avoiding L, integral_smul_measure, ENNReal.toReal_ofReal, Complex.real_smul]
    · rw [measureReal_missing L] at hp
      rw [hp, Complex.ofReal_div, Complex.ofReal_div, inv_div]
    · rw [measureReal_missing L] at hp
      rw [← inv_div, ← hp]
      exact inv_nonneg.mpr hp0.le
  have hti : Integrable (tilt d Q r) (d.π ∅ r) :=
    .of_bound (measurable_tilt Q r).aestronglyMeasurable 2 (.of_forall (norm_tilt_le h))
  set m := ∫ γ, F γ ∂d.π ∅ r with hm
  have hconj (γ : d.Collection) : conj (tilt d Q r γ - 1) = tilt d Q r γ - 1 := by
    rw [map_sub, map_one]
    congr 1
    unfold tilt
    by_cases hmem : γ ∈ missing d Q
    · rw [Set.indicator_of_mem hmem, map_inv₀, Complex.conj_ofReal]
    · rw [Set.indicator_of_notMem hmem, map_zero]
  unfold histCov
  rw [ht1, ← hm, hQ]
  have he : (fun γ => conj (tilt d Q r γ - 1) * (F γ - m)) =
      fun γ => (tilt d Q r γ * F γ - tilt d Q r γ * m) - (F γ - m) := by
    funext γ
    rw [hconj]
    ring
  have hFm : Integrable (fun γ => F γ - m) (d.π ∅ r) := hFi.sub (integrable_const m)
  have htm : Integrable (fun γ => tilt d Q r γ * F γ - tilt d Q r γ * m) (d.π ∅ r) :=
    htFi.sub (hti.mul_const m)
  rw [he, integral_sub htm hFm, integral_sub htFi (hti.mul_const m), integral_mul_const,
    integral_sub hFi (integrable_const m), integral_const, probReal_univ, one_smul, ht1, ← hm]
  ring

/-! ### The deletion form of the density -/

theorem missing_erase {Q : Finset (Site R R)} {γ : d.Collection} {j : InitialLabel R}
    {g : d.Word} (hj : γ j = Sum.inr g) (hg : g ∉ avoiding d Q) :
    Collection.erase γ j ∈ missing d Q ↔ γ ∈ missing d Q := by
  have hne (k : InitialLabel R) (hk : k ≠ j) : Collection.erase γ j k = γ k := by
    unfold Collection.erase Function.update
    exact dite_eq_right hk
  have hself : Collection.erase γ j j = Sum.inl () := by
    unfold Collection.erase Function.update
    exact dite_eq_left rfl
  constructor
  · intro h w hw
    obtain ⟨k, hk⟩ := (mem_memberList γ w).mp hw
    rcases eq_or_ne k j with rfl | hkj
    · rw [hj] at hk
      rwa [← Sum.inr_injective hk]
    · exact h w ((mem_memberList _ w).mpr ⟨k, (hne k hkj).trans hk⟩)
  · intro h w hw
    obtain ⟨k, hk⟩ := (mem_memberList _ w).mp hw
    rcases eq_or_ne k j with rfl | hkj
    · rw [hself] at hk
      cases hk
    · exact h w ((mem_memberList γ w).mpr ⟨k, (hne k hkj).symm.trans hk⟩)

theorem term_tilt_le {Q : Finset (Site R R)} {r : State (Site R R) Empty n}
    (h : 1 / 2 ≤ (d.π ∅ r).real (missing d Q)) (o : Site R R) {u : ℝ} (hu : 0 ≤ u) {m : ℕ}
    (hdist : ∀ g ∈ avoiding d Q, g.sites.sup (siteDist o) ≤ m + setDiameter g.sites)
    {γ : d.Collection} {j : InitialLabel R} {g : d.Word} (hj : γ j = Sum.inr g) :
    (spatialWeight d o u g)⁻¹ * ‖tilt d Q r γ - tilt d Q r (Collection.erase γ j)‖ ^ 2 ≤
      4 * Real.exp (u * m) * atSet d Q u g.1 := by
  by_cases hg : g ∈ avoiding d Q
  swap
  · have he : tilt d Q r (Collection.erase γ j) = tilt d Q r γ := by
      have hiff := missing_erase hj hg
      unfold tilt
      by_cases hm : γ ∈ missing d Q
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mpr hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mp hm)]
    rw [he, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (by positivity) (atSet_nonneg Q u _)
  have h1 : ‖tilt d Q r γ - tilt d Q r (Collection.erase γ j)‖ ≤ 2 := by
    have h2 : ((d.π ∅ r).real (missing d Q))⁻¹ ≤ 2 :=
      (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
    have h0 : 0 ≤ ((d.π ∅ r).real (missing d Q))⁻¹ := inv_nonneg.mpr measureReal_nonneg
    have hv (γ : d.Collection) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧ tilt d Q r γ = a := by
      unfold tilt
      by_cases hm : γ ∈ missing d Q
      · exact ⟨_, h0, h2, by rw [Set.indicator_of_mem hm, Complex.ofReal_inv]⟩
      · exact ⟨0, le_rfl, by norm_num, by rw [Set.indicator_of_notMem hm, Complex.ofReal_zero]⟩
    obtain ⟨a, ha0, ha2, ha⟩ := hv γ
    obtain ⟨b, hb0, hb2, hb⟩ := hv (Collection.erase γ j)
    rw [ha, hb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hg' : (g.1.1.biUnion (fun j => (d.rules j).patch) ∩ Q).Nonempty := hg
  rw [atSet, ite_eq_left hg', spatialWeight, ← Real.exp_neg, neg_mul, neg_neg]
  have h3 : Real.exp (u * (g.sites.sup (siteDist o) : ℕ)) ≤
      Real.exp (u * m) * Real.exp (u * setDiameter g.sites) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hdist g hg) hu)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine (mul_le_mul h3 h4 (sq_nonneg _) (by positivity)).trans_eq ?_
  change _ = 4 * Real.exp (u * m) * Real.exp (u * setDiameter g.sites)
  ring

theorem form_tilt_le (L : Laws d) {Q : Finset (Site R R)} {r : State (Site R R) Empty n}
    (h : 1 / 2 ≤ (d.π ∅ r).real (missing d Q)) (o : Site R R) {u : ℝ} (hu : 0 ≤ u) {m : ℕ}
    (hdist : ∀ g ∈ avoiding d Q, g.sites.sup (siteDist o) ≤ m + setDiameter g.sites) :
    d.form ∅ r (fun g => (spatialWeight d o u g)⁻¹) (tilt d Q r) ≤
      4 * Real.exp (u * m) * ∫ γ, shapeSum d (atSet d Q u) γ ∂d.π ∅ r := by
  have := L.prob r
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun γ => ?_)
    ((integrable_shapeSum _ _).const_mul _) (.of_forall fun γ => ?_)
  · refine Finset.sum_nonneg fun j _ => ?_
    rcases γ j with a | g
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (sq_nonneg _)
  dsimp only
  unfold shapeSum
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (members γ)) fun j _ _ => ?_)
  · rcases hj : γ j with a | g
    · simp
    · exact term_tilt_le h o hu hdist hj
  · refine mul_nonneg (by positivity) ?_
    rcases γ j with a | g
    · exact le_rfl
    · exact atSet_nonneg Q u g.1

/-- **The bias at one input** (e.del.bias at the first change): from the covariance inequality
and a bound on the diameter-weighted number of histories meeting `Q`. -/
theorem bias_sq_le (L : Laws d) {Q : Finset (Site R R)} {r : State (Site R R) Empty n}
    (o : Site R R) {u : ℝ} (hu : 0 ≤ u) {m : ℕ}
    (hdist : ∀ g ∈ avoiding d Q, g.sites.sup (siteDist o) ≤ m + setDiameter g.sites)
    {η : ℝ} (hη : η ≤ 1 / 2) (hsum : (∫ γ, shapeSum d (atSet d Q u) γ ∂d.π ∅ r) ≤ η)
    {F : d.Collection → ℂ} (hF : Measurable F) (hFb : boundedTest F)
    (hcov : ∀ h : d.Collection → ℂ, Measurable h → boundedTest h →
      ‖histCov (d.π ∅ r) h F‖ ^ 2 ≤
        4 * d.form ∅ r (spatialWeight d o u) F *
          d.form ∅ r (fun g => (spatialWeight d o u g)⁻¹) h) :
    ‖(∫ γ, F γ ∂d.π (avoiding d Q) r) - ∫ γ, F γ ∂d.π ∅ r‖ ^ 2 ≤
      16 * Real.exp (u * m) * η * d.form ∅ r (spatialWeight d o u) F := by
  have h := half_le_missing L Q hu r (hsum.trans hη)
  have h1 := hcov (tilt d Q r) (measurable_tilt Q r) ⟨2, by norm_num, norm_tilt_le h⟩
  rw [histCov_tilt L Q r h hF hFb] at h1
  have h2 := (form_tilt_le L h o hu hdist).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * Real.exp (u * m)))
  have h3 : 0 ≤ d.form ∅ r (spatialWeight d o u) F := by
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    rcases γ j with a | g
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) h3)).trans_eq ?_)
  ring

end SigmaModel.DelInitialRecovery
