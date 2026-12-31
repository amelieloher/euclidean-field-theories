module

public import SigmaModel.Proofs.Hist.MatchedIncrement.Grid

/-!
# Decay of the terms of the logarithm for `HistoryMatchedIncrement` (P2:L2182–2192)

`HistoryRestriction` at radius zero bounds the probability that a site is covered, and
`HistoryLocalAgreement` compares two states away from the change. Together they bound the
change of the terms of sites far from the changed set, with a sum linear in its size.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedIncrement

@[expose] public section

/-- `|log (1 - p) - log (1 - q)|` below one half. -/
theorem abs_log_one_sub_le {p q : ℝ} (hp : p ≤ 1 / 2) (hq : q ≤ 1 / 2) :
    |-Real.log (1 - p) - -Real.log (1 - q)| ≤ 2 * |p - q| := by
  have key : ∀ a b : ℝ, a ≤ 1 / 2 → b ≤ 1 / 2 →
      Real.log (1 - a) - Real.log (1 - b) ≤ 2 * |a - b| := by
    intro a b ha hb
    have hb' : 0 < 1 - b := by linarith
    rw [← Real.log_div (by linarith) hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hb')).trans ?_
    rw [div_sub_one hb'.ne', div_le_iff₀ hb']
    have h1 := neg_abs_le (a - b)
    have h2 := abs_nonneg (a - b)
    nlinarith
  rw [abs_le]
  have h1 := key p q hp hq
  have h2 := key q p hq hp
  rw [abs_sub_comm q p] at h2
  constructor <;> linarith

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

/-- The two bounds on coverage probabilities which are used. -/
structure Decay (d : StepData X Y (Site R R) J n) (K c κ : ℝ) : Prop where
  restrict : ∀ E Bex : Set d.Word, MeasurableSet E → MeasurableSet Bex → ∀ r ∈ d.chart,
    ∀ (x : Site R R) (s : ℕ),
    (∀ g ∈ Bex, ¬g.sites ⊆ Compact.neighbourhood {x} s ∨ (s : ℝ) ≤ g.1.count) →
    |prob d E r x - prob d (E ∪ Bex) r x| ≤ K * Real.exp (-c * d.b - κ * s)
  agreement : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart, ∀ r' ∈ d.chart,
    ∀ (x : Site R R) (s : ℕ), d.Agree (Compact.neighbourhood {x} s) r r' →
    |prob d E r x - prob d E r' x| ≤ K * Real.exp (-c * d.b - κ * s)

/-- The indicator of covering one site, as a test of the laws. -/
noncomputable def covTest (d : StepData X Y (Site R R) J n) (x : Site R R) : d.Collection → ℂ :=
  {γ | Cov d x γ}.indicator fun _ => 1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem localTest_covTest (x : Site R R) : localTest d {x} (covTest d x) := by
  refine ⟨measurable_const.indicator (measurableSet_cov d x), fun γ => ?_⟩
  have h : Cov d x (localRestriction d {x} γ) ↔ Cov d x γ := by
    unfold Cov
    simp only [mem_memberList]
    constructor
    · rintro ⟨g, ⟨j, hj⟩, hx⟩
      refine ⟨g, ⟨j, ?_⟩, hx⟩
      unfold localRestriction at hj
      cases hg : γ j with
      | inl u => simp [hg] at hj
      | inr g' =>
        simp only [hg] at hj
        split at hj
        · exact hj
        · simp at hj
    · rintro ⟨g, ⟨j, hj⟩, hx⟩
      refine ⟨g, ⟨j, ?_⟩, hx⟩
      unfold localRestriction
      simp only [hj]
      exact ite_eq_left ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_singleton_self x⟩⟩
  unfold covTest
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, h]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem norm_covTest_le (x : Site R R) (γ : d.Collection) : ‖covTest d x γ‖ ≤ 1 := by
  unfold covTest
  refine (norm_indicator_le_norm_self _ _).trans ?_
  simp

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem integral_covTest (E : Set d.Word) (r : State X Y n) (x : Site R R) :
    ∫ γ, covTest d x γ ∂d.π E r = (prob d E r x : ℂ) := by
  unfold covTest prob
  rw [integral_indicator_const _ (measurableSet_cov d x), Complex.real_smul, mul_one]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem norm_integral_sub (E E' : Set d.Word) (r r' : State X Y n) (x : Site R R) :
    ‖(∫ γ, covTest d x γ ∂d.π E r) - ∫ γ, covTest d x γ ∂d.π E' r'‖ =
      |prob d E r x - prob d E' r' x| := by
  rw [integral_covTest, integral_covTest, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

theorem decay_of {α v₁ v₂ B₁ B₂ c₁ c₂ : ℝ} {C : ℝ} {P sStar : ℕ} {c₀ cPath : ℝ}
    (hres : ∀ E Bex : Set d.Word, MeasurableSet E → MeasurableSet Bex →
      ∀ r ∈ d.chart, ∀ (A : Finset (Site R R)) (l : ℕ), A.Nonempty →
      (∀ g ∈ Bex, ¬g.sites ⊆ Compact.neighbourhood A l ∨ (1 : ℝ) * l ≤ g.1.count) →
      ∀ F : d.Collection → ℂ, localTest d A F → (∀ γ, ‖F γ‖ ≤ 1) →
        ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F γ ∂d.π (E ∪ Bex) r‖ ≤
          B₁ * A.card * Real.exp (-c₁ * d.b - v₁ * l))
    (hagr : RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
      ∀ E E' : Set d.Word, MeasurableSet E → MeasurableSet E' →
      ∀ r ∈ d.chart, ∀ r' ∈ d.chart, ∀ (A : Finset (Site R R)) (l : ℕ), A.Nonempty →
      d.Agree (Compact.neighbourhood A l) r r' →
      (∀ g : d.Word, g.sites ⊆ Compact.neighbourhood A l → (g ∈ E ↔ g ∈ E')) →
      ∀ F : d.Collection → ℂ, localTest d A F → (∀ γ, ‖F γ‖ ≤ 1) →
        ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F γ ∂d.π E' r'‖ ≤
          B₂ * A.card * Real.exp (-c₂ * d.b - v₂ * l))
    (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) (hi : Incoming d C P α sStar)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) {κ : ℝ} (hκ₁ : κ ≤ v₁) (hκ₂ : κ ≤ v₂) :
    Decay d (max B₁ B₂) (min c₁ c₂) κ := by
  have hb : 0 ≤ d.b := le_trans zero_le_one hp.positive.2.1
  have key : ∀ (B c v : ℝ), 0 ≤ B → B ≤ max B₁ B₂ → min c₁ c₂ ≤ c → κ ≤ v → ∀ s : ℕ,
      B * Real.exp (-c * d.b - v * s) ≤
        max B₁ B₂ * Real.exp (-(min c₁ c₂) * d.b - κ * s) := by
    intro B c v hB hBm hc hv s
    refine mul_le_mul hBm (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hB.trans hBm)
    have h1 := mul_le_mul_of_nonneg_right hc hb
    have h2 := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) s)
    linarith
  constructor
  · intro E Bex hE hBex r hr x s hex
    have h := hres E Bex hE hBex r hr {x} s (Finset.singleton_nonempty x)
      (by simpa only [one_mul] using hex) (covTest d x) (localTest_covTest x)
      (norm_covTest_le x)
    rw [norm_integral_sub, Finset.card_singleton, Nat.cast_one, mul_one] at h
    exact h.trans (key B₁ c₁ v₁ hB₁ (le_max_left _ _) (min_le_left _ _) hκ₁ s)
  · intro E hE r hr r' hr' x s hag
    have h := hagr hp hs hi E E hE hE r hr r' hr' {x} s (Finset.singleton_nonempty x) hag
      (fun _ _ => Iff.rfl) (covTest d x) (localTest_covTest x) (norm_covTest_le x)
    rw [norm_integral_sub, Finset.card_singleton, Nat.cast_one, mul_one] at h
    exact h.trans (key B₂ c₂ v₂ hB₂ (le_max_right _ _) (min_le_right _ _) hκ₂ s)

theorem facts_of (hNorm : HistoryNormalisation.Stmt) (hn : 3 ≤ n) {C : ℝ} {P : ℕ}
    {c₀ cPath : ℝ} (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) (hR : 3 ≤ R)
    (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) : Facts d := by
  have h := fun (E : Set d.Word) (hE : MeasurableSet E) =>
    hNorm n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hp hs E hE
  have h0 := h ∅ MeasurableSet.empty
  refine ⟨h0.1, h0.2.1, ?_, ?_, ?_, ?_⟩
  · intro E hE r
    have hm : Measurable (Function.uncurry (d.weight E)) := (h E hE).2.2.1
    exact hm.comp (measurable_const.prodMk measurable_id)
  · intro E hE r hr γ
    exact (h E hE).2.2.2.2.1 r hr γ
  · intro E hE r hr
    exact ((h E hE).2.2.2.2.2 r hr).1
  · intro E hE r hr
    exact ((h E hE).2.2.2.2.2 r hr).2.1

omit [DecidableEq X] [DecidableEq Y] in
theorem Decay.prob_le {K c κ : ℝ} (h : Decay d K c κ) (hF : Facts d) {E : Set d.Word}
    (hE : MeasurableSet E) {r : State X Y n} (hr : r ∈ d.chart) (x : Site R R) :
    prob d E r x ≤ K * Real.exp (-c * d.b) := by
  have h0 := h.restrict E (hit d x) hE (measurableSet_hit d x) r hr x 0
    (fun g _ => Or.inr (by simp))
  rw [prob_union_hit E r x hF hE hr, sub_zero, Nat.cast_zero, mul_zero, sub_zero] at h0
  exact (le_abs_self _).trans h0

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem prob_nonneg (E : Set d.Word) (r : State X Y n) (x : Site R R) : 0 ≤ prob d E r x :=
  measureReal_nonneg

/-- The standing assumption: coverage is rare. -/
structure Rare (d : StepData X Y (Site R R) J n) (K c κ : ℝ) : Prop where
  facts : Facts d
  decay : Decay d K c κ
  small : K * Real.exp (-c * d.b) ≤ 1 / 4

variable {K c κ : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem Rare.prob_le_half (h : Rare d K c κ) {E : Set d.Word} (hE : MeasurableSet E)
    {r : State X Y n} (hr : r ∈ d.chart) (x : Site R R) : prob d E r x ≤ 1 / 2 :=
  ((h.decay.prob_le h.facts hE hr x).trans h.small).trans (by norm_num)

omit [DecidableEq X] [DecidableEq Y] in
theorem Rare.logStep_eq (h : Rare d K c κ) {E : Set d.Word} (hE : MeasurableSet E)
    {r : State X Y n} (hr : r ∈ d.chart) (x : Site R R) :
    logStep d E r x = -Real.log (1 - prob d E r x) :=
  HistoryMatchedIncrement.logStep_eq h.facts hE hr x
    (lt_of_le_of_lt (h.prob_le_half hE hr x) (by norm_num))

omit [DecidableEq X] [DecidableEq Y] in
theorem Rare.abs_logStep_le (h : Rare d K c κ) {E : Set d.Word} (hE : MeasurableSet E)
    {r : State X Y n} (hr : r ∈ d.chart) (x : Site R R) :
    |logStep d E r x| ≤ 2 * (K * Real.exp (-c * d.b)) := by
  have h1 := abs_log_one_sub_le (h.prob_le_half hE hr x) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [sub_zero, Real.log_one, neg_zero, sub_zero, sub_zero, ← h.logStep_eq hE hr x,
    abs_of_nonneg (prob_nonneg E r x)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h.decay.prob_le h.facts hE hr x) (by norm_num))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem logSum_sub_le {r r' : State X Y n} (φ : Site R R → ℝ) (L : List (Site R R))
    (h : ∀ E : Set d.Word, MeasurableSet E → ∀ x ∈ L,
      |logStep d E r x - logStep d E r' x| ≤ φ x)
    (E : Set d.Word) (hE : MeasurableSet E) :
    |logSum d r E L - logSum d r' E L| ≤ (L.map φ).sum := by
  induction L generalizing E with
  | nil => simp [logSum]
  | cons x L ih =>
    have h1 := h E hE x List.mem_cons_self
    have h2 := ih (fun E hE y hy => h E hE y (List.mem_cons_of_mem _ hy))
      (E ∪ hit d x) (hE.union (measurableSet_hit d x))
    rw [List.map_cons, List.sum_cons]
    change |(logStep d E r x + logSum d r (E ∪ hit d x) L) -
      (logStep d E r' x + logSum d r' (E ∪ hit d x) L)| ≤ _
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

omit [DecidableEq X] [DecidableEq Y] in
/-- Any list of sites changes by at most its length times the coverage bound. -/
theorem Rare.logSum_crude (h : Rare d K c κ) {r r' : State X Y n} (hr : r ∈ d.chart)
    (hr' : r' ∈ d.chart) {E : Set d.Word} (hE : MeasurableSet E) (L : List (Site R R)) :
    |logSum d r E L - logSum d r' E L| ≤ L.length * (4 * (K * Real.exp (-c * d.b))) := by
  refine (logSum_sub_le (fun _ => 4 * (K * Real.exp (-c * d.b))) L
    (fun F hF x _ => ?_) E hE).trans_eq ?_
  · have h1 := h.abs_logStep_le hF hr x
    have h2 := h.abs_logStep_le hF hr' x
    exact (abs_sub _ _).trans (by linarith)
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul]

omit [DecidableEq X] [DecidableEq Y] in
/-- The sites far from the change. -/
theorem Rare.logSum_far (h : Rare d K c κ) (hK : 0 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {r r' : State X Y n} (hr : r ∈ d.chart) (hr' : r' ∈ d.chart) {A : Finset (Site R R)}
    (hA : A.Nonempty) (hag : d.Agree (Finset.univ \ A) r r') (t : ℕ) {L : List (Site R R)}
    (hL : L.Nodup) (hfar : ∀ x ∈ L, x ∉ Compact.neighbourhood A t)
    {E : Set d.Word} (hE : MeasurableSet E) :
    |logSum d r E L - logSum d r' E L| ≤
      2 * K * Real.exp κ * (8 / κ) ^ 2 * A.card * Real.exp (-c * d.b - κ * t / 2) := by
  let φ : Site R R → ℝ := fun x =>
    2 * (K * Real.exp (-c * d.b - κ * ((A.inf' hA fun a => siteDist a x : ℕ) - 1 : ℝ)))
  have hstep : ∀ F : Set d.Word, MeasurableSet F → ∀ x ∈ L,
      |logStep d F r x - logStep d F r' x| ≤ φ x := by
    intro F hF x hx
    obtain ⟨a, ha, hax⟩ := Finset.exists_mem_eq_inf' hA fun a => siteDist a x
    have hfa : t < siteDist a x := by
      by_contra hc
      exact hfar x hx (mem_nbhd.mpr ⟨a, ha, by
        rw [Bg.PathGeometry.dist_comm]
        omega⟩)
    have hagx : d.Agree (Compact.neighbourhood {x} (siteDist a x - 1)) r r' := by
      intro z hz
      refine hag z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzA => ?_⟩)
      obtain ⟨w, hw, hd⟩ := mem_nbhd.mp hz
      rw [Finset.mem_singleton.mp hw] at hd
      have h1 : A.inf' hA (fun a => siteDist a x) ≤ siteDist (d.blockOf z) x :=
        Finset.inf'_le (fun a => siteDist a x) hzA
      omega
    have hp := h.decay.agreement F hF r hr r' hr' x _ hagx
    rw [Nat.cast_sub (by omega : 1 ≤ siteDist a x), Nat.cast_one, ← hax] at hp
    rw [h.logStep_eq hF hr, h.logStep_eq hF hr']
    exact (abs_log_one_sub_le (h.prob_le_half hF hr x) (h.prob_le_half hF hr' x)).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  refine (logSum_sub_le φ L hstep E hE).trans ?_
  rw [← List.sum_toFinset φ hL]
  have hM : 0 ≤ 2 * K * Real.exp κ * Real.exp (-c * d.b) := by positivity
  refine (sum_far_le hκ hκ1 A t L.toFinset φ hM fun x hx => ?_).trans_eq ?_
  · obtain ⟨a, ha, hax⟩ := Finset.exists_mem_eq_inf' hA fun a => siteDist a x
    refine ⟨a, ha, ?_, le_of_eq ?_⟩
    · by_contra hc
      exact hfar x (List.mem_toFinset.mp hx) (mem_nbhd.mpr ⟨a, ha, by
        rw [Bg.PathGeometry.dist_comm]
        omega⟩)
    · have he : -c * d.b - κ * ((siteDist a x : ℝ) - 1) =
          κ + -c * d.b + -κ * siteDist a x := by ring
      simp only [φ, hax]
      rw [he, Real.exp_add, Real.exp_add]
      ring
  · have he : -c * d.b - κ * t / 2 = -c * d.b + -κ * t / 2 := by ring
    rw [he, Real.exp_add]
    ring

end

end SigmaModel.HistoryMatchedIncrement
