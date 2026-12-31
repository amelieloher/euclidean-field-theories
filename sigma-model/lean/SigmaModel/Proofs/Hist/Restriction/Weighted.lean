module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Weighted history integral for u.hist.restrict and l.hist.local/cov (P2:L2159–2174)

The integral of the birth-rate envelope times the covering weight of a test set
decays in the distance which the history has to bridge, or in its failure count.
Both targets of this folder reduce to this estimate.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryRestriction

/-- A fixed power of the logarithm is eventually below any linear function. -/
theorem eventually_polylog_le (B : ℝ) (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, ∀ b, b₀ ≤ b → B * (1 + Real.log b) ^ Q ≤ ε * b := by
  have hD : 0 < |B| * 2 ^ Q + 1 := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := Q)).def (div_pos hε hD)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp h
  refine ⟨max a (Real.exp 1), fun b hb => ?_⟩
  have hbe : Real.exp 1 ≤ b := (le_max_right _ _).trans hb
  have hb0 : 0 < b := (Real.exp_pos 1).trans_le hbe
  have hlog : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr hbe
  have h1 := ha b ((le_max_left _ _).trans hb)
  rw [id_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hb0.le] at h1
  have h2 : (1 + Real.log b) ^ Q ≤ 2 ^ Q * Real.log b ^ Q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) Q
  calc
    B * (1 + Real.log b) ^ Q ≤ |B| * (2 ^ Q * Real.log b ^ Q) :=
      mul_le_mul (le_abs_self B) h2 (pow_nonneg (by linarith) Q) (abs_nonneg B)
    _ ≤ (|B| * 2 ^ Q) * (ε / (|B| * 2 ^ Q + 1) * b) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (|B| * 2 ^ Q + 1) * (ε / (|B| * 2 ^ Q + 1) * b) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε * b := by field_simp

/-- The distance of a site to a nonempty set is attained. -/
theorem exists_setDistance_singleton {R : ℕ} [NeZero R] {A : Finset (Site R R)}
    (hA : A.Nonempty) (y : Site R R) : ∃ a ∈ A, setDistance {y} A = siteDist y a := by
  have h : (({y} : Finset (Site R R)) ×ˢ A).Nonempty := (Finset.singleton_nonempty y).product hA
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' h (fun xy => siteDist xy.1 xy.2)
  rw [Finset.mem_product, Finset.mem_singleton] at hp
  refine ⟨p.2, hp.2, ?_⟩
  rw [setDistance, dite_eq_left h, he, hp.1]

theorem setDistance_le_siteDist {R : ℕ} [NeZero R] {A D : Finset (Site R R)}
    {x y : Site R R} (hx : x ∈ A) (hy : y ∈ D) : setDistance A D ≤ siteDist x y := by
  have h : (x, y) ∈ A ×ˢ D := Finset.mk_mem_product hx hy
  rw [setDistance, dite_eq_left ⟨_, h⟩]
  exact Finset.inf'_le (fun xy : Site R R × Site R R => siteDist xy.1 xy.2) h

theorem siteDist_le_setDiameter {R : ℕ} [NeZero R] {A : Finset (Site R R)}
    {x y : Site R R} (hx : x ∈ A) (hy : y ∈ A) : siteDist x y ≤ setDiameter A :=
  (Finset.le_sup (f := fun y => siteDist x y) hy).trans
    (Finset.le_sup (f := fun x => A.sup fun y => siteDist x y) hx)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- A function of the discrete shape of a word is measurable. -/
theorem measurable_of_shape {γ : Type*} [MeasurableSpace γ]
    (f : Shape J d.budget → γ) : Measurable (fun g : d.Word => f g.1) := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun a =>
    (measurable_const : Measurable fun _ : (a.1 → ℝ) × Marks d.rules a => f a) hs

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_insert :
    Measurable (Function.uncurry
      (Collection.insert : d.Collection → d.Word → d.Collection)) := by
  classical
  refine Measurable.of_eval fun j => ?_
  let T : Set d.Word :=
    {g | ∃ h : g.1.failures.Nonempty, g.1.failures.min' h = j}
  have hT : MeasurableSet T := by
    have h := measurable_of_shape (d := d)
      (fun s => ∃ h : s.failures.Nonempty, s.failures.min' h = j)
    exact h.setOf
  have he : (fun z : d.Collection × d.Word =>
      Function.uncurry (Collection.insert : d.Collection → d.Word → d.Collection) z j) =
      fun z => if z.2 ∈ T then Sum.inr z.2 else z.1 j := by
    funext z
    unfold Function.uncurry Collection.insert
    by_cases h : z.2.1.failures.Nonempty
    · rw [dite_eq_left h]
      by_cases hj : z.2.1.failures.min' h = j
      · rw [ite_eq_left (show z.2 ∈ T from ⟨h, hj⟩), ← hj, Function.update_self]
      · rw [ite_eq_right (show z.2 ∉ T from fun ⟨_, e⟩ => hj e),
          Function.update_of_ne (Ne.symm hj)]
    · rw [dite_eq_right h, ite_eq_right (show z.2 ∉ T from fun ⟨h', _⟩ => h h')]
  rw [he]
  exact Measurable.ite (measurable_snd hT) (measurable_inr.comp measurable_snd)
    ((measurable_pi_apply j).comp measurable_fst)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList_of_eq {γ : d.Collection} {j : J} {g : d.Word}
    (h : γ j = Sum.inr g) : g ∈ memberList γ := by
  classical
  simp only [memberList, List.mem_filterMap, Finset.mem_sort]
  exact ⟨j, by simp [members, h], by simp [h]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_subset {g : d.Word} (hg : g.IsHistory d.cap) : g.1.failures ⊆ g.1.1 := by
  classical
  intro j hj
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨j, hj, by simp [neighbours]⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A test on `A` does not see the insertion of a history which avoids `A`. -/
theorem norm_delta_localTest_le {A : Finset (Site R R)} {F : d.Collection → ℂ}
    (hF : localTest d A F) (h1 : ∀ γ, ‖F γ‖ ≤ 1) (E : Set d.Word) (r : State X Y n)
    (γ : d.Collection) (g : d.Word) :
    ‖d.delta E r F γ g‖ ≤ if (g.sites ∩ A).Nonempty then 2 else 0 := by
  classical
  by_cases hA : (g.sites ∩ A).Nonempty
  · rw [ite_eq_left hA]
    unfold StepData.delta
    split_ifs
    · exact (norm_sub_le _ _).trans (by linarith [h1 (Collection.insert γ g), h1 γ])
    · rw [norm_zero]; exact zero_le_two
  rw [ite_eq_right hA]
  unfold StepData.delta
  split_ifs with ha
  swap
  · rw [norm_zero]
  have hres : localRestriction d A (Collection.insert γ g) = localRestriction d A γ := by
    by_cases hne : g.1.failures.Nonempty
    · have hj : g.1.failures.min' hne ∈ g.1.failures := Finset.min'_mem _ _
      have hslot : γ (g.1.failures.min' hne) = Sum.inl () := by
        cases hc : γ (g.1.failures.min' hne) with
        | inl u => rfl
        | inr h =>
          have hh := ha.1.2.1.1 _ h hc
          have hdis : Disjoint g.1.1 h.1.1 := ha.2.2.2.2 h (mem_memberList_of_eq hc)
          exact absurd (failures_subset hh.1 hh.2.1)
            (Finset.disjoint_left.mp hdis (failures_subset ha.2.1 hj))
      funext k
      rw [Collection.insert, dite_eq_left hne]
      unfold localRestriction
      by_cases hk : k = g.1.failures.min' hne
      · subst hk
        rw [Function.update_self, hslot]
        exact ite_eq_right hA
      · rw [Function.update_of_ne hk]
    · rw [Collection.insert, dite_eq_right hne]
  rw [hF.2 (Collection.insert γ g), hres, ← hF.2 γ, sub_self, norm_zero]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem coverWeight_nonneg (A : Finset (Site R R)) (u : ℝ) (g : d.Word) :
    0 ≤ coverWeight d A u g :=
  Finset.sum_nonneg fun _ _ => Real.exp_nonneg _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem one_le_coverWeight {A : Finset (Site R R)} (u : ℝ) {g : d.Word}
    (h : (g.sites ∩ A).Nonempty) : 1 ≤ coverWeight d A u g := by
  obtain ⟨y, hy⟩ := h
  rw [Finset.mem_inter] at hy
  have h0 : setDistance {y} A = 0 := by
    have h := setDistance_le_siteDist (Finset.mem_singleton_self y) hy.2
    have hs : siteDist y y = 0 := by simp [siteDist]
    omega
  have h1 : Real.exp (-u * setDistance {y} A) = 1 := by simp [h0]
  rw [← h1]
  exact Finset.single_le_sum (f := fun y => Real.exp (-u * setDistance {y} A))
    (fun _ _ => Real.exp_nonneg _) hy.1

omit [DecidableEq X] [DecidableEq Y] in
/-- The insertion difference of a test on `A` is controlled by the covering weight. -/
theorem norm_delta_le_coverWeight {A : Finset (Site R R)} {F : d.Collection → ℂ}
    (hF : localTest d A F) (h1 : ∀ γ, ‖F γ‖ ≤ 1) (u : ℝ) (E : Set d.Word)
    (r : State X Y n) (γ : d.Collection) (g : d.Word) :
    ‖d.delta E r F γ g‖ ≤ 2 * coverWeight d A u g := by
  refine (norm_delta_localTest_le hF h1 E r γ g).trans ?_
  split_ifs with h
  · linarith [one_le_coverWeight (d := d) u h]
  · linarith [coverWeight_nonneg (d := d) A u g]

/-- One term of the covering weight, when the history has to bridge the length `l`
or has many failures (P2:L2165–2167). -/
private theorem term_bound {c b v M cStar l k dy : ℝ} (hcb : 0 ≤ c * b) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hdy : 0 ≤ dy) (hM : v * M ≤ c * b)
    (hs : v ≤ c * b * cStar) (h : l ≤ dy + M * k ∨ cStar * l ≤ k) :
    Real.exp (-2 * c * b * k) * Real.exp (-(2 * v) * dy) ≤
      Real.exp (-v * l) * Real.exp (-v * dy) * Real.exp (-c * b * k) := by
  simp only [← Real.exp_add, Real.exp_le_exp]
  rcases h with h | h
  · have h1 := mul_le_mul_of_nonneg_left h hv
    have h2 := mul_le_mul_of_nonneg_right hM hk
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right hs hl
    have h2 := mul_le_mul_of_nonneg_left h hcb
    have h3 := mul_nonneg hv hdy
    nlinarith

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The restriction integral, P2:L2165–2169. -/
theorem lintegral_history_le {A : Finset (Site R R)} (hA : A.Nonempty)
    {c v l cStar M Bw K K₀ : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ d.b) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hBw : 0 ≤ Bw) (hK₀ : 0 ≤ K₀)
    (hM : v * M ≤ c * d.b) (hs : v ≤ c * d.b * cStar)
    (hcount : ∀ g : d.Word, g.IsHistory d.cap → (setDiameter g.sites : ℝ) ≤ M * g.1.count)
    (hsum : ∀ x : Site R R,
      ∫⁻ g in {g : d.Word | x ∈ g.sites},
        ENNReal.ofReal (Real.exp (-c * d.b * g.1.count))
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
        ENNReal.ofReal (Bw * Real.exp (-c * d.b / 2)))
    (hexp : ∀ o : Site R R, ∑ y, Real.exp (-v * siteDist o y) ≤ K)
    (F : d.Word → ℝ≥0∞)
    (hF : ∀ g, F g ≠ 0 → g.IsHistory d.cap ∧
      ((∃ z ∈ g.sites, l ≤ setDistance {z} A) ∨ cStar * l ≤ g.1.count) ∧
      F g ≤ ENNReal.ofReal
        (K₀ * (Real.exp (-2 * c * d.b * g.1.count) * coverWeight d A (2 * v) g))) :
    ∫⁻ g, F g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
      ENNReal.ofReal (K₀ * (Bw * K) * A.card * Real.exp (-c * d.b / 2 - v * l)) := by
  classical
  let w (y : Site R R) : ℝ := K₀ * Real.exp (-v * l) * Real.exp (-v * setDistance {y} A)
  let e (g : d.Word) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c * d.b * g.1.count))
  let T (y : Site R R) : Set d.Word := {g | y ∈ g.sites}
  have hw (y : Site R R) : 0 ≤ w y := by dsimp [w]; positivity
  have hT (y : Site R R) : MeasurableSet (T y) :=
    (measurable_of_shape (d := d)
      (fun s => y ∈ s.1.biUnion fun j => (d.rules j).patch)).setOf
  have he : Measurable e :=
    measurable_of_shape (d := d) fun s => ENNReal.ofReal (Real.exp (-c * d.b * s.count))
  have hpoint (g : d.Word) : F g ≤ ∑ y, ENNReal.ofReal (w y) * (T y).indicator e g := by
    by_cases h0 : F g = 0
    · rw [h0]; exact zero_le
    obtain ⟨hg, hcase, hle⟩ := hF g h0
    have hsumT : (∑ y, ENNReal.ofReal (w y) * (T y).indicator e g) =
        ∑ y ∈ g.sites, ENNReal.ofReal (w y) * e g := by
      simp only [Set.indicator_apply, mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp [T]
    rw [hsumT]
    refine hle.trans ?_
    have hterm : ∀ y ∈ g.sites,
        K₀ * (Real.exp (-2 * c * d.b * g.1.count) *
          Real.exp (-(2 * v) * setDistance {y} A)) ≤
          w y * Real.exp (-c * d.b * g.1.count) := by
      intro y hy
      have h : l ≤ (setDistance {y} A : ℝ) + M * g.1.count ∨ cStar * l ≤ g.1.count := by
        refine hcase.imp_left fun ⟨z, hz, hzl⟩ => ?_
        obtain ⟨a, ha, hya⟩ := exists_setDistance_singleton hA y
        have h1 : setDistance {z} A ≤ setDiameter g.sites + setDistance {y} A := by
          refine (setDistance_le_siteDist (Finset.mem_singleton_self z) ha).trans ?_
          refine (CompactLocalCentres.siteDist_triangle z y a).trans ?_
          rw [hya]
          exact Nat.add_le_add_right (siteDist_le_setDiameter hz hy) _
        have h2 : (setDistance {z} A : ℝ) ≤
            setDiameter g.sites + setDistance {y} A := by exact_mod_cast h1
        linarith [hcount g hg]
      have h := mul_le_mul_of_nonneg_left (term_bound (mul_nonneg hc hb) hv
        (Nat.cast_nonneg _) hl (Nat.cast_nonneg _) hM hs h) hK₀
      refine h.trans (le_of_eq ?_)
      dsimp [w]
      ring
    have hreal : K₀ * (Real.exp (-2 * c * d.b * g.1.count) * coverWeight d A (2 * v) g) ≤
        ∑ y ∈ g.sites, w y * Real.exp (-c * d.b * g.1.count) := by
      rw [coverWeight, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hw y) (Real.exp_nonneg _)]
    exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (hw y)
  have hwsum : ∑ y, w y ≤ K₀ * Real.exp (-v * l) * (A.card * K) := by
    dsimp only [w]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ ∑ y, ∑ a ∈ A, Real.exp (-v * siteDist a y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        obtain ⟨a, ha, hya⟩ := exists_setDistance_singleton hA y
        rw [hya, SquareTorus.siteDist_comm]
        exact Finset.single_le_sum (f := fun a => Real.exp (-v * siteDist a y))
          (fun _ _ => Real.exp_nonneg _) ha
      _ = ∑ a ∈ A, ∑ y, Real.exp (-v * siteDist a y) := Finset.sum_comm
      _ ≤ ∑ _a ∈ A, K := Finset.sum_le_sum fun a _ => hexp a
      _ = A.card * K := by rw [Finset.sum_const, nsmul_eq_mul]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_finsetSum _ fun y _ => (he.indicator (hT y)).const_mul _]
  calc
    _ ≤ ∑ y, ENNReal.ofReal (w y) * ENNReal.ofReal (Bw * Real.exp (-c * d.b / 2)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (hT y)]
      exact mul_le_mul_right (hsum y) _
    _ = ENNReal.ofReal ((∑ y, w y) * (Bw * Real.exp (-c * d.b / 2))) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ => hw y,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun y _ => hw y)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right hwsum (by positivity)).trans (le_of_eq ?_)
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring

/-- The birth rates integrated against a factor which is bounded by the covering
weight of `A` and only charges histories bridging the length `l` (P2:L2163–2169).
The constants come from the rate, count and summation bounds of l.hist.inverse. -/
theorem birth_integral_le (hRate : HistoryBirthRates.Stmt) (hSum : HistoryWordSum.Stmt)
    (hCount : HistoryWordCount.Stmt) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 3 ≤ n)
    (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ) (hC : 1 ≤ C) (hc₀ : 0 < c₀)
    (hcPath : 0 < cPath) {cStar : ℝ} (hcStar : 0 < cStar) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
      (∀ γ g, 0 ≤ d.rate E r γ g) ∧
      Measurable (fun z : d.Collection × d.Word => d.rate E r z.1 z.2) ∧
      ∀ (A : Finset (Site R R)), A.Nonempty → ∀ (l K₀ : ℝ), 0 ≤ l → 0 ≤ K₀ →
      ∀ (γ : d.Collection) (F : d.Word → ℝ≥0∞),
        (∀ g, d.rate E r γ g ≠ 0 → F g ≠ 0 →
          ((∃ z ∈ g.sites, l ≤ setDistance {z} A) ∨ cStar * l ≤ g.1.count) ∧
          F g ≤ ENNReal.ofReal (K₀ * coverWeight d A (α / 16) g)) →
        ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * F g
          ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
          ENNReal.ofReal (K₀ * B * A.card * Real.exp (-c * d.b - α / 32 * l)) := by
  have hv : (0 : ℝ) < α / 32 := by positivity
  obtain ⟨Br, c, br, _, hc, hbr, hr⟩ := hRate n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Bw, bw, hBw, _, hw⟩ := hSum n hn C P c₀ cPath hC hc₀ hcPath 0 c le_rfl hc
  obtain ⟨Bm, Q, bm, _, _, hm⟩ := hCount n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨bp, hp⟩ := eventually_polylog_le (α / 32 * Bm) Q hc
  obtain ⟨K, hK, hexp⟩ := CompactLocalCentres.exp_siteDist_sum hv
  let b₀ := max br (max bw (max bm (max bp (α / 32 / (c * cStar)))))
  refine ⟨Bw * K, c / 2, b₀, mul_pos hBw (zero_lt_one.trans_le hK), by positivity,
    hbr.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hP hS hI E hE r hrc
  have hbr' : br ≤ d.b := (le_max_left _ _).trans hb
  have hb1 := (le_max_right _ _).trans hb
  have hbw : bw ≤ d.b := (le_max_left _ _).trans hb1
  have hb2 := (le_max_right _ _).trans hb1
  have hbm : bm ≤ d.b := (le_max_left _ _).trans hb2
  have hb3 := (le_max_right _ _).trans hb2
  have hbp : bp ≤ d.b := (le_max_left _ _).trans hb3
  have hbs : α / 32 / (c * cStar) ≤ d.b := (le_max_right _ _).trans hb3
  have hb0 : 0 ≤ d.b := zero_le_one.trans (hbr.trans hbr')
  obtain ⟨hrate, hmeas, -⟩ := hr R hR X Y J d hbr' hP hS hI E hE r hrc
  refine ⟨fun γ g => (hrate γ g).1, hmeas, ?_⟩
  intro A hA l K₀ hl hK₀ γ F hF
  have hwords := (hm R hR X Y J d hbm hP hS).2
  have hsum (x : Site R R) :
      ∫⁻ g in {g : d.Word | x ∈ g.sites},
        ENNReal.ofReal (Real.exp (-c * d.b * g.1.count))
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
        ENNReal.ofReal (Bw * Real.exp (-c * d.b / 2)) := by
    simpa only [zero_mul, add_zero] using hw R hR X Y J d hbw hP hS x
  have hM : α / 32 * (Bm * (1 + Real.log d.b) ^ Q) ≤ c * d.b := by
    rw [← mul_assoc]
    exact hp d.b hbp
  have hs : α / 32 ≤ c * d.b * cStar := by
    rw [div_le_iff₀ (mul_pos hc hcStar)] at hbs
    nlinarith
  have hcount (g : d.Word) (hg : g.IsHistory d.cap) :
      (setDiameter g.sites : ℝ) ≤ Bm * (1 + Real.log d.b) ^ Q * g.1.count := by
    refine le_trans ?_ (hwords g hg).2.1
    exact_mod_cast Nat.le_add_left _ _
  have h := lintegral_history_le (d := d) (A := A) hA (c := c) (v := α / 32) (l := l)
    (cStar := cStar) (M := Bm * (1 + Real.log d.b) ^ Q) (Bw := Bw) (K := K) (K₀ := K₀)
    hc.le hb0 hv.le hl hBw.le hK₀ hM hs hcount hsum (fun o => hexp R o)
    (fun g => ENNReal.ofReal (d.rate E r γ g) * F g) (by
      intro g hg
      have hr0 : d.rate E r γ g ≠ 0 := fun h => hg (by rw [h, ENNReal.ofReal_zero, zero_mul])
      obtain ⟨hcase, hle⟩ := hF g hr0 (right_ne_zero_of_mul hg)
      have hhist : g.IsHistory d.cap := by
        unfold StepData.rate at hr0
        split_ifs at hr0 with h
        · exact h.2.1
        · exact absurd rfl hr0
      refine ⟨hhist, hcase, ?_⟩
      have h2 : 2 * (α / 32) = α / 16 := by ring
      rw [h2, mul_left_comm K₀, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hrate γ g).2) hle)
  have he : -(c / 2) * d.b - α / 32 * l = -c * d.b / 2 - α / 32 * l := by ring
  rw [he]
  exact h

end SigmaModel.HistoryRestriction
