module

public import SigmaModel.Proofs.Hist.MatchedIncrement.Compare

/-!
# Matched terms of the logarithm for `HistoryMatchedIncrement` (P2:L2187)

For a site near the changed set, histories leaving its neighbourhood are suppressed by
the restriction bound on both grids, and the restricted coverage probabilities agree
through the retained correspondence.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedIncrement

@[expose] public section

variable {X Y J X' Y' J' : Type}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  {R R' n : ℕ} [NeZero R] [NeZero R']
  {d : StepData X Y (Site R R) J n} {d' : StepData X' Y' (Site R' R') J' n}
  {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
  {m : Compact.Match A A' l}
  {p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m}
  {B : Finset (Site R R)} {B' : Finset (Site R' R')}

/-- The histories which are not retained around one site. -/
def outside (d : StepData X Y (Site R R) J n) (x : Site R R) (s cap : ℕ) : Set d.Word :=
  {g | ¬g.sites ⊆ Compact.neighbourhood {x} s ∨ (s ≤ g.1.count ∧ cap < g.1.count)}

omit [Fintype J] [LinearOrder J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem measurableSet_outside (x : Site R R) (s cap : ℕ) :
    MeasurableSet (outside d x s cap) :=
  measurableSet_shape (rules := d.rules) (budget := d.budget) fun σ =>
    ¬(σ.1.biUnion fun j => (d.rules j).patch) ⊆ Compact.neighbourhood {x} s ∨
      (s ≤ σ.count ∧ cap < σ.count)

omit [DecidableEq X] [DecidableEq Y] in
/-- Active collections of the restricted law are retained. -/
theorem weight_supported {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) {F : Set d.Word} {x : Site R R} {s cap : ℕ}
    (hcap : ∀ k ≤ d.cap, ¬(s ≤ k ∧ cap < k) → k ≤ cap)
    (hB : Compact.neighbourhood {x} s ⊆ B) (r : State X Y n) :
    ∀ᵐ γ ∂ref d, γ ∉ retainedCollections d B cap →
      d.weight (F ∪ outside d x s cap) r γ = 0 := by
  refine (ae_tieFree d hp).mono fun γ htie hγ => ?_
  refine ite_eq_right fun ha => hγ ?_
  have hmem : ∀ g ∈ memberList γ, g.IsHistory d.cap →
      g.IsHistory cap ∧ g.sites ⊆ B := by
    intro g hg hh
    have hno := (ha.2.2 g hg).1
    have h1 : g.sites ⊆ Compact.neighbourhood {x} s := by
      by_contra h
      exact hno (Or.inr (Or.inl h))
    have h2 : g.1.count ≤ cap :=
      hcap _ hh.2.2.2 fun h => hno (Or.inr (Or.inr h))
    exact ⟨⟨hh.1, hh.2.1, hh.2.2.1, h2⟩, h1.trans hB⟩
  have hslot : ∀ j g, γ j = Sum.inr g → g ∈ memberList γ :=
    fun j g h => mem_memberList.mpr ⟨j, h⟩
  refine ⟨⟨fun j g h => ?_, ha.2.1.2⟩, fun g hg => ?_⟩
  · have h0 := ha.2.1.1 j g h
    exact ⟨(hmem g (hslot j g h) h0.1).1, h0.2⟩
  · obtain ⟨j, hj⟩ := mem_memberList.mp hg
    have h := hmem g hg (ha.2.1.1 j g hj).1
    exact ⟨h.1, h.2, htie g hg⟩

/-- What the retained comparison needs from the two grids. -/
structure Matched (d : StepData X Y (Site R R) J n) (d' : StepData X' Y' (Site R' R') J' n)
    {m : Compact.Match A A' l} (p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m)
    (C : ℝ) (P : ℕ) (c₀ cPath α : ℝ) (sStar : ℕ) (K c κ : ℝ) : Prop where
  rare : Rare d K c κ
  rare' : Rare d' K c κ
  strength : d'.b = d.b
  props : RuleProperties d C P c₀ cPath
  props' : RuleProperties d' C P c₀ cPath
  energy : MatchedEnergy d d' p C P α sStar
  inverse : ∀ r ∈ d.chart, ∀ γ : d.Collection, Hist.Collection.Valid d.cap γ →
    (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Hist.Collection.undo γ r ∈ d.chart
  inverse' : ∀ r ∈ d'.chart, ∀ γ : d'.Collection, Hist.Collection.Valid d'.cap γ →
    (∀ g ∈ memberList γ, r ∈ d'.closedSupport g) → Hist.Collection.undo γ r ∈ d'.chart

/-- The radii used around a matched site. -/
structure Radii (d : StepData X Y (Site R R) J n) (d' : StepData X' Y' (Site R' R') J' n)
    (l t s h q sStar : ℕ) : Prop where
  inside : t + s ≤ q
  outer : q ≤ l
  step : t + s + h ≤ l
  large : sStar ≤ h
  cap : ∀ k ≤ d.cap, ¬(s ≤ k ∧ min d.cap d'.cap < k) → k ≤ min d.cap d'.cap
  cap' : ∀ k ≤ d'.cap, ¬(s ≤ k ∧ min d.cap d'.cap < k) → k ≤ min d.cap d'.cap

variable {C : ℝ} {P : ℕ} {c₀ cPath α : ℝ} {sStar t s h q : ℕ} {K c κ : ℝ}

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The coverage probabilities of the two restricted laws agree up to a relative error. -/
theorem prob_restricted (H : Matched d d' p C P c₀ cPath α sStar K c κ)
    (Ra : Radii d d' l t s h q sStar)
    (e : RetainedMatch d d' p (Compact.neighbourhood A q) (Compact.neighbourhood A' q))
    {F : Set d.Word} {F' : Set d'.Word} (hF : MeasurableSet F) (hF' : MeasurableSet F')
    (hFF : ∀ g : retainedWords d (Compact.neighbourhood A q) (min d.cap d'.cap),
      g.val ∈ F ↔ (e.words g).val ∈ F')
    (x : Compact.neighbourhood A l) (hx : x.val ∈ Compact.neighbourhood A t)
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (hag : p.agree r r') {ε : ℝ}
    (hε : d.b * (C * d.b ^ P * (2 * s + 1 : ℕ) ^ 2 * Real.exp (-α * h)) ≤ ε) :
    let G := F ∪ outside d x.val s (min d.cap d'.cap)
    let G' := F' ∪ outside d' (m.equiv x).val s (min d.cap d'.cap)
    prob d G r x.val ≤ Real.exp ε ^ 2 * prob d' G' r' (m.equiv x).val ∧
      prob d' G' r' (m.equiv x).val ≤ Real.exp ε ^ 2 * prob d G r x.val := by
  intro G G'
  have hC : 0 ≤ C := le_trans zero_le_one H.props.positive.1
  have hb : 0 ≤ d.b := le_trans zero_le_one H.props.positive.2.1
  have hx' : (m.equiv x).val ∈ Compact.neighbourhood A' t :=
    (match_nbhd_iff m (by have := Ra.step; omega) x).mp hx
  have hnear : ∀ {T : ℕ} [NeZero T] (U : Finset (Site T T)) (z : Site T T),
      z ∈ Compact.neighbourhood U t → Compact.neighbourhood {z} s ⊆
        Compact.neighbourhood U (t + s) := by
    intro T _ U z hz y hy
    obtain ⟨w, hw, hd⟩ := mem_nbhd.mp hy
    rw [Finset.mem_singleton.mp hw] at hd
    exact nbhd_of_dist hz hd
  have hfar : ∀ {T : ℕ} [NeZero T] (U : Finset (Site T T)) (z : Site T T),
      z ∈ Compact.neighbourhood U t →
      Compact.neighbourhood (Compact.neighbourhood {z} s) h ⊆ Compact.neighbourhood U l := by
    intro T _ U z hz y hy
    obtain ⟨w, hw, hd⟩ := mem_nbhd.mp hy
    exact nbhd_mono Ra.step (nbhd_of_dist (hnear U z hz hw) hd)
  have hsite : ∀ g : retainedWords d (Compact.neighbourhood A q) (min d.cap d'.cap),
      g.val.sites ⊆ Compact.neighbourhood {x.val} s ↔
        (e.words g).val.sites ⊆ Compact.neighbourhood {(m.equiv x).val} s := by
    intro g
    have hdist : ∀ y : Compact.neighbourhood A l,
        y.val ∈ Compact.neighbourhood {x.val} s ↔
          (m.equiv y).val ∈ Compact.neighbourhood {(m.equiv x).val} s := by
      intro y
      simp only [mem_nbhd, Finset.mem_singleton, exists_eq_left]
      exact match_dist_iff m (by have := Ra.step; omega) x y hx
    constructor
    · intro hg y' hy'
      have hyl : y' ∈ Compact.neighbourhood A' l :=
        nbhd_mono Ra.outer ((e.words g).property.2.1 hy')
      let y := m.equiv.symm ⟨y', hyl⟩
      have he : (m.equiv y).val = y' := by simp [y]
      have h1 := (hdist y).mp (hg ((e.sites g y).mpr (by rw [he]; exact hy')))
      rwa [he] at h1
    · intro hg y hy
      let z : Compact.neighbourhood A l := ⟨y, nbhd_mono Ra.outer (g.property.2.1 hy)⟩
      exact (hdist z).mpr (hg ((e.sites g z).mp hy))
  have hGG : ∀ g : retainedWords d (Compact.neighbourhood A q) (min d.cap d'.cap),
      g.val ∈ G ↔ (e.words g).val ∈ G' := by
    intro g
    refine or_congr (hFF g) (or_congr (not_congr (hsite g)) ?_)
    rw [e.count g]
  have hsupp := weight_supported (F := F) (x := x.val) (s := s) H.props Ra.cap
    (B := Compact.neighbourhood A q) ((hnear A _ hx).trans (nbhd_mono Ra.inside)) r
  have hsupp' := weight_supported (F := F') (x := (m.equiv x).val) (s := s) H.props' Ra.cap'
    (B := Compact.neighbourhood A' q) ((hnear A' _ hx').trans (nbhd_mono Ra.inside)) r'
  refine prob_compare e H.rare.facts H.rare'.facts
    (hF.union (measurableSet_outside _ _ _)) (hF'.union (measurableSet_outside _ _ _))
    hr hr' x.val (m.equiv x).val hsupp hsupp' (Real.exp_pos ε).le fun γ => ?_
  have hact := active_retained e hr hr' hag γ hGG
  have hcov : Cov d x.val γ.val ↔ Cov d' (m.equiv x).val (e.collections γ).val := by
    constructor
    · rintro ⟨g, hg, hxg⟩
      let gr : retainedWords d (Compact.neighbourhood A q) (min d.cap d'.cap) :=
        ⟨g, γ.property.2 g hg⟩
      exact ⟨_, (e.members γ gr).mp hg, (e.sites gr x).mp hxg⟩
    · rintro ⟨g, hg, hxg⟩
      have he : (e.words (e.words.symm ⟨g, (e.collections γ).property.2 g hg⟩)).val = g := by
        rw [MeasurableEquiv.apply_symm_apply]
      refine ⟨_, (e.members γ (e.words.symm ⟨g, (e.collections γ).property.2 g hg⟩)).mpr
        (by rw [he]; exact hg), ?_⟩
      exact (e.sites _ x).mpr (by rw [he]; exact hxg)
  suffices hw : d.weight G r γ.val ≤ Real.exp ε * d'.weight G' r' (e.collections γ).val ∧
      d'.weight G' r' (e.collections γ).val ≤ Real.exp ε * d.weight G r γ.val from
    ⟨hw.1, hw.2, hcov⟩
  by_cases ha : d.active G r γ.val
  swap
  · have ha' : ¬d'.active G' r' (e.collections γ).val := fun h => ha (hact.1.mpr h)
    have h0 : d.weight G r γ.val = 0 := ite_eq_right ha
    have h0' : d'.weight G' r' (e.collections γ).val = 0 := ite_eq_right ha'
    rw [h0, h0', mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have ha' := hact.1.mp ha
  have hsites : ∀ g ∈ memberList γ.val, g.sites ⊆ Compact.neighbourhood {x.val} s := by
    intro g hg
    by_contra hc
    exact (ha.2.2 g hg).1 (Or.inr (Or.inl hc))
  have hsites' : ∀ g ∈ memberList (e.collections γ).val,
      g.sites ⊆ Compact.neighbourhood {(m.equiv x).val} s := by
    intro g hg
    by_contra hc
    exact (ha'.2.2 g hg).1 (Or.inr (Or.inl hc))
  have hexp := exponent_retained e H.energy H.strength hb hC H.props.locality
    H.props'.locality H.inverse H.inverse' hr hr' hag γ ha ha' h Ra.large hsites hsites'
    (hfar A _ hx) (hfar A' _ hx')
  have hcard : ((Compact.neighbourhood {x.val} s).card : ℝ) ≤ (2 * s + 1 : ℕ) ^ 2 := by
    have := card_nbhd_le {x.val} s
    rw [Finset.card_singleton, one_mul] at this
    exact_mod_cast this
  have hbound : |d.exponent r γ.val - d'.exponent r' (e.collections γ).val| ≤ ε := by
    refine hexp.trans (le_trans ?_ hε)
    refine mul_le_mul_of_nonneg_left ?_ hb
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (mul_nonneg hC (pow_nonneg hb _))) (Real.exp_pos _).le
  set W := ((memberList γ.val).map fun g => d.localWeight g r).prod with hW
  have hW0 : 0 ≤ W := by
    refine List.prod_nonneg fun a ha0 => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha0
    exact (ha.2.2 g hg).2.le
  have hw : d.weight G r γ.val = Real.exp (d.exponent r γ.val) * W := ite_eq_left ha
  have hw' : d'.weight G' r' (e.collections γ).val =
      Real.exp (d'.exponent r' (e.collections γ).val) * W := by
    rw [hact.2]
    exact ite_eq_left ha'
  rw [hw, hw', ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have h1 := abs_le.mp hbound
  constructor <;>
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [h1.1, h1.2])) hW0

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The terms of the logarithm at corresponding sites. -/
theorem logStep_matched (H : Matched d d' p C P c₀ cPath α sStar K c κ)
    (Ra : Radii d d' l t s h q sStar)
    (e : RetainedMatch d d' p (Compact.neighbourhood A q) (Compact.neighbourhood A' q))
    {F : Set d.Word} {F' : Set d'.Word} (hF : MeasurableSet F) (hF' : MeasurableSet F')
    (hFF : ∀ g : retainedWords d (Compact.neighbourhood A q) (min d.cap d'.cap),
      g.val ∈ F ↔ (e.words g).val ∈ F')
    (x : Compact.neighbourhood A l) (hx : x.val ∈ Compact.neighbourhood A t)
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (hag : p.agree r r') {ε : ℝ}
    (hε : d.b * (C * d.b ^ P * (2 * s + 1 : ℕ) ^ 2 * Real.exp (-α * h)) ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    |logStep d F r x.val - logStep d' F' r' (m.equiv x).val| ≤
      4 * (K * Real.exp (-c * d.b)) * (Real.exp (-κ * s) + 2 * ε) := by
  set G := F ∪ outside d x.val s (min d.cap d'.cap) with hG
  set G' := F' ∪ outside d' (m.equiv x).val s (min d.cap d'.cap) with hG'
  have hGm : MeasurableSet G := hF.union (measurableSet_outside _ _ _)
  have hGm' : MeasurableSet G' := hF'.union (measurableSet_outside _ _ _)
  obtain ⟨h1, h2⟩ := prob_restricted H Ra e hF hF' hFF x hx hr hr' hag hε
  rw [← hG, ← hG'] at h1 h2
  have hq := H.rare.decay.prob_le H.rare.facts hGm hr x.val
  have hq' := H.rare'.decay.prob_le H.rare'.facts hGm' hr' (m.equiv x).val
  rw [H.strength] at hq'
  have hres : |prob d F r x.val - prob d G r x.val| ≤
      K * Real.exp (-c * d.b - κ * s) :=
    H.rare.decay.restrict F _ hF (measurableSet_outside _ _ _) r hr x.val s
      fun g hg => hg.imp id fun h => by exact_mod_cast h.1
  have hres' : |prob d' F' r' (m.equiv x).val - prob d' G' r' (m.equiv x).val| ≤
      K * Real.exp (-c * d'.b - κ * s) :=
    H.rare'.decay.restrict F' _ hF' (measurableSet_outside _ _ _) r' hr' (m.equiv x).val s
      fun g hg => hg.imp id fun h => by exact_mod_cast h.1
  rw [H.strength] at hres'
  set Q := K * Real.exp (-c * d.b) with hQ
  have hsplit : K * Real.exp (-c * d.b - κ * s) = Q * Real.exp (-κ * s) := by
    rw [hQ, mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hsplit] at hres hres'
  have hexp : Real.exp ε ^ 2 - 1 ≤ 4 * ε := by
    have h3 : |Real.exp (2 * ε) - 1| ≤ 2 * |2 * ε| :=
      Real.abs_exp_sub_one_le (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * ε)] at h3
    have h4 : Real.exp ε ^ 2 = Real.exp (2 * ε) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [h4]
    linarith [(le_abs_self (Real.exp (2 * ε) - 1)).trans h3]
  have hmid : |prob d G r x.val - prob d' G' r' (m.equiv x).val| ≤ 4 * ε * Q := by
    have h0 := prob_nonneg (d := d) G r x.val
    have h0' := prob_nonneg (d := d') G' r' (m.equiv x).val
    have h1e : (0 : ℝ) ≤ Real.exp ε ^ 2 - 1 := by
      have := Real.one_le_exp hε0
      nlinarith
    have k1 := mul_le_mul hexp hq' h0' (by linarith : (0 : ℝ) ≤ 4 * ε)
    have k2 := mul_le_mul hexp hq h0 (by linarith : (0 : ℝ) ≤ 4 * ε)
    rw [abs_le]
    constructor <;> nlinarith
  have hp : |prob d F r x.val - prob d' F' r' (m.equiv x).val| ≤
      2 * (Q * Real.exp (-κ * s)) + 4 * ε * Q := by
    have h3 := abs_sub_le (prob d F r x.val) (prob d G r x.val)
      (prob d' F' r' (m.equiv x).val)
    have h4 := abs_sub_le (prob d G r x.val) (prob d' G' r' (m.equiv x).val)
      (prob d' F' r' (m.equiv x).val)
    rw [abs_sub_comm (prob d' G' r' _)] at h4
    linarith
  rw [H.rare.logStep_eq hF hr, H.rare'.logStep_eq hF' hr']
  refine (abs_log_one_sub_le (H.rare.prob_le_half hF hr _)
    (H.rare'.prob_le_half hF' hr' _)).trans ?_
  linarith

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The sum of the matched terms. -/
theorem logSum_matched (H : Matched d d' p C P c₀ cPath α sStar K c κ)
    (Ra : Radii d d' l t s h q sStar)
    (e : RetainedMatch d d' p (Compact.neighbourhood A q) (Compact.neighbourhood A' q))
    {r₀ r₁ : State X Y n} {r₀' r₁' : State X' Y' n} (hr₀ : r₀ ∈ d.chart)
    (hr₁ : r₁ ∈ d.chart) (hr₀' : r₀' ∈ d'.chart) (hr₁' : r₁' ∈ d'.chart)
    (h₀ : p.agree r₀ r₀') (h₁ : p.agree r₁ r₁') {ε : ℝ}
    (hε : d.b * (C * d.b ^ P * (2 * s + 1 : ℕ) ^ 2 * Real.exp (-α * h)) ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (L : List (Site R R))
    (hL : ∀ x ∈ L, x ∈ Compact.neighbourhood A t)
    (F : Set d.Word) (F' : Set d'.Word) (hF : MeasurableSet F) (hF' : MeasurableSet F')
    (hFF : ∀ g : retainedWords d (Compact.neighbourhood A q) (min d.cap d'.cap),
      g.val ∈ F ↔ (e.words g).val ∈ F') :
    |(logSum d r₁ F L - logSum d r₀ F L) -
      (logSum d' r₁' F' (L.map (siteMap m)) - logSum d' r₀' F' (L.map (siteMap m)))| ≤
      L.length * (8 * (K * Real.exp (-c * d.b)) * (Real.exp (-κ * s) + 2 * ε)) := by
  induction L generalizing F F' with
  | nil => simp [logSum]
  | cons x L ih =>
    have htl : t ≤ l := by have := Ra.step; omega
    have hx := hL x List.mem_cons_self
    let xl : Compact.neighbourhood A l := ⟨x, nbhd_mono htl hx⟩
    have hxm : siteMap m x = (m.equiv xl).val := siteMap_coe m xl
    have hs1 := logStep_matched H Ra e hF hF' hFF xl hx hr₁ hr₁' h₁ hε hε0 hε1
    have hs0 := logStep_matched H Ra e hF hF' hFF xl hx hr₀ hr₀' h₀ hε hε0 hε1
    have hnext : ∀ g : retainedWords d (Compact.neighbourhood A q) (min d.cap d'.cap),
        g.val ∈ F ∪ hit d x ↔ (e.words g).val ∈ F' ∪ hit d' (siteMap m x) := by
      intro g
      refine or_congr (hFF g) ?_
      rw [hxm]
      exact e.sites g xl
    have hrec := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (F ∪ hit d x)
      (F' ∪ hit d' (siteMap m x)) (hF.union (measurableSet_hit d x))
      (hF'.union (measurableSet_hit d' _)) hnext
    rw [← hxm] at hs0 hs1
    change |((logStep d F r₁ x + logSum d r₁ (F ∪ hit d x) L) -
        (logStep d F r₀ x + logSum d r₀ (F ∪ hit d x) L)) -
      ((logStep d' F' r₁' (siteMap m x) +
          logSum d' r₁' (F' ∪ hit d' (siteMap m x)) (L.map (siteMap m))) -
        (logStep d' F' r₀' (siteMap m x) +
          logSum d' r₀' (F' ∪ hit d' (siteMap m x)) (L.map (siteMap m))))| ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [abs_le] at hs0 hs1 hrec ⊢
    change -_ ≤ _ ∧ _ ≤ _ at hs0 hs1
    constructor <;> linarith [hs0.1, hs0.2, hs1.1, hs1.2, hrec.1, hrec.2]

end

end SigmaModel.HistoryMatchedIncrement
