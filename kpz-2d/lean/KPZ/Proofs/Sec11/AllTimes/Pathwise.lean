module

public import KPZ.Statements.Sec11.LimitSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Compactness of maximizing positions in the extension from rational to real times
in the proof of Theorem 11.1(i). -/

noncomputable section

open Set Filter
open scoped Topology

namespace KPZ.AllTimesProof

private theorem eventually_lt_of_continuous {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {x : X} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  (isOpen_lt hf hg).mem_nhds h

private theorem upper_of_dense {X : Type*} [TopologicalSpace X] {D : Set X}
    (hd : Dense D) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p ∈ D, f p ≤ g p) (p : X) : f p ≤ g p :=
  closure_minimal h (isClosed_le hf hg) (hd p)

private theorem attained_of_dense {X : Type*} [TopologicalSpace X] {D : Set X}
    (hd : Dense D) {f : X → Plane → ℝ} {g : X → ℝ}
    (hf : Continuous (fun p : X × Plane => f p.1 p.2)) (hg : Continuous g)
    (h : ∀ p ∈ D, IsAttainedMax (f p) (g p)) (p₀ : X)
    (hball : ∃ K : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ z, f p z = g p → ‖z‖ ≤ K) :
    IsAttainedMax (f p₀) (g p₀) := by
  refine ⟨fun z => upper_of_dense hd (hf.comp (continuous_id.prodMk continuous_const))
    hg (fun p hp => (h p hp).1 z) p₀, ?_⟩
  obtain ⟨K, hK⟩ := hball
  let Ball := Metric.closedBall (0 : Plane) K
  let : CompactSpace Ball := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A : Set (X × Ball) := {p | f p.1 p.2 = g p.1}
  have hA : IsClosed A :=
    isClosed_eq (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (hg.comp continuous_fst)
  have hc : p₀ ∈ closure (Prod.fst '' A) := by
    apply mem_closure_iff_nhds.2
    intro N hN
    obtain ⟨p, hp⟩ := mem_closure_iff_nhds.1 (hd p₀) _ (inter_mem hN hK)
    obtain ⟨z, hz⟩ := (h p hp.2).2
    have hzb : z ∈ Ball := by
      change z ∈ Metric.closedBall (0 : Plane) K
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hp.1.2 z hz
    exact ⟨p, hp.1.1, ⟨(p, ⟨z, hzb⟩), hz, rfl⟩⟩
  obtain ⟨⟨p,z⟩, hz, hp⟩ :=
    closure_minimal subset_rfl (isClosedMap_fst_of_compactSpace A hA) hc
  change p = p₀ at hp
  subst p
  exact ⟨z, hz⟩

private theorem norm_le_of_quadratic {D A B : ℝ} (hD : 0 < D) (hA : 0 ≤ A)
    {w z : Plane} (h : ‖z - w‖ ^ 2 / D ≤ A + B * ‖z‖) :
    ‖z‖ ≤ max (2 * ‖w‖) (max 1 (4 * D * (A + B))) := by
  by_contra! hz
  have hw : 2 * ‖w‖ < ‖z‖ := (le_max_left _ _).trans_lt hz
  have h1 : 1 < ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hz
  have hR : 4 * D * (A + B) < ‖z‖ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz
  have hnorm : ‖z‖ / 2 ≤ ‖z - w‖ := by
    have hh := norm_add_le (z - w) w
    rw [sub_add_cancel] at hh
    linarith only [hw, hh]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖z‖ / 2) hnorm 2
  have hcost : ‖z‖ ^ 2 / (4 * D) ≤ ‖z - w‖ ^ 2 / D := by
    rw [show ‖z‖ ^ 2 / (4 * D) = (‖z‖ / 2) ^ 2 / D by ring]
    exact div_le_div_of_nonneg_right hsq hD.le
  have hcoef : A + B < ‖z‖ / (4 * D) :=
    (lt_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hR)
  have hmul := mul_lt_mul_of_pos_right hcoef (zero_lt_one.trans h1)
  have hlin := mul_nonneg hA (sub_nonneg.mpr h1.le)
  rw [show ‖z‖ / (4 * D) * ‖z‖ = ‖z‖ ^ 2 / (4 * D) by ring] at hmul
  linarith only [h, hcost, hmul, hlin]

private theorem value_upper (L : Landscape) {R U s t : ℝ}
    (hst : s < t) (hs : -R ≤ s) (ht : t ≤ R) (x y : Plane)
    (hg : |landscapeGain L s t hst x y| ≤ U * (1 + ‖x‖ + ‖y‖)) :
    landscapeValue L s t hst x y ≤ U * (1 + ‖x‖ + ‖y‖) - ‖x - y‖ ^ 2 / (4 * R) := by
  have hcost := div_le_div_of_nonneg_left (sq_nonneg ‖x - y‖)
    (show 0 < 2 * (t - s) by linarith) (show 2 * (t - s) ≤ 4 * R by linarith)
  have hgain := (le_abs_self _).trans hg
  unfold landscapeGain at hgain
  linarith only [hcost, hgain]

private abbrev Triple := {p : ℝ × ℝ × ℝ // p.1 < p.2.1 ∧ p.2.1 < p.2.2}
private abbrev start (p : Triple) := p.1.1
private abbrev middle (p : Triple) := p.1.2.1
private abbrev finish (p : Triple) := p.1.2.2

private def rationalTriples : Set Triple :=
  {p | ∃ (a b c : ℚ), start p = a ∧ middle p = b ∧ finish p = c}

private theorem dense_rationalTriples : Dense rationalTriples := by
  let castTime := fun a : ℚ => (a : ℝ)
  let R := range (Prod.map castTime (Prod.map castTime castTime))
  have hd : Dense R := Rat.denseRange_cast.prodMap (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 < p.2.2} :=
    (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  apply (hd.preimage hopen.isOpenEmbedding_subtypeVal.isOpenMap).mono
  rintro p ⟨⟨a,b,c⟩, h⟩
  exact ⟨a,b,c, congrArg Prod.fst h.symm, congrArg (Prod.fst ∘ Prod.snd) h.symm,
    congrArg (Prod.snd ∘ Prod.snd) h.symm⟩

private def rationalPairs : Set OrderedTimes := {p | ∃ (a b : ℚ), p.1.1 = a ∧ p.1.2 = b}

private theorem dense_rationalPairs : Dense rationalPairs := by
  let castTime := fun a : ℚ => (a : ℝ)
  let R := range (Prod.map castTime castTime)
  have hd : Dense R := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  apply (hd.preimage (isOpen_lt continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.isOpenMap).mono
  rintro p ⟨⟨a,b⟩, h⟩
  exact ⟨a,b, congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

private theorem window_choice (a b : ℝ) : ∃ R : ℕ, (0 : ℝ) < R ∧ -(R : ℝ) < a ∧ b < R := by
  obtain ⟨R, hR⟩ := exists_nat_gt (max (max (-a) b) 0)
  exact ⟨R, (le_max_right _ _).trans_lt hR,
    neg_lt.mpr ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hR)),
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hR)⟩

public theorem extend_max_identities (L : Landscape) (h : LimitHeight)
    (hwindow : ∀ R : ℕ, ∃ U : ℝ, 0 ≤ U ∧ ∀ (s t : ℝ) (hst : s < t),
      -(R : ℝ) ≤ s → t ≤ R → ∀ x y, |landscapeGain L s t hst x y| ≤ U * (1 + ‖x‖ + ‖y‖))
    (hcompose : ∀ (a b c : ℚ) (hab : (a : ℝ) < b) (hbc : (b : ℝ) < c),
      HasMaxCompositionAt L a b c hab hbc)
    (hupdate : ∀ (a b : ℚ) (hab : (a : ℝ) < b), HasHeightUpdateAt L h a b hab)
    (hheight : ∀ a : ℚ, ∃ H : ℝ, 0 ≤ H ∧ ∀ z : Plane, h (a, z) ≤ H * (1 + ‖z‖)) :
    (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut) ∧
      ∀ (s t : ℝ) (hst : s < t), HasHeightUpdateAt L h s t hst := by
  constructor
  · intro a b c hab hbc x y
    let p₀ : Triple := ⟨(a,b,c),hab,hbc⟩
    let f (p : Triple) (z : Plane) :=
      landscapeValue L (start p) (middle p) p.2.1 x z +
        landscapeValue L (middle p) (finish p) p.2.2 z y
    let g (p : Triple) := landscapeValue L (start p) (finish p) (p.2.1.trans p.2.2) x y
    have hf : Continuous (fun p : Triple × Plane => f p.1 p.2) := by
      unfold f landscapeValue
      fun_prop
    have hg : Continuous g := by
      unfold g landscapeValue
      fun_prop
    have hrat (p : Triple) (hp : p ∈ rationalTriples) : IsAttainedMax (f p) (g p) := by
      obtain ⟨a',b',c',ha,hb,hc⟩ := hp
      obtain ⟨⟨s',u',t'⟩, hsu, hut⟩ := p
      dsimp only [start, middle, finish] at ha hb hc
      subst s' u' t'
      exact hcompose a' b' c' hsu hut x y
    apply attained_of_dense dense_rationalTriples hf hg hrat p₀
    obtain ⟨R, hR, ha, hc⟩ := window_choice a c
    obtain ⟨U, hU, hgain⟩ := hwindow R
    let M := |g p₀| + 1
    let A := U * (2 + ‖x‖ + ‖y‖) + M
    refine ⟨max (2 * ‖x‖) (max 1 (4 * (4 * R) * (A + 2 * U))), ?_⟩
    filter_upwards [(eventually_lt_of_continuous continuous_const (show Continuous start by fun_prop) ha),
      (eventually_lt_of_continuous (show Continuous finish by fun_prop) continuous_const hc),
      (eventually_lt_of_continuous continuous_const hg (show -M < g p₀ by dsimp [M]; linarith [neg_le_abs (g p₀)]))]
      with p hs ht hm z hz
    apply norm_le_of_quadratic (by positivity : 0 < 4 * (R : ℝ)) (by dsimp [A, M]; positivity)
    have hfirst := value_upper L p.2.1 hs.le (p.2.2.le.trans ht.le) x z
      (hgain _ _ p.2.1 hs.le (p.2.2.le.trans ht.le) x z)
    have hsecond := value_upper L p.2.2 (hs.le.trans p.2.1.le) ht.le z y
      (hgain _ _ p.2.2 (hs.le.trans p.2.1.le) ht.le z y)
    have hn : 0 ≤ ‖z - y‖ ^ 2 / (4 * (R : ℝ)) := by positivity
    rw [norm_sub_rev] at hfirst
    dsimp only [A]
    dsimp only [f] at hz
    linarith only [hfirst, hsecond, hn, hz, hm]
  · have upper (p : OrderedTimes) (z y : Plane) :
        h (p.1.1, z) + landscapeValue L p.1.1 p.1.2 p.2 z y ≤ h (p.1.2, y) := by
      refine upper_of_dense dense_rationalPairs
        (f := fun q => h (q.1.1, z) + landscapeValue L q.1.1 q.1.2 q.2 z y)
        (g := fun q => h (q.1.2, y)) (by unfold landscapeValue; fun_prop) (by fun_prop) ?_ p
      rintro ⟨⟨s,t⟩, hst⟩ ⟨a,b,ha,hb⟩
      dsimp at ha hb
      subst s t
      exact (hupdate a b hst y).1 z
    intro s t hst y
    let p₀ : OrderedTimes := ⟨(s,t),hst⟩
    let f (p : OrderedTimes) (z : Plane) :=
      h (p.1.1, z) + landscapeValue L p.1.1 p.1.2 p.2 z y
    let g (p : OrderedTimes) := h (p.1.2, y)
    have hf : Continuous (fun p : OrderedTimes × Plane => f p.1 p.2) := by
      unfold f landscapeValue
      fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have hrat (p : OrderedTimes) (hp : p ∈ rationalPairs) : IsAttainedMax (f p) (g p) := by
      obtain ⟨a,b,ha,hb⟩ := hp
      obtain ⟨⟨s',t'⟩, hst'⟩ := p
      dsimp at ha hb
      subst s' t'
      exact hupdate a b hst' y
    apply attained_of_dense dense_rationalPairs hf hg hrat p₀
    obtain ⟨b, hsb, hbt⟩ := exists_rat_btwn hst
    obtain ⟨H, hH, hheightb⟩ := hheight b
    obtain ⟨R, hR, hs, ht⟩ := window_choice s t
    obtain ⟨U, hU, hgain⟩ := hwindow R
    let M := |g p₀| + 1
    let A := H + U * (2 + ‖y‖) + M
    refine ⟨max (2 * ‖y‖) (max 1 (4 * (4 * R) * (A + (H + 3 * U)))), ?_⟩
    have hstart : Continuous (fun p : OrderedTimes => p.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hfinish : Continuous (fun p : OrderedTimes => p.1.2) :=
      continuous_snd.comp continuous_subtype_val
    filter_upwards [eventually_lt_of_continuous continuous_const hstart hs, eventually_lt_of_continuous hstart continuous_const hsb,
      eventually_lt_of_continuous hfinish continuous_const ht,
      eventually_lt_of_continuous continuous_const hg (show -M < g p₀ by dsimp [M]; linarith [neg_le_abs (g p₀)])]
      with p hp hb hq hm z hz
    apply norm_le_of_quadratic (by positivity : 0 < 4 * (R : ℝ)) (by dsimp [A, M]; positivity)
    have hdiag := upper ⟨(p.1.1, b), hb⟩ z z
    have hgd := hgain _ _ hb hp.le (hbt.le.trans ht.le) z z
    simp only [landscapeGain, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, add_zero] at hgd
    have hdiag' := (neg_le_abs _).trans hgd
    have htall := value_upper L p.2 hp.le hq.le z y (hgain _ _ p.2 hp.le hq.le z y)
    specialize hheightb z
    dsimp only [f] at hz
    change h (p.1.1, z) + landscapeValue L p.1.1 b hb z z ≤ h (b, z) at hdiag
    dsimp only [A]
    linarith only [hz, hm, hheightb, hdiag, hdiag', htall]

end KPZ.AllTimesProof
