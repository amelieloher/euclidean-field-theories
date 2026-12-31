module

public import SigmaModel.Proofs.Del.FinalHistories.Undo
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Omission.Measurable
import SigmaModel.Proofs.Hist.Log.Tools

/-!
# The common history law of two states which agree off a disk (l.del.final, P2:L3858–3865)

`π_{r₀}` conditioned on no history meeting the enlarged disk has a density `h` against the
law of every state `r` agreeing with `r₀` off the disk: it is bounded and deleting a history
`g` changes it by at most `K e^{-α d_o(g)}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelFinalHistories

open Hist Compact HistoryLocalAgreement

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath α : ℝ} {P sStar : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Outside `meeting` no member of the collection meets the set. -/
theorem not_mem_meeting {A : Finset (Site R R)} {γ : d.Collection} :
    γ ∉ meeting d A ↔ ∀ g ∈ memberList γ, g ∉ meetingWords d A := by
  constructor
  · intro h g hg hgA
    obtain ⟨j, hj⟩ := (mem_memberList_iff d γ g).1 hg
    exact h ⟨j, by rw [hj]; exact hgA⟩
  · rintro h ⟨j, hj⟩
    rcases e : γ j with a | g
    · rw [e] at hj
      exact hj
    · rw [e] at hj
      exact h g ((mem_memberList_iff d γ g).2 ⟨j, e⟩) hj

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Forbidding the words meeting a set restricts the weight to the collections avoiding it. -/
theorem weight_meeting (A : Finset (Site R R)) (r : State X Y n) :
    d.weight (meetingWords d A) r = (meeting d A)ᶜ.indicator (d.weight ∅ r) := by
  classical
  funext γ
  by_cases h : γ ∈ meeting d A
  · rw [Set.indicator_of_notMem (by simpa using h)]
    unfold StepData.weight
    refine ite_eq_right fun ha => ?_
    exact (not_mem_meeting.2 fun g hg => (ha.2.2 g hg).1) h
  · rw [Set.indicator_of_mem (show γ ∈ (meeting d A)ᶜ from h)]
    have hn := not_mem_meeting.1 h
    have hiff : d.active (meetingWords d A) r γ ↔ d.active ∅ r γ := by
      unfold StepData.active
      refine and_congr_right' (and_congr_right' (forall₂_congr fun g hg => ?_))
      simp [hn g hg]
    unfold StepData.weight
    simp only [hiff]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Active collections stay active after deleting a history. -/
theorem active_erase {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    (h : d.active E r γ) (j : J) : d.active E r (Collection.erase γ j) := by
  have hsome : ∀ k g, Collection.erase γ j k = Sum.inr g → γ k = Sum.inr g := by
    intro k g hk
    unfold Collection.erase at hk
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self] at hk
      cases hk
    · rwa [Function.update_of_ne hkj] at hk
  refine ⟨h.1, ⟨fun k g hk => h.2.1.1 k g (hsome k g hk), fun k l g g' hkl hk hl =>
    h.2.1.2 k l g g' hkl (hsome k g hk) (hsome l g' hl)⟩, fun g hg => ?_⟩
  obtain ⟨k, hk⟩ := (mem_memberList_iff d _ g).1 hg
  exact h.2.2 g ((mem_memberList_iff d _ g).2 ⟨k, hsome k g hk⟩)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem valid_of_member {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hg : g ∈ memberList γ) : g.IsHistory d.cap := by
  obtain ⟨j, hj⟩ := (mem_memberList_iff d γ g).1 hg
  exact (hγ.1 j g hj).1

/-- The change of the energy increment of the collection between the two states. -/
@[expose] def increment (d : StepData X Y (Site R R) J n) (r₀ r : State X Y n)
    (γ : d.Collection) : ℝ :=
  (d.energy (Collection.undo γ r) - d.energy r) -
    (d.energy (Collection.undo γ r₀) - d.energy r₀)

/-- Two states of the domain which agree off the disk of radius `k` about `o`. -/
structure Pair (d : StepData X Y (Site R R) J n) (o : Site R R) (k : ℕ)
    (r₀ r : State X Y n) : Prop where
  first : r₀ ∈ d.chart
  second : r ∈ d.chart
  agree : d.Agree (Finset.univ \ Compact.neighbourhood {o} k) r₀ r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
private theorem far_of_notMem {o : Site R R} {ρ : ℕ} {g : d.Word}
    (hg : g ∉ meetingWords d (Compact.neighbourhood {o} ρ)) :
    ∀ y ∈ g.sites, ρ < siteDist y o := by
  intro y hy
  by_contra h
  exact hg ⟨y, Finset.mem_inter.2 ⟨hy, Finset.mem_filter.2
    ⟨Finset.mem_univ _, o, Finset.mem_singleton_self _, not_lt.1 h⟩⟩⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
/-- Sites further than `k + s` from `o` avoid the `s`-neighbourhood of the disk. -/
private theorem sites_subset_compl {o : Site R R} {k s : ℕ} {g : d.Word}
    (hg : ∀ y ∈ g.sites, k + s < siteDist y o) :
    g.sites ⊆ Finset.univ \ Compact.neighbourhood (Compact.neighbourhood {o} k) s := by
  intro y hy
  refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
  obtain ⟨z, hz, h1⟩ := (Finset.mem_filter.1 h).2
  obtain ⟨w, hw, h2⟩ := (Finset.mem_filter.1 hz).2
  rw [Finset.mem_singleton] at hw
  rw [hw] at h2
  have h3 := CompactLocalCentres.siteDist_triangle y z o
  have h4 := hg y hy
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem agree_of_subset {A B : Finset (Site R R)} (h : A ⊆ B) {r r' : State X Y n}
    (hB : d.Agree B r r') : d.Agree A r r' :=
  fun z hz => hB z (h hz)

omit [DecidableEq X] [DecidableEq Y] in
private theorem weight_eq {o : Site R R} {k ρ : ℕ} {r₀ r : State X Y n}
    (hd : RuleProperties d C P c₀ cPath) (p : Pair d o k r₀ r) (hkρ : k ≤ ρ) {γ : d.Collection}
    (hγ : γ ∉ meeting d (Compact.neighbourhood {o} ρ)) :
    d.weight ∅ r γ = d.weight ∅ r₀ γ * Real.exp (-(d.b * increment d r₀ r γ)) := by
  classical
  have hn := not_mem_meeting.1 hγ
  have hloc (hv : Collection.Valid d.cap γ) (g : d.Word) (hg : g ∈ memberList γ) :
      d.localWeight g r₀ = d.localWeight g r := by
    refine localWeight_eq_of_agree hd g (valid_of_member hv hg)
      (agree_of_subset (fun y hy => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩) p.agree)
    obtain ⟨w, hw, h1⟩ := (Finset.mem_filter.1 h).2
    rw [Finset.mem_singleton] at hw
    rw [hw] at h1
    have := far_of_notMem (hn g hg) y hy
    omega
  have hiff : d.active ∅ r γ ↔ d.active ∅ r₀ γ := by
    simp only [StepData.active, p.first, p.second, true_and]
    refine and_congr_right fun hv => forall₂_congr fun g hg => ?_
    rw [hloc hv g hg]
  unfold StepData.weight
  by_cases ha : d.active ∅ r₀ γ
  · rw [ite_eq_left (hiff.2 ha), ite_eq_left ha]
    have hl : (memberList γ).map (fun g => d.localWeight g r) =
        (memberList γ).map (fun g => d.localWeight g r₀) :=
      List.map_congr_left fun g hg => (hloc ha.2.1 g hg).symm
    have he : Real.exp (d.exponent r γ) =
        Real.exp (d.exponent r₀ γ) * Real.exp (-(d.b * increment d r₀ r γ)) := by
      rw [← Real.exp_add]
      congr 1
      unfold StepData.exponent increment
      ring
    rw [hl, he]
    ring
  · rw [ite_eq_right (fun h => ha (hiff.1 h)), ite_eq_right ha, zero_mul]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The reconstructions of an active collection stay in the domain. -/
private theorem undo_mem (hundo : ∀ r ∈ d.chart, ∀ γ : d.Collection,
      Collection.Valid d.cap γ → (∀ g ∈ memberList γ, r ∈ d.closedSupport g) →
      Collection.undo γ r ∈ d.chart)
    {r : State X Y n} {γ : d.Collection} (ha : d.active ∅ r γ) :
    Collection.undo γ r ∈ d.chart :=
  hundo r ha.1 γ ha.2.1 fun g hg => subset_closure (show 0 < d.localWeight g r from
    (ha.2.2 g hg).2)

omit [DecidableEq X] [DecidableEq Y] in
private theorem undo_near {o : Site R R} {k s : ℕ} (hd : RuleProperties d C P c₀ cPath)
    {γ : d.Collection} (hv : Collection.Valid d.cap γ)
    (hfar : ∀ g ∈ memberList γ, ∀ y ∈ g.sites, k + s < siteDist y o) (r : State X Y n) :
    d.Agree (Compact.neighbourhood (Compact.neighbourhood {o} k) s) r
      (Collection.undo γ r) := by
  have h := undo_fixed hd (r := r) (B := Finset.univ \
    Compact.neighbourhood (Compact.neighbourhood {o} k) s) γ
    (fun g hg => ⟨(valid_of_member hv hg).1, sites_subset_compl (hfar g hg)⟩)
  rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at h

/-- The increment of an active collection which stays away from the disk. -/
private theorem increment_le {o : Site R R} {k : ℕ} {r₀ r : State X Y n}
    (hd : RuleProperties d C P c₀ cPath) (hi : Incoming d C P α sStar)
    (hundo : ∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ d.chart)
    (p : Pair d o k r₀ r) (hα : 0 ≤ α) {γ : d.Collection} (ha₀ : d.active ∅ r₀ γ)
    (ha : d.active ∅ r γ)
    (hfar : ∀ g ∈ memberList γ, ∀ y ∈ g.sites, k + sStar < siteDist y o) :
    |increment d r₀ r γ| ≤ C * d.b ^ P * (Compact.neighbourhood {o} k).card := by
  have h := hi.increment (Compact.neighbourhood {o} k) sStar le_rfl r₀ p.first r p.second _
    (undo_mem hundo ha₀) _ (undo_mem hundo ha) p.agree (undo_agree hd γ p.agree)
    (undo_near hd ha₀.2.1 hfar r₀) (undo_near hd ha.2.1 hfar r)
  refine le_of_eq_of_le ?_ (h.trans (mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.2 ?_)))
  · rw [abs_sub_comm (d.energy r - d.energy r₀)]
    unfold increment
    congr 1
    ring
  · have := hd.positive.1
    have := hd.positive.2.1
    positivity
  · rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg hα (Nat.cast_nonneg _))

/-- Deleting a history far from the disk changes the increment exponentially little. -/
private theorem increment_erase_le {o : Site R R} {k s : ℕ} {r₀ r : State X Y n}
    (hd : RuleProperties d C P c₀ cPath) (hi : Incoming d C P α sStar)
    (hundo : ∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ d.chart)
    (p : Pair d o k r₀ r) (hs : sStar ≤ s) {γ : d.Collection} (ha₀ : d.active ∅ r₀ γ)
    (ha : d.active ∅ r γ) {j : J} {g : d.Word} (hj : γ j = Sum.inr g)
    (hfar : ∀ y ∈ g.sites, k + s < siteDist y o) :
    |increment d r₀ r γ - increment d r₀ r (Collection.erase γ j)| ≤
      C * d.b ^ P * (Compact.neighbourhood {o} k).card * Real.exp (-α * s) := by
  have hg : g.Valid := (ha.2.1.1 j g hj).1.1
  have hsub : Compact.neighbourhood (Compact.neighbourhood {o} k) s ⊆ Finset.univ \ g.sites := by
    intro x hx
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hxg => ?_⟩
    exact (Finset.mem_sdiff.1 (sites_subset_compl hfar hxg)).2 hx
  have e₀ := active_erase ha₀ j
  have e := active_erase ha j
  have h := hi.increment (Compact.neighbourhood {o} k) s hs _ (undo_mem hundo e₀) _
    (undo_mem hundo e) _ (undo_mem hundo ha₀) _ (undo_mem hundo ha)
    (undo_agree hd _ p.agree) (undo_agree hd γ p.agree)
    (agree_of_subset hsub (undo_erase_agree hd γ hj hg r₀))
    (agree_of_subset hsub (undo_erase_agree hd γ hj hg r))
  refine le_of_eq_of_le ?_ h
  rw [abs_sub_comm]
  unfold increment
  congr 1
  ring

private theorem abs_exp_sub_le {x y E : ℝ} (hx : x ≤ E) (hy : y ≤ E) :
    |Real.exp x - Real.exp y| ≤ Real.exp E * |x - y| := by
  have one (a b : ℝ) (hab : b ≤ a) (ha : a ≤ E) :
      Real.exp a - Real.exp b ≤ Real.exp E * (a - b) := by
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [h2]
    refine mul_le_mul (Real.exp_le_exp.2 ha) (by linarith) ?_ (Real.exp_pos _).le
    have := Real.exp_le_one_iff.2 (show b - a ≤ 0 by linarith)
    linarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact one x y h hx
  · rw [abs_sub_comm, abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact one y x h hy

/-- The law of the histories of `r₀` avoiding a set, and its density against the law of `r`.
P2:L3859–3865. -/
theorem common_density (hn : 3 ≤ n) (hR : 3 ≤ R) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath)
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) (hi : Incoming d C P α sStar)
    (hα : 0 ≤ α) {o : Site R R} {k : ℕ} {r₀ r : State X Y n} (p : Pair d o k r₀ r)
    {E₀ : ℝ} (hE₀ : d.b * (C * d.b ^ P * (Compact.neighbourhood {o} k).card) ≤ E₀)
    (hsmall₀ : (d.π ∅ r₀).real (meeting d (Compact.neighbourhood {o} (k + sStar + 1))) ≤ 1 / 2)
    (hsmall : (d.π ∅ r).real (meeting d (Compact.neighbourhood {o} (k + sStar + 1))) ≤ 1 / 2) :
    ∃ h : d.Collection → ℝ, Measurable h ∧
      (∀ γ, 0 ≤ h γ ∧ h γ ≤ 2 * Real.exp (2 * E₀)) ∧
      d.π (meetingWords d (Compact.neighbourhood {o} (k + sStar + 1))) r₀ =
        (d.π ∅ r).withDensity (fun γ => ENNReal.ofReal (h γ)) ∧
      ∀ γ j g, d.active ∅ r γ → γ j = Sum.inr g →
        |h γ - h (Collection.erase γ j)| ≤
          2 * Real.exp (2 * E₀) * Real.exp (α * (k + sStar + 1 : ℕ)) * (1 + E₀) *
            Real.exp (-α * setDistance {o} g.sites) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = k + sStar + 1 := ⟨_, rfl⟩
  rw [← hρ] at hsmall₀ hsmall ⊢
  obtain ⟨A', hA'⟩ : ∃ A', A' = Compact.neighbourhood {o} ρ := ⟨_, rfl⟩
  rw [← hA'] at hsmall₀ hsmall ⊢
  have hundo : ∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ d.chart :=
    fun r hr γ hv hc => ((HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcP R hR
      X Y J d hd hs).1 r hr γ hv hc).1
  have norm₀ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hd hs
    ∅ MeasurableSet.empty
  have normA := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hd hs
    (meetingWords d A') (measurableSet_meetingWords d A')
  have hNm : MeasurableSet (meeting d A') := measurableSet_meeting d A'
  obtain ⟨-, -, hwm, -, hwn, hdata⟩ := norm₀
  have hmeas (s : State X Y n) : Measurable (d.weight ∅ s) :=
    hwm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hint₀, hZ₀, hprob₀, -⟩ := hdata r₀ p.first
  obtain ⟨hint, hZ, hprob, -⟩ := hdata r p.second
  obtain ⟨-, hZA₀, -, -⟩ := normA.2.2.2.2.2 r₀ p.first
  obtain ⟨-, hZA, -, -⟩ := normA.2.2.2.2.2 r p.second
  set μ : Measure d.Collection := collectionReference d.cap with hμ
  have hZeq (s : State X Y n) : d.Z (meetingWords d A') s =
      ∫ γ in (meeting d A')ᶜ, d.weight ∅ s γ ∂μ := by
    change ∫ γ, d.weight (meetingWords d A') s γ ∂μ = _
    rw [weight_meeting, integral_indicator hNm.compl]
  have hlaw (s : State X Y n) (E : Set d.Word) :
      d.π E s = μ.withDensity fun γ => ENNReal.ofReal (d.weight E s γ / d.Z E s) := rfl
  -- at least half of the mass avoids the enlarged disk
  have hhalf (s : State X Y n) (hsD : s ∈ d.chart) (hZs : 1 ≤ d.Z ∅ s)
      (his : Integrable (d.weight ∅ s) μ) [IsProbabilityMeasure (d.π ∅ s)]
      (hsm : (d.π ∅ s).real (meeting d A') ≤ 1 / 2) :
      d.Z ∅ s ≤ 2 * d.Z (meetingWords d A') s := by
    have hZpos : 0 < d.Z ∅ s := one_pos.trans_le hZs
    have h1 : (d.π ∅ s).real (meeting d A')ᶜ = d.Z (meetingWords d A') s / d.Z ∅ s := by
      have h0 : 0 ≤ ∫ γ in (meeting d A')ᶜ, d.weight ∅ s γ / d.Z ∅ s ∂μ :=
        integral_nonneg fun γ => div_nonneg (hwn s hsD γ) hZpos.le
      rw [hZeq, ← integral_div, measureReal_def, hlaw, withDensity_apply _ hNm.compl,
        ← ofReal_integral_eq_lintegral_ofReal (his.div_const _).integrableOn
          (.of_forall fun γ => div_nonneg (hwn s hsD γ) hZpos.le), ENNReal.toReal_ofReal h0]
    have h2 : (d.π ∅ s).real (meeting d A')ᶜ = 1 - (d.π ∅ s).real (meeting d A') := by
      rw [measureReal_compl hNm, probReal_univ]
    have h3 : 1 / 2 ≤ d.Z (meetingWords d A') s / d.Z ∅ s := by
      rw [← h1, h2]
      linarith
    rw [le_div_iff₀ hZpos] at h3
    linarith
  have hhalf₀ := hhalf r₀ p.first hZ₀ hint₀ hsmall₀
  have hhalfr := hhalf r p.second hZ hint hsmall
  have hfar {γ : d.Collection} (hγ : γ ∉ meeting d A') (g : d.Word) (hg : g ∈ memberList γ) :
      ∀ y ∈ g.sites, ρ < siteDist y o :=
    far_of_notMem (hA' ▸ not_mem_meeting.1 hγ g hg)
  have hb0 : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
  have hE0 : 0 ≤ E₀ := by
    refine le_trans ?_ hE₀
    have := hd.positive.1
    positivity
  have hkρ : k ≤ ρ := by omega
  have hwe {γ : d.Collection} (hγ : γ ∉ meeting d A') :=
    weight_eq hd p hkρ (hA' ▸ hγ)
  have hactive {γ : d.Collection} (hγ : γ ∉ meeting d A') (ha : d.active ∅ r γ) :
      d.active ∅ r₀ γ := by
    by_contra h0
    have h1 : d.weight ∅ r₀ γ = 0 := by
      unfold StepData.weight
      exact ite_eq_right h0
    have h2 : 0 < d.weight ∅ r γ := by
      unfold StepData.weight
      rw [ite_eq_left ha]
      refine mul_pos (Real.exp_pos _) (List.prod_pos fun x hx => ?_)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact (ha.2.2 g hg).2
    rw [hwe hγ, h1, zero_mul] at h2
    exact lt_irrefl _ h2
  have hbinc {γ : d.Collection} (hγ : γ ∉ meeting d A') (ha : d.active ∅ r γ) :
      |d.b * increment d r₀ r γ| ≤ E₀ := by
    have h := increment_le hd hi hundo p hα (hactive hγ ha) ha
      (fun g hg y hy => lt_of_le_of_lt (by omega) (hfar hγ g hg y hy))
    rw [abs_mul, abs_of_nonneg hb0]
    exact (mul_le_mul_of_nonneg_left h hb0).trans hE₀
  -- the partition functions of the two restricted laws
  have hZZ : d.Z (meetingWords d A') r ≤ Real.exp E₀ * d.Z (meetingWords d A') r₀ := by
    rw [hZeq, hZeq, ← integral_const_mul]
    refine setIntegral_mono_on hint.integrableOn (hint₀.const_mul _).integrableOn hNm.compl
      fun γ hγ => ?_
    by_cases ha : d.active ∅ r γ
    · rw [hwe hγ, mul_comm (Real.exp E₀)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hwn r₀ p.first γ)
      exact (neg_le_abs _).trans (hbinc hγ ha)
    · have h0 : d.weight ∅ r γ = 0 := by
        unfold StepData.weight
        exact ite_eq_right ha
      rw [h0]
      exact mul_nonneg (Real.exp_pos _).le (hwn r₀ p.first γ)
  obtain ⟨c, hc⟩ : ∃ c, c = d.Z ∅ r / d.Z (meetingWords d A') r₀ := ⟨_, rfl⟩
  have hZA₀pos : 0 < d.Z (meetingWords d A') r₀ := one_pos.trans_le hZA₀
  have hZpos : 0 < d.Z ∅ r := one_pos.trans_le hZ
  have hc0 : 0 ≤ c := hc ▸ div_nonneg hZpos.le hZA₀pos.le
  have hcle : c ≤ 2 * Real.exp E₀ := by
    rw [hc, div_le_iff₀ hZA₀pos]
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Real.exp (2 * E₀) := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 < M := hM ▸ by positivity
  have hMexp : 2 * Real.exp E₀ * Real.exp E₀ = M := by
    rw [hM, two_mul E₀, Real.exp_add]
    ring
  let h : d.Collection → ℝ :=
    (meeting d A')ᶜ.indicator fun γ => min (c * Real.exp (d.b * increment d r₀ r γ)) M
  have hincm : Measurable (increment d r₀ r) := by
    have hu (s : State X Y n) : Measurable fun γ : d.Collection => Collection.undo γ s :=
      (HistorySiteOmission.measurable_collection_undo hd.normalized).comp
        (measurable_const.prodMk measurable_id)
    exact ((hd.energy.1.comp (hu r)).sub_const _).sub ((hd.energy.1.comp (hu r₀)).sub_const _)
  have hhm : Measurable h :=
    (((hincm.const_mul _).exp.const_mul _).min measurable_const).indicator hNm.compl
  have h0 γ : 0 ≤ h γ :=
    Set.indicator_nonneg (fun γ _ => le_min (mul_nonneg hc0 (Real.exp_pos _).le) hM0.le) γ
  have hle γ : h γ ≤ M := by
    by_cases hγ : γ ∈ (meeting d A')ᶜ
    · simp only [h, Set.indicator_of_mem hγ]
      exact min_le_right _ _
    · simp only [h, Set.indicator_of_notMem hγ]
      exact hM0.le
  have hval {γ : d.Collection} (hγ : γ ∉ meeting d A') (ha : d.active ∅ r γ) :
      h γ = c * Real.exp (d.b * increment d r₀ r γ) := by
    simp only [h, Set.indicator_of_mem (show γ ∈ (meeting d A')ᶜ from hγ)]
    refine min_eq_left ?_
    rw [← hMexp]
    exact mul_le_mul hcle (Real.exp_le_exp.2 ((le_abs_self _).trans (hbinc hγ ha)))
      (Real.exp_pos _).le (by positivity)
  have hzero {γ : d.Collection} (hγ : γ ∈ meeting d A') : h γ = 0 := by
    simp only [h]
    exact Set.indicator_of_notMem (by simpa using hγ) _
  refine ⟨h, hhm, fun γ => ⟨h0 γ, hle γ⟩, ?_, ?_⟩
  · rw [hlaw, hlaw, ← withDensity_mul _ ((hmeas r).div_const _).ennreal_ofReal
      hhm.ennreal_ofReal]
    refine congrArg _ (funext fun γ => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg (hwn r p.second γ) hZpos.le)]
    congr 1
    rw [weight_meeting]
    by_cases hγ : γ ∈ meeting d A'
    · rw [hzero hγ, mul_zero, Set.indicator_of_notMem (by simpa using hγ), zero_div]
    rw [Set.indicator_of_mem (show γ ∈ (meeting d A')ᶜ from hγ)]
    by_cases ha : d.active ∅ r γ
    · rw [hval hγ ha, hwe hγ, hc]
      have he : Real.exp (-(d.b * increment d r₀ r γ)) *
          Real.exp (d.b * increment d r₀ r γ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hZ0 := hZpos.ne'
      have hZA0 := hZA₀pos.ne'
      field_simp
      linear_combination -(d.weight ∅ r₀ γ) * he
    · have h1 : d.weight ∅ r γ = 0 := by
        unfold StepData.weight
        exact ite_eq_right ha
      have h2 : d.weight ∅ r₀ γ = 0 := by
        have := hwe hγ
        rw [h1] at this
        exact (mul_eq_zero.1 this.symm).resolve_right (Real.exp_pos _).ne'
      rw [h1, h2, zero_div, zero_div, zero_mul]
  · intro γ j g ha hj
    have hgm : g ∈ memberList γ := (mem_memberList_iff d γ g).2 ⟨j, hj⟩
    have hgne : g.sites.Nonempty := by
      obtain ⟨hg, hjg, -⟩ := ha.2.1.1 j g hj
      have hj1 : j ∈ g.1.1 := by
        rw [hg.2.2.1]
        exact Finset.mem_biUnion.mpr ⟨j, hjg, Finset.mem_insert_self _ _⟩
      obtain ⟨x, hx⟩ := (hd.moving j).1
      exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hj1, (hd.locality j).1 hx⟩⟩
    obtain ⟨D, hD⟩ : ∃ D, D = setDistance {o} g.sites := ⟨_, rfl⟩
    rw [← hD]
    obtain ⟨y₀, hy₀, hDy⟩ : ∃ y₀ ∈ g.sites, D = siteDist y₀ o := by
      have hp : (({o} : Finset (Site R R)) ×ˢ g.sites).Nonempty :=
        (Finset.singleton_nonempty o).product hgne
      rw [hD]
      unfold setDistance
      rw [dite_eq_left hp]
      obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.exists_mem_eq_inf' hp
        (fun xy : Site R R × Site R R => siteDist xy.1 xy.2)
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
      rw [Finset.mem_singleton] at ha
      exact ⟨b, hb, he.trans (by rw [ha]; exact SquareTorus.siteDist_comm _ _)⟩
    have hDmin : ∀ y ∈ g.sites, D ≤ siteDist y o := by
      intro y hy
      rw [hD, SquareTorus.siteDist_comm]
      exact HistLog.setDistance_le (Finset.mem_singleton_self o) hy
    obtain ⟨K, hK⟩ : ∃ K, K = M * Real.exp (α * ρ) * (1 + E₀) := ⟨_, rfl⟩
    rw [← hK]
    have hexp : Real.exp (α * ρ) * Real.exp (-α * D) = Real.exp (α * ((ρ : ℝ) - D)) := by
      rw [← Real.exp_add]
      ring_nf
    by_cases hgA : g ∈ meetingWords d A'
    · have hγ : γ ∈ meeting d A' := by
        by_contra h
        exact not_mem_meeting.1 h g hgm hgA
      have hDρ : D ≤ ρ := by
        obtain ⟨y, hy⟩ := hgA
        obtain ⟨hy, hyA⟩ := Finset.mem_inter.1 hy
        rw [hA'] at hyA
        obtain ⟨w, hw, h1⟩ := (Finset.mem_filter.1 hyA).2
        rw [Finset.mem_singleton] at hw
        rw [hw] at h1
        exact (hDmin y hy).trans h1
      rw [hzero hγ, zero_sub, abs_neg, abs_of_nonneg (h0 _)]
      have h1 : 1 ≤ Real.exp (α * ρ) * Real.exp (-α * D) := by
        rw [hexp]
        refine Real.one_le_exp (mul_nonneg hα (sub_nonneg.2 (Nat.cast_le.2 hDρ)))
      have h2 : M ≤ M * (Real.exp (α * ρ) * Real.exp (-α * D)) * (1 + E₀) := by
        have h3 := le_mul_of_one_le_right hM0.le h1
        exact h3.trans (le_mul_of_one_le_right (h3.trans' hM0.le) (by linarith))
      refine (hle _).trans (h2.trans_eq ?_)
      rw [hK]
      ring
    · have hgfar : ∀ y ∈ g.sites, ρ < siteDist y o := far_of_notMem (hA' ▸ hgA)
      have hiff : γ ∈ meeting d A' ↔ Collection.erase γ j ∈ meeting d A' := by
        refine exists_congr fun l => ?_
        by_cases hl : l = j
        · subst hl
          have e : Collection.erase γ l l = Sum.inl () := by simp [Collection.erase]
          rw [e, hj]
          exact iff_false_intro hgA
        · have e : Collection.erase γ j l = γ l := by
            unfold Collection.erase
            exact Function.update_of_ne hl _ _
          rw [e]
      by_cases hγ : γ ∈ meeting d A'
      · rw [hzero hγ, hzero (hiff.1 hγ), sub_self, abs_zero]
        have : 0 ≤ K := hK ▸ by positivity
        positivity
      have hγ' := fun h => hγ (hiff.2 h)
      have ha' := active_erase ha j
      rw [hval hγ ha, hval hγ' ha', ← mul_sub, abs_mul, abs_of_nonneg hc0]
      have hDk : k + sStar + 1 ≤ D := by
        have := hgfar y₀ hy₀
        omega
      obtain ⟨s, hsD⟩ : ∃ s, s + (k + 1) = D := ⟨D - (k + 1), by omega⟩
      have hinc := increment_erase_le hd hi hundo p (s := s) (by omega) (hactive hγ ha) ha hj
        (fun y hy => lt_of_lt_of_le (by omega) (hDmin y hy))
      have hx := abs_exp_sub_le (E := E₀) ((le_abs_self _).trans (hbinc hγ ha))
        ((le_abs_self _).trans (hbinc hγ' ha'))
      rw [← mul_sub, abs_mul d.b, abs_of_nonneg hb0] at hx
      have hstep : d.b * |increment d r₀ r γ - increment d r₀ r (Collection.erase γ j)| ≤
          E₀ * Real.exp (-α * s) := by
        refine (mul_le_mul_of_nonneg_left hinc hb0).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hE₀ (Real.exp_pos _).le
      have hs' : Real.exp (-α * s) ≤ Real.exp (α * ρ) * Real.exp (-α * D) := by
        rw [hexp, Real.exp_le_exp, ← hsD]
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ ρ := by exact_mod_cast (show k + 1 ≤ ρ by omega)
        have h2 := mul_le_mul_of_nonneg_left h1 hα
        push_cast at h2 ⊢
        linear_combination h2
      have h4 : |Real.exp (d.b * increment d r₀ r γ) -
          Real.exp (d.b * increment d r₀ r (Collection.erase γ j))| ≤
          Real.exp E₀ * (E₀ * (Real.exp (α * ρ) * Real.exp (-α * D))) :=
        hx.trans (mul_le_mul_of_nonneg_left
          (hstep.trans (mul_le_mul_of_nonneg_left hs' hE0)) (Real.exp_pos _).le)
      refine (mul_le_mul hcle h4 (abs_nonneg _) (by positivity)).trans ?_
      have e : 2 * Real.exp E₀ * (Real.exp E₀ * (E₀ * (Real.exp (α * ρ) * Real.exp (-α * D)))) =
          M * Real.exp (α * ρ) * E₀ * Real.exp (-α * D) := by
        rw [← hMexp]
        ring
      rw [e, hK]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ?_)
        (Real.exp_pos _).le
      positivity

end
end SigmaModel.DelFinalHistories
