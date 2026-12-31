module

public import SigmaModel.Statements.Hist.Prefix
import SigmaModel.Proofs.Hist.PrefixEndpoints.Measurability
import SigmaModel.Proofs.Hist.PrefixEndpoints.Replay
import SigmaModel.Proofs.Compact.PassExtension.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# `HistoryPrefixEndpoints` (l.hist.prefix/ends, P2:L1920–1924, L1939–1963)

The pair law is split over the traces of the prefix and the two sets of omitted
cutoffs. A representative request of each trace fixes the composition of the
selected moves, and `HistorySelectedMarks` gives the law of their marks.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal NNReal

namespace SigmaModel.HistoryPrefixEndpoints

private theorem eventually_log_le (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b, b₀ ≤ b → (1 + Real.log b) ^ m ≤ ε * b := by
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  have h2 := h.comp (Filter.tendsto_id.const_mul_atTop he)
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / Real.exp 1 by positivity))
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.mp h3
  refine ⟨max b₁ 1, le_max_right _ _, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  have hbpos : 0 < b := one_pos.trans_le hb1
  have h4 := hb₁ b ((le_max_left _ _).trans hb)
  simp only [Function.comp_apply, id_eq, one_mul, add_zero] at h4
  rw [Real.log_mul he.ne' hbpos.ne', Real.log_exp,
    div_lt_iff₀ (mul_pos he hbpos)] at h4
  refine h4.le.trans (le_of_eq ?_)
  field_simp

/-- The labels adjacent to one label are polylogarithmically many. -/
private theorem card_adjacent {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}
    (hr : RuleProperties d C P c₀ cPath) (a : J) (T : Finset J)
    (hT : ∀ b ∈ T, squareAdjacent d.rules a b) :
    T.card ≤ ⌊C⌋₊ * (8 * ⌈logarithmic C P d.b⌉₊ + 1) ^ 2 := by
  classical
  let ρ := ⌈logarithmic C P d.b⌉₊
  have hnear : ∀ k m : J, m ∈ neighbours d.rules k →
      siteMaxDist (d.rules k).centre (d.rules m).centre ≤ 2 * ρ := by
    intro k m hm
    unfold neighbours at hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · rw [ScreenChains.maxDist_self]
      exact Nat.zero_le _
    · have h := (Finset.mem_filter.mp hm).2
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr h
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      have e1 := (CompactPass.mem_ball_iff _ _ _).mp (hr.patch k h1)
      have e2 := (CompactPass.mem_ball_iff _ _ _).mp (hr.patch m h2)
      rw [ScreenChains.maxDist_comm] at e2
      have := ScreenChains.maxDist_triangle (d.rules k).centre z (d.rules m).centre
      omega
  have hsub : T ⊆ (ball (d.rules a).centre (4 * ρ)).biUnion
      (fun x => Finset.univ.filter fun j => (d.rules j).centre = x) := by
    intro b hb
    obtain ⟨m, hm⟩ := hT b hb
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hm
    have e1 := hnear a m h1
    have e2 := hnear b m h2
    rw [ScreenChains.maxDist_comm] at e2
    have := ScreenChains.maxDist_triangle (d.rules a).centre (d.rules m).centre
      (d.rules b).centre
    refine Finset.mem_biUnion.mpr ⟨(d.rules b).centre, ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact (CompactPass.mem_ball_iff _ _ _).mpr (by omega)
  have hball : (ball (d.rules a).centre (4 * ρ)).card ≤ (8 * ρ + 1) ^ 2 := by
    unfold ball square
    refine Finset.card_image_le.trans (le_of_eq ?_)
    simp only [Finset.card_product, Finset.card_range]
    ring
  have hlab : ∀ x ∈ ball (d.rules a).centre (4 * ρ),
      (Finset.univ.filter fun j => (d.rules j).centre = x).card ≤ ⌊C⌋₊ :=
    fun x _ => Nat.le_floor (hr.labelsAt x)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hlab).trans ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ hball

private theorem pairDomination_of {n : ℕ} {X ι : Type} [Fintype ι]
    {μ : Measure (Config X n × Config X n)} {ν : Finset X → Measure (Config X n)} {M : ℝ}
    (η : ι → Measure (Config X n × Config X n)) (m : ι → ℝ≥0) (Dm Dp : ι → Finset X)
    (h1 : μ = Measure.sum η) (h2 : ∑ i, (m i : ℝ) ≤ M)
    (h3 : ∀ i, (η i).map Prod.fst ≤ (m i : ℝ≥0∞) • ν (Dm i) ∧
      (η i).map Prod.snd ≤ (m i : ℝ≥0∞) • ν (Dp i)) :
    PairDomination μ ν M := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => η (e i), fun i => m (e i), fun i => Dm (e i),
    fun i => Dp (e i), ?_, ?_, fun i => h3 (e i)⟩
  · rw [h1]
    refine Measure.ext fun s hs => ?_
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    exact (e.tsum_eq fun i => η i s).symm
  · exact (Equiv.sum_comp e fun i => (m i : ℝ)).le.trans h2

/-- One endpoint of the pair law restricted to runs that are read through `q`. -/
private theorem endpoint_le {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] [NeZero n]
    {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}
    [∀ k, Nonempty (d.rules k).Mark]
    (hr : RuleProperties d C P c₀ cPath) (o : PrefixOrder d) (F : Finset (J × ℕ))
    {t : ℕ} (j : J) (q : Request (J := J) t)
    (hread : Measurable (fun z : State X Y n × d.Word => (z.1, fun i => d.readRequest (q i) z.2)))
    (hreqLaw : d.requestLaw F q ≤ ENNReal.ofReal (C ^ t) • (d.input.prod (d.requestReference q)))
    (S : Set (State X Y n × d.Word)) (hS : MeasurableSet S)
    (W : Set (State X Y n × Marks d q)) (hW : MeasurableSet W)
    (hSreq : ∀ z ∈ S, d.requested q z.2) (hSW : ∀ z ∈ S, readMarks q z ∈ W)
    (hSpair : ∀ z ∈ S, o.pair d t j z = endpoints q (readMarks q z))
    (U : Set (Config X n)) (hU : MeasurableSet U) (hrun : Prod.fst '' d.running ⊆ U)
    (k : ℕ) (hk : k ≤ t) (hk1 : t - 1 ≤ k) (D : Finset X)
    (hD : ∀ p ∈ W, p ∈ good d q ∧ omissions d q k p = D) :
    (((d.runLaw F).restrict S).map (o.pair d t j)).map (fun p => if k = t then p.2 else p.1) ≤
      (Real.toNNReal (C ^ (2 * t) * Real.exp (-(d.b * c₀ * (t - 1 : ℕ)))) : ℝ≥0∞) •
        d.omittedInputOn U D := by
  have hC : 1 ≤ C := hr.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hΛ : Measurable (readMarks (n := n) q) :=
    (measurable_fst.comp hread).prodMk ((measurable_decode q).comp (measurable_snd.comp hread))
  have hstate : ∀ i, Measurable fun p : State X Y n × Marks d q => (state q i p).1 :=
    fun i => measurable_fst.comp (measurable_state hr _ _)
  have hΨ : Measurable (endpoints (n := n) q) := (hstate _).prodMk (hstate _)
  have hpair : ((d.runLaw F).restrict S).map (o.pair d t j) =
      (((d.runLaw F).restrict S).map (readMarks q)).map (endpoints q) := by
    rw [Measure.map_map hΨ hΛ]
    exact Measure.map_congr ((ae_restrict_mem hS).mono hSpair)
  have hlaw := law_le hr F q hread hreqLaw S hSreq W hW (readMarks q) rfl hSW
  have hfun : Measurable fun p : Config X n × Config X n => if k = t then p.2 else p.1 := by
    split_ifs
    · exact measurable_snd
    · exact measurable_fst
  have hcomp : (fun p => if k = t then p.2 else p.1) ∘ endpoints q =
      fun p : State X Y n × Marks d q => (state q k p).1 := by
    funext p
    simp only [Function.comp_apply, endpoints]
    split_ifs with h
    · rw [h]
    · rw [show k = t - 1 by omega]
  rw [hpair, Measure.map_map hfun hΨ, hcomp]
  refine (Measure.map_mono hlaw (hstate k)).trans ?_
  rw [Measure.map_smul _ (hstate k).aemeasurable]
  have h := marginal_le hr q U hU hrun k hk hk1 D W hW hD
  let e := Real.exp (-(d.b * c₀ * (t - 1 : ℕ)))
  have hle : ENNReal.ofReal (C ^ t) * ENNReal.ofReal (e * C ^ k) ≤
      (Real.toNNReal (C ^ (2 * t) * e) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hC0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : C ^ k ≤ C ^ t := pow_le_pow_right₀ hC hk
    calc C ^ t * (e * C ^ k) ≤ C ^ t * (e * C ^ t) := by gcongr
      _ = C ^ (2 * t) * e := by rw [two_mul, pow_add]; ring
  refine Measure.le_iff.mpr fun A _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right (h A) _).trans ?_
  rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_left hle _

/-- The two endpoint bounds for every occurrence at position `t`, with the number of
traces as the only entropy. -/
private theorem domination {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] [NeZero n]
    {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}
    (hr : RuleProperties d C P c₀ cPath) (o : PrefixOrder d) (ho : PrefixOrder.Good d o)
    (F : Finset (J × ℕ)) (t : ℕ) (ht : 1 ≤ t) (j : J)
    (hOcc : MeasurableSet {z : State X Y n × d.Word | o.occurs d t j z.2})
    (hPair : Measurable (o.pair d t j))
    (hreq : ∀ q : Request (J := J) t, Function.Injective q →
      MeasurableSet {z : State X Y n × d.Word | d.requested q z.2} ∧
      Measurable (fun z : State X Y n × d.Word => (z.1, fun i => d.readRequest (q i) z.2)) ∧
      d.requestLaw F q ≤ ENNReal.ofReal (C ^ t) • (d.input.prod (d.requestReference q)))
    (U : Set (Config X n)) (hU : MeasurableSet U) (hrun : Prod.fst '' d.running ⊆ U)
    (N : ℕ) (hN : ((records d j t).image (code d.rules)).card ≤ N) (M : ℝ)
    (hM : (N : ℝ) * (4 : ℝ) ^ (t * ⌊C⌋₊) *
      (C ^ (2 * t) * Real.exp (-(d.b * c₀ * (t - 1 : ℕ)))) ≤ M) :
    PairDomination (o.pairLaw d F t j) (d.omittedInputOn U) M := by
  classical
  have : ∀ k, Nonempty (d.rules k).Mark := nonempty_mark hr
  have hC0 : 0 ≤ C := zero_le_one.trans hr.positive.1
  let Cs := (records d j t).image (code d.rules)
  let K := Cs.card
  have hrep : ∀ i : Fin K, ∃ q ∈ records d j t, code d.rules q = (Cs.equivFin.symm i).1 :=
    fun i => Finset.mem_image.mp (Cs.equivFin.symm i).2
  choose rep hrepm hrepc using hrep
  have hinj : ∀ i, Function.Injective (rep i) := by
    intro i
    refine List.nodup_ofFn.mp ?_
    refine (admissible_of_mem (hrepm i)).realisable.increasing.imp fun {a b} hab e => ?_
    subst e
    exact lt_irrefl _ (hab rfl)
  let Λ : (i : Fin K) → State X Y n × d.Word → State X Y n × Marks d (rep i) :=
    fun i => readMarks (rep i)
  have hΛ : ∀ i, Measurable (Λ i) := by
    intro i
    have h := (hreq (rep i) (hinj i)).2.1
    exact (measurable_fst.comp h).prodMk
      ((measurable_decode (rep i)).comp (measurable_snd.comp h))
  have hΨ : ∀ i, Measurable (endpoints (d := d) (n := n) (rep i)) := fun i =>
    (measurable_fst.comp (measurable_state hr (rep i) _)).prodMk
      (measurable_fst.comp (measurable_state hr (rep i) _))
  let Fs : Fin K → Set (State X Y n × d.Word) := fun i =>
    {z | d.requested (rep i) z.2} ∩ Λ i ⁻¹' good d (rep i) ∩
      {z | o.pair d t j z = endpoints (rep i) (Λ i z)}
  have hFs : ∀ i, MeasurableSet (Fs i) := fun i =>
    ((hreq (rep i) (hinj i)).1.inter (hΛ i (measurableSet_good hr (rep i)))).inter
      (measurableSet_eq_fun hPair ((hΨ i).comp (hΛ i)))
  have hFd : ∀ i, MeasurableSet (disjointed Fs i) := by
    intro i
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hFs i).diff (Finset.measurableSet_biUnion _ fun k _ => hFs k)
  let occ : Set (State X Y n × d.Word) := {z | o.occurs d t j z.2}
  have hcover : ∀ᵐ z ∂d.runLaw F, z ∈ occ → z ∈ ⋃ i, Fs i := by
    filter_upwards [HistoryPrefixRun.ae_run hr.normalized F (measurable_inWeight hr)]
      with z hz hocc
    obtain ⟨hw, ⟨hg, hu⟩, hfd⟩ := hz
    obtain ⟨q, hq, h⟩ := replayed hr ho ht hw hg hu hfd hocc
    have hcq : code d.rules q ∈ Cs := Finset.mem_image_of_mem _ hq
    let i := Cs.equivFin ⟨_, hcq⟩
    have hci : code d.rules (rep i) = code d.rules q := by
      rw [hrepc]
      simp [i]
    obtain ⟨h1, h2, h3⟩ := h (rep i) (hrepm i) hci
    exact Set.mem_iUnion.mpr ⟨i, ⟨h1, h2⟩, h3⟩
  let Aff : Fin K → Finset (Finset X) := fun i => (affected d (rep i)).powerset
  let W : (i : Fin K) → Finset X → Finset X → Set (State X Y n × Marks d (rep i)) :=
    fun i D D' => good d (rep i) ∩ {p | omissions d (rep i) (t - 1) p = D} ∩
      {p | omissions d (rep i) t p = D'}
  have hW : ∀ i D D', MeasurableSet (W i D D') := fun i D D' =>
    ((measurableSet_good hr _).inter (measurableSet_omissions hr _ _ _)).inter
      (measurableSet_omissions hr _ _ _)
  let ι := Σ i : Fin K, {D // D ∈ Aff i} × {D // D ∈ Aff i}
  let S : ι → Set (State X Y n × d.Word) := fun x =>
    occ ∩ disjointed Fs x.1 ∩ Λ x.1 ⁻¹' W x.1 x.2.1.1 x.2.2.1
  have hS : ∀ x, MeasurableSet (S x) := fun x =>
    (hOcc.inter (hFd _)).inter (hΛ _ (hW _ _ _))
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    rintro ⟨i, D, D'⟩ ⟨k, E, E'⟩ hne
    refine Set.disjoint_left.mpr fun z h1 h2 => hne ?_
    have hik : i = k := by
      by_contra h
      exact Set.disjoint_left.mp (disjoint_disjointed Fs h) h1.1.2 h2.1.2
    subst hik
    obtain ⟨⟨-, a1⟩, a2⟩ := h1.2
    obtain ⟨⟨-, b1⟩, b2⟩ := h2.2
    have e1 : D = E := Subtype.ext (a1.symm.trans b1)
    have e2 : D' = E' := Subtype.ext (a2.symm.trans b2)
    rw [e1, e2]
  have hunion : (d.runLaw F).restrict occ = Measure.sum fun x => (d.runLaw F).restrict (S x) := by
    rw [← Measure.restrict_iUnion hSd hS]
    refine Measure.restrict_congr_set ?_
    refine Filter.eventuallyEqSet_iff.mpr (hcover.mono fun z hz => ?_)
    constructor
    · intro hocc
      have h := hz hocc
      rw [← iUnion_disjointed] at h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      have hF : z ∈ Fs i := disjointed_subset Fs i hi
      have hg : Λ i z ∈ good d (rep i) := hF.1.2
      have hD : ∀ k, omissions d (rep i) k (Λ i z) ∈ Aff i :=
        fun k => Finset.mem_powerset.mpr (omissions_subset _ _ _)
      exact Set.mem_iUnion.mpr ⟨⟨i, ⟨_, hD (t - 1)⟩, ⟨_, hD t⟩⟩,
        ⟨hocc, hi⟩, ⟨hg, rfl⟩, rfl⟩
    · intro h
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp h
      exact hx.1.1
  let m : ℝ≥0 := Real.toNNReal (C ^ (2 * t) * Real.exp (-(d.b * c₀ * (t - 1 : ℕ))))
  have hm : (m : ℝ) = C ^ (2 * t) * Real.exp (-(d.b * c₀ * (t - 1 : ℕ))) :=
    Real.coe_toNNReal _ (mul_nonneg (pow_nonneg hC0 _) (Real.exp_nonneg _))
  have hmarg : ∀ x : ι, ∀ k, k ≤ t → t - 1 ≤ k → ∀ D : Finset X,
      (∀ p ∈ W x.1 x.2.1.1 x.2.2.1, p ∈ good d (rep x.1) ∧ omissions d (rep x.1) k p = D) →
      (((d.runLaw F).restrict (S x)).map (o.pair d t j)).map
          (fun p => if k = t then p.2 else p.1) ≤
        (m : ℝ≥0∞) • d.omittedInputOn U D := by
    intro x k hk hk1 D hD
    have hsub : ∀ z ∈ S x, z ∈ Fs x.1 := fun z hz => disjointed_subset Fs x.1 hz.1.2
    exact endpoint_le hr o F j (rep x.1) (hreq _ (hinj _)).2.1 (hreq _ (hinj _)).2.2
      (S x) (hS x) (W x.1 x.2.1.1 x.2.2.1) (hW _ _ _) (fun z hz => (hsub z hz).1.1)
      (fun z hz => hz.2) (fun z hz => (hsub z hz).2) U hU hrun k hk hk1 D hD
  refine pairDomination_of (fun x : ι => ((d.runLaw F).restrict (S x)).map (o.pair d t j))
    (fun _ => m) (fun x => x.2.1.1) (fun x => x.2.2.1) ?_ ?_ fun x => ⟨?_, ?_⟩
  · unfold PrefixOrder.pairLaw
    rw [hunion, Measure.map_sum hPair.aemeasurable]
  · have hcard : Fintype.card ι ≤ N * 4 ^ (t * ⌊C⌋₊) := by
      have h4 : ∀ i : Fin K, Fintype.card ({D // D ∈ Aff i} × {D // D ∈ Aff i}) ≤
          4 ^ (t * ⌊C⌋₊) := by
        intro i
        have hA : (Aff i).card ≤ 2 ^ (t * ⌊C⌋₊) := by
          simp only [Aff, Finset.card_powerset]
          exact Nat.pow_le_pow_right (by norm_num) (card_affected hr _)
        rw [Fintype.card_prod, Fintype.card_coe,
          show (4 : ℕ) ^ (t * ⌊C⌋₊) = 2 ^ (t * ⌊C⌋₊) * 2 ^ (t * ⌊C⌋₊) by
            rw [← mul_pow]; norm_num]
        exact Nat.mul_le_mul hA hA
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h4 i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hN
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (pow_nonneg hC0 _) (Real.exp_nonneg _))) hM
    exact_mod_cast hcard
  · have h := hmarg x (t - 1) (Nat.sub_le _ _) le_rfl x.2.1.1
      fun p hp => ⟨hp.1.1, hp.1.2⟩
    have ht' : ¬ t - 1 = t := by omega
    simpa only [ht', ite_false] using h
  · have h := hmarg x t le_rfl (Nat.sub_le _ _) x.2.2.1
      fun p hp => ⟨hp.1.1, hp.2⟩
    simpa only [ite_true] using h

end SigmaModel.HistoryPrefixEndpoints

namespace SigmaModel

open HistoryPrefixEndpoints

/-- l.hist.prefix/ends, from the law of the selected marks. -/
public theorem HistoryPrefixEndpoints.proof_of (hMarks : HistorySelectedMarks.Stmt) :
    HistoryPrefixEndpoints.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  let K := ⌊C⌋₊
  have hK : 1 ≤ K := Nat.le_floor (by exact_mod_cast hC)
  have hC0 : 0 < C := one_pos.trans_le hC
  let A : ℝ := 19 * K * (17 * C) ^ 2 * Real.log 2 + 2 * K * Real.log 2 + 2 * Real.log C
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hA : 0 < A := by
    have h1 : 0 < 19 * (K : ℝ) * (17 * C) ^ 2 * Real.log 2 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      positivity
    have h2 : 0 ≤ 2 * (K : ℝ) * Real.log 2 := by positivity
    linarith
  obtain ⟨b₀, hb₀, hlog⟩ := eventually_log_le (2 * P) (c₀ / (4 * A)) (by positivity)
  let B : ℝ := 4 ^ K * C ^ 2
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ hC)
  refine ⟨B, c₀ / 2, b₀, one_pos.trans_le hB1, by positivity, hb₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hr hs o ho hOcc hPair U hU hrun F t ht j
  have : NeZero n := ⟨by omega⟩
  have hb1 : 1 ≤ d.b := hb₀.trans hb
  have hreq : ∀ q : Request (J := J) t, Function.Injective q → _ :=
    fun q hq => hMarks n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hr hs t F q hq
  let ρ := ⌈logarithmic C P d.b⌉₊
  let Δ := K * (8 * ρ + 1) ^ 2
  have hΔ1 : 1 ≤ Δ := Nat.mul_pos hK (pow_pos (Nat.succ_pos _) 2)
  rcases eq_or_lt_of_le ht with ht1 | ht2
  · subst ht1
    have hN : ((records d j 1).image (code d.rules)).card ≤ 1 := by
      refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun q hq q' hq' => ?_)
      funext a
      rw [(admissible_of_mem hq).first rfl a, (admissible_of_mem hq').first rfl a]
    refine domination hr o ho F 1 le_rfl j (hOcc 1 j) (hPair 1 j) hreq U hU hrun 1 hN _ ?_
    simp [B, K]
  · have hN := card_code_le (rules := d.rules) hΔ1 ht j (card_adjacent hr) (records d j t)
      fun q hq => (admissible_of_mem hq).enclosed
    refine domination hr o ho F t ht j (hOcc t j) (hPair t j) hreq U hU hrun _ hN _ ?_
    have hlogb : 0 ≤ Real.log d.b := Real.log_nonneg hb1
    have hpow : (1 : ℝ) ≤ (1 + Real.log d.b) ^ P := one_le_pow₀ (by linarith)
    have hρ : (ρ : ℝ) ≤ C * (1 + Real.log d.b) ^ P + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hC0.le (zero_le_one.trans hpow))).le
    have hΔ : (Δ : ℝ) ≤ K * (17 * C) ^ 2 * (1 + Real.log d.b) ^ (2 * P) := by
      have h1 : (8 * (ρ : ℝ) + 1) ≤ 17 * C * (1 + Real.log d.b) ^ P := by
        have h2 : (1 : ℝ) ≤ C * (1 + Real.log d.b) ^ P :=
          one_le_mul_of_one_le_of_one_le hC hpow
        nlinarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 2
      have e : (Δ : ℝ) = K * (8 * (ρ : ℝ) + 1) ^ 2 := by simp [Δ]
      rw [e, pow_mul', mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    have hsmall : 2 * (19 * Δ * Real.log 2 + 2 * K * Real.log 2 + 2 * Real.log C) ≤
        d.b * c₀ / 2 := by
      have h1 := hlog d.b hb
      have h2 : (1 : ℝ) ≤ (1 + Real.log d.b) ^ (2 * P) := one_le_pow₀ (by linarith)
      have h3 : 19 * Δ * Real.log 2 + 2 * K * Real.log 2 + 2 * Real.log C ≤
          A * (1 + Real.log d.b) ^ (2 * P) := by
        have h4 := mul_le_mul_of_nonneg_right hΔ (show 0 ≤ 19 * Real.log 2 by positivity)
        have h5 := le_mul_of_one_le_right
          (show 0 ≤ 2 * (K : ℝ) * Real.log 2 + 2 * Real.log C by positivity) h2
        have e : A * (1 + Real.log d.b) ^ (2 * P) =
            K * (17 * C) ^ 2 * (1 + Real.log d.b) ^ (2 * P) * (19 * Real.log 2) +
              (2 * K * Real.log 2 + 2 * Real.log C) * (1 + Real.log d.b) ^ (2 * P) := by
          simp only [A]
          ring
        linarith
      have h6 := mul_le_mul_of_nonneg_left h1 hA.le
      have e : A * (c₀ / (4 * A) * d.b) = d.b * c₀ / 4 := by
        field_simp
      linarith
    have htR : (t : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ) := by
      have : t ≤ 2 * (t - 1) := by omega
      exact_mod_cast this
    have hτ : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcount : ((2 ^ (19 * Δ * t) : ℕ) : ℝ) * (4 : ℝ) ^ (t * K) * C ^ (2 * t) =
        Real.exp ((t : ℝ) * (19 * Δ * Real.log 2 + 2 * K * Real.log 2 + 2 * Real.log C)) := by
      have h2 : ∀ m : ℕ, (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := fun m => by
        rw [Real.exp_nat_mul, Real.exp_log two_pos]
      have hCe : C ^ (2 * t) = Real.exp ((2 * t : ℕ) * Real.log C) := by
        rw [Real.exp_nat_mul, Real.exp_log hC0]
      have h4 : (4 : ℝ) ^ (t * K) = 2 ^ (2 * (t * K)) := by
        rw [pow_mul (2 : ℝ)]
        norm_num
      push_cast [hCe, h4]
      rw [h2, h2, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    change _ * (4 : ℝ) ^ (t * K) * _ ≤ _
    rw [← mul_assoc, hcount, ← Real.exp_add]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_nonneg _) hB1)
    refine Real.exp_le_exp.mpr ?_
    have hE : 0 ≤ 19 * (Δ : ℝ) * Real.log 2 + 2 * K * Real.log 2 + 2 * Real.log C := by
      positivity
    have h7 := mul_le_mul_of_nonneg_right htR hE
    have h8 := mul_le_mul_of_nonneg_left hsmall hτ
    nlinarith

end SigmaModel
