module

public import SigmaModel.Proofs.Hist.MatchedIncrement.Retained

/-!
# Matched coverage probabilities for `HistoryMatchedIncrement` (P2:L2176–2180)

Through the retained correspondence the weights of the two grids differ only by the
exponent, which the matched energies bound. The coverage probability of one site then
agrees up to a relative error.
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

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem integral_retained (cap : ℕ) (f : d.Collection → ℝ)
    (hf : ∀ᵐ γ ∂ref d, γ ∉ retainedCollections d B cap → f γ = 0) :
    ∫ γ, f γ ∂ref d = ∫ γ, f γ.val ∂retainedReference d B cap := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hf,
    ← integral_subtype_comap (measurableSet_retained d B cap)]
  rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem integrable_retained (cap : ℕ) (f : d.Collection → ℝ) (hf : Integrable f (ref d)) :
    Integrable (fun γ : retainedCollections d B cap => f γ.val)
      (retainedReference d B cap) :=
  (integrableOn_iff_comap_subtypeVal (measurableSet_retained d B cap)).mp hf.integrableOn

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- A pointwise comparison on the retained collections of either grid. -/
theorem integral_le_of_retained (e : RetainedMatch d d' p B B')
    (f : d.Collection → ℝ) (f' : d'.Collection → ℝ)
    (hf : ∀ᵐ γ ∂ref d, γ ∉ retainedCollections d B (min d.cap d'.cap) → f γ = 0)
    (hf' : ∀ᵐ γ ∂ref d', γ ∉ retainedCollections d' B' (min d.cap d'.cap) → f' γ = 0)
    (hi : Integrable f (ref d)) (hi' : Integrable f' (ref d')) (K : ℝ) :
    ((∀ γ : retainedCollections d B (min d.cap d'.cap),
        f γ.val ≤ K * f' (e.collections γ).val) → ∫ γ, f γ ∂ref d ≤ K * ∫ γ, f' γ ∂ref d') ∧
    ((∀ γ : retainedCollections d B (min d.cap d'.cap),
        f' (e.collections γ).val ≤ K * f γ.val) →
      ∫ γ, f' γ ∂ref d' ≤ K * ∫ γ, f γ ∂ref d) := by
  have h1 := integrable_retained (B := B) (min d.cap d'.cap) f hi
  have h2 : Integrable (fun γ => f' (e.collections γ).val)
      (retainedReference d B (min d.cap d'.cap)) :=
    (e.reference.integrable_comp_emb e.collections.measurableEmbedding).mpr
      (integrable_retained (B := B') (min d.cap d'.cap) f' hi')
  have he : ∫ γ, f' (e.collections γ).val ∂retainedReference d B (min d.cap d'.cap) =
      ∫ γ, f' γ ∂ref d' := by
    rw [integral_retained (min d.cap d'.cap) f' hf']
    exact e.reference.integral_comp e.collections.measurableEmbedding
      (fun γ => f' γ.val)
  rw [integral_retained (min d.cap d'.cap) f hf, ← he, ← integral_const_mul,
    ← integral_const_mul]
  exact ⟨fun h => integral_mono h1 (h2.const_mul K) h,
    fun h => integral_mono h2 (h1.const_mul K) h⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- Comparable weights on corresponding retained collections give comparable
coverage probabilities. -/
theorem prob_compare (e : RetainedMatch d d' p B B') (hF : Facts d) (hF' : Facts d')
    {F : Set d.Word} {F' : Set d'.Word} (hm : MeasurableSet F) (hm' : MeasurableSet F')
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (x : Site R R) (x' : Site R' R')
    (hsupp : ∀ᵐ γ ∂ref d, γ ∉ retainedCollections d B (min d.cap d'.cap) →
      d.weight F r γ = 0)
    (hsupp' : ∀ᵐ γ ∂ref d', γ ∉ retainedCollections d' B' (min d.cap d'.cap) →
      d'.weight F' r' γ = 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hpt : ∀ γ : retainedCollections d B (min d.cap d'.cap),
      d.weight F r γ.val ≤ K * d'.weight F' r' (e.collections γ).val ∧
      d'.weight F' r' (e.collections γ).val ≤ K * d.weight F r γ.val ∧
      (Cov d x γ.val ↔ Cov d' x' (e.collections γ).val)) :
    prob d F r x ≤ K ^ 2 * prob d' F' r' x' ∧ prob d' F' r' x' ≤ K ^ 2 * prob d F r x := by
  have hi := hF.integrable F hm r hr
  have hi' := hF'.integrable F' hm' r' hr'
  have hZ := hF.pos hm hr
  have hZ' := hF'.pos hm' hr'
  have hmc := measurableSet_cov d x
  have hmc' := measurableSet_cov d' x'
  have hN := integral_le_of_retained e
    ({γ | Cov d x γ}.indicator (d.weight F r)) ({γ | Cov d' x' γ}.indicator (d'.weight F' r'))
    (hsupp.mono fun γ h hγ => by
      rw [Set.indicator_apply_eq_zero]
      exact fun _ => h hγ)
    (hsupp'.mono fun γ h hγ => by
      rw [Set.indicator_apply_eq_zero]
      exact fun _ => h hγ)
    (hi.indicator hmc) (hi'.indicator hmc') K
  have hD := integral_le_of_retained e (d.weight F r) (d'.weight F' r') hsupp hsupp' hi hi' K
  have h1 := hD.1 fun γ => (hpt γ).1
  have h2 := hD.2 fun γ => (hpt γ).2.1
  have h3 := hN.1 fun γ => by
    classical
    have h := hpt γ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← h.2.2]
    split
    · exact h.1
    · rw [mul_zero]
  have h4 := hN.2 fun γ => by
    classical
    have h := hpt γ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← h.2.2]
    split
    · exact h.2.1
    · rw [mul_zero]
  rw [integral_indicator hmc, integral_indicator hmc'] at h3 h4
  rw [← Z_eq, ← Z_eq] at h1 h2
  have hn : 0 ≤ ∫ γ in {γ | Cov d x γ}, d.weight F r γ ∂ref d :=
    integral_nonneg fun γ => hF.nonneg F hm r hr γ
  have hn' : 0 ≤ ∫ γ in {γ | Cov d' x' γ}, d'.weight F' r' γ ∂ref d' :=
    integral_nonneg fun γ => hF'.nonneg F' hm' r' hr' γ
  unfold prob
  rw [hF.real_law hm hr hmc, hF'.real_law hm' hr' hmc']
  have key : ∀ a a' z z' : ℝ, 0 ≤ a' → 0 < z → 0 < z' → a ≤ K * a' → z' ≤ K * z →
      a / z ≤ K ^ 2 * (a' / z') := by
    intro a a' z z' ha' hz hz' h1 h2
    rw [mul_div_assoc', div_le_div_iff₀ hz hz']
    calc a * z' ≤ (K * a') * (K * z) :=
          mul_le_mul h1 h2 hz'.le (mul_nonneg hK ha')
      _ = K ^ 2 * a' * z := by ring
  exact ⟨key _ _ _ _ hn' hZ hZ' h3 h2, key _ _ _ _ hn hZ' hZ h4 h1⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- Active collections and the products of local factors correspond. -/
theorem active_retained (e : RetainedMatch d d' p B B') {F : Set d.Word} {F' : Set d'.Word}
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (hag : p.agree r r') (γ : retainedCollections d B (min d.cap d'.cap))
    (hFF : ∀ g : retainedWords d B (min d.cap d'.cap), g.val ∈ F ↔ (e.words g).val ∈ F') :
    (d.active F r γ.val ↔ d'.active F' r' (e.collections γ).val) ∧
    ((memberList γ.val).map fun g => d.localWeight g r).prod =
      ((memberList (e.collections γ).val).map fun g => d'.localWeight g r').prod := by
  have hγ := γ.property
  have hγ' := (e.collections γ).property
  have hfwd : ∀ g (hg : g ∈ memberList γ.val),
      (e.words ⟨g, hγ.2 g hg⟩).val ∈ memberList (e.collections γ).val :=
    fun g hg => (e.members γ ⟨g, hγ.2 g hg⟩).mp hg
  have hbwd : ∀ h ∈ memberList (e.collections γ).val,
      ∃ g : retainedWords d B (min d.cap d'.cap),
        g.val ∈ memberList γ.val ∧ (e.words g).val = h := by
    intro h hh
    have he : (e.words (e.words.symm ⟨h, hγ'.2 h hh⟩)).val = h := by
      rw [MeasurableEquiv.apply_symm_apply]
    exact ⟨_, (e.members γ _).mpr (by rw [he]; exact hh), he⟩
  have hcap : min d.cap d'.cap ≤ d.cap := min_le_left _ _
  have hcap' : min d.cap d'.cap ≤ d'.cap := min_le_right _ _
  have hv : Hist.Collection.Valid d.cap γ.val :=
    ⟨fun j g h => ⟨⟨(hγ.1.1 j g h).1.1, (hγ.1.1 j g h).1.2.1, (hγ.1.1 j g h).1.2.2.1,
      (hγ.1.1 j g h).1.2.2.2.trans hcap⟩, (hγ.1.1 j g h).2⟩, hγ.1.2⟩
  have hv' : Hist.Collection.Valid d'.cap (e.collections γ).val :=
    ⟨fun j g h => ⟨⟨(hγ'.1.1 j g h).1.1, (hγ'.1.1 j g h).1.2.1, (hγ'.1.1 j g h).1.2.2.1,
      (hγ'.1.1 j g h).1.2.2.2.trans hcap'⟩, (hγ'.1.1 j g h).2⟩, hγ'.1.2⟩
  refine ⟨⟨fun ha => ⟨hr', hv', fun h hh => ?_⟩, fun ha => ⟨hr, hv, fun g hg => ?_⟩⟩, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := hbwd h hh
    have h1 := ha.2.2 g.val hg
    exact ⟨fun hc => h1.1 ((hFF g).mpr hc), e.weight g r r' hag ▸ h1.2⟩
  · have h1 := ha.2.2 _ (hfwd g hg)
    exact ⟨fun hc => h1.1 ((hFF ⟨g, hγ.2 g hg⟩).mp hc),
      (e.weight ⟨g, hγ.2 g hg⟩ r r' hag).symm ▸ h1.2⟩
  · classical
    rw [← List.prod_toFinset _ (memberList_nodup d hγ.1),
      ← List.prod_toFinset _ (memberList_nodup d' hγ'.1)]
    refine Finset.prod_bij
      (fun g hg => (e.words ⟨g, hγ.2 g (List.mem_toFinset.mp hg)⟩).val)
      (fun g hg => List.mem_toFinset.mpr (hfwd g (List.mem_toFinset.mp hg)))
      (fun g hg g' hg' h => ?_) (fun h hh => ?_) (fun g hg => ?_)
    · exact congrArg Subtype.val (e.words.injective (Subtype.ext h))
    · obtain ⟨g, hg, rfl⟩ := hbwd h (List.mem_toFinset.mp hh)
      exact ⟨g.val, List.mem_toFinset.mpr hg, rfl⟩
    · exact e.weight ⟨g, hγ.2 g (List.mem_toFinset.mp hg)⟩ r r' hag

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The matched energies bound the change of the exponent for an active collection whose
members stay near one site. -/
theorem exponent_retained (e : RetainedMatch d d' p B B') {C : ℝ} {P sStar : ℕ} {α : ℝ}
    (hme : MatchedEnergy d d' p C P α sStar) (hb : d'.b = d.b) (hb0 : 0 ≤ d.b)
    (hC : 0 ≤ C) (hloc : ∀ j, (d.rules j).Local) (hloc' : ∀ j, (d'.rules j).Local)
    (hinv : ∀ r ∈ d.chart, ∀ γ : d.Collection, Hist.Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Hist.Collection.undo γ r ∈ d.chart)
    (hinv' : ∀ r ∈ d'.chart, ∀ γ : d'.Collection, Hist.Collection.Valid d'.cap γ →
      (∀ g ∈ memberList γ, r ∈ d'.closedSupport g) → Hist.Collection.undo γ r ∈ d'.chart)
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (hag : p.agree r r') (γ : retainedCollections d B (min d.cap d'.cap))
    {F : Set d.Word} {F' : Set d'.Word} (ha : d.active F r γ.val)
    (ha' : d'.active F' r' (e.collections γ).val)
    {N : Finset (Site R R)} {N' : Finset (Site R' R')} (s : ℕ) (hs : sStar ≤ s)
    (hN : ∀ g ∈ memberList γ.val, g.sites ⊆ N)
    (hN' : ∀ g ∈ memberList (e.collections γ).val, g.sites ⊆ N')
    (hNA : Compact.neighbourhood N s ⊆ Compact.neighbourhood A l)
    (hNA' : Compact.neighbourhood N' s ⊆ Compact.neighbourhood A' l) :
    |d.exponent r γ.val - d'.exponent r' (e.collections γ).val| ≤
      d.b * (C * d.b ^ P * N.card * Real.exp (-α * s)) := by
  classical
  have hγ := γ.property
  have hγ' := (e.collections γ).property
  set S : Finset (Site R R) := (memberList γ.val).toFinset.biUnion fun g => g.sites with hS
  set S' : Finset (Site R' R') :=
    (memberList (e.collections γ).val).toFinset.biUnion fun g => g.sites with hS'
  have hmem : ∀ z : Site R R, z ∈ S ↔ ∃ g ∈ memberList γ.val, z ∈ g.sites := by
    intro z
    simp only [hS, Finset.mem_biUnion, List.mem_toFinset]
  have hmem' : ∀ z : Site R' R',
      z ∈ S' ↔ ∃ g ∈ memberList (e.collections γ).val, z ∈ g.sites := by
    intro z
    simp only [hS', Finset.mem_biUnion, List.mem_toFinset]
  have hSN : S ⊆ N := fun z hz => by
    obtain ⟨g, hg, hzg⟩ := (hmem z).mp hz
    exact hN g hg hzg
  have hSN' : S' ⊆ N' := fun z hz => by
    obtain ⟨g, hg, hzg⟩ := (hmem' z).mp hz
    exact hN' g hg hzg
  have hmono : ∀ {T : ℕ} [NeZero T] (U V : Finset (Site T T)), U ⊆ V →
      Compact.neighbourhood U s ⊆ Compact.neighbourhood V s := by
    intro T _ U V h x hx
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
    exact mem_nbhd.mpr ⟨y, h hy, hd⟩
  have hmatch : ∀ z : Compact.neighbourhood A l, z.val ∈ S ↔ (m.equiv z).val ∈ S' := by
    intro z
    rw [hmem, hmem']
    constructor
    · rintro ⟨g, hg, hz⟩
      let gr : retainedWords d B (min d.cap d'.cap) := ⟨g, hγ.2 g hg⟩
      exact ⟨(e.words gr).val, (e.members γ gr).mp hg, (e.sites gr z).mp hz⟩
    · rintro ⟨h, hh, hz⟩
      have he : (e.words (e.words.symm ⟨h, hγ'.2 h hh⟩)).val = h := by
        rw [MeasurableEquiv.apply_symm_apply]
      refine ⟨_, (e.members γ (e.words.symm ⟨h, hγ'.2 h hh⟩)).mpr (by rw [he]; exact hh), ?_⟩
      exact (e.sites _ z).mpr (by rw [he]; exact hz)
  have hr1 : Hist.Collection.undo γ.val r ∈ d.chart :=
    hinv r hr γ.val ha.2.1 fun g hg => subset_closure (ha.2.2 g hg).2
  have hr1' : Hist.Collection.undo (e.collections γ).val r' ∈ d'.chart :=
    hinv' r' hr' _ ha'.2.1 fun g hg => subset_closure (ha'.2.2 g hg).2
  have h01 : d.Agree (Finset.univ \ S) r (Hist.Collection.undo γ.val r) := by
    intro z hz
    refine agree_undo d hloc ha.2.1 r z fun g hg hc => (Finset.mem_sdiff.mp hz).2 ?_
    exact (hmem _).mpr ⟨g, hg, hc⟩
  have h01' : d'.Agree (Finset.univ \ S') r'
      (Hist.Collection.undo (e.collections γ).val r') := by
    intro z hz
    refine agree_undo d' hloc' ha'.2.1 r' z fun g hg hc => (Finset.mem_sdiff.mp hz).2 ?_
    exact (hmem' _).mpr ⟨g, hg, hc⟩
  have h := hme S S' s hs ((hmono S N hSN).trans hNA) ((hmono S' N' hSN').trans hNA') hmatch
    r hr _ hr1 r' hr' _ hr1' h01 h01' hag (e.undo γ r r' hag)
  have he : d.exponent r γ.val - d'.exponent r' (e.collections γ).val =
      -d.b * ((d.energy (Hist.Collection.undo γ.val r) - d.energy r) -
        (d'.energy (Hist.Collection.undo (e.collections γ).val r') - d'.energy r')) := by
    unfold StepData.exponent
    rw [hb]
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg hb0]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hb0
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg hC (pow_nonneg hb0 _))) (Real.exp_pos _).le
  exact_mod_cast Finset.card_le_card hSN

end

end SigmaModel.HistoryMatchedIncrement
