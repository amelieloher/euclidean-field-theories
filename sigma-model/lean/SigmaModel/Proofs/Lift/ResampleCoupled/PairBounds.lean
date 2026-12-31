module

public import SigmaModel.Proofs.Lift.ResampleCoupled.PairHistory

/-! Expected maximum chord and the exceptional probability under one history step
(L3830–L3844). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled.PairData

variable {n J j : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {A : ℕ → ℝ} [IsProbabilityMeasure (sphUnif n)]
  {H : HistorySetup n J X g b β A} {hj : j ≤ J} (P : PairData H j hj)

local notation "G" => g j
local notation "Z" => X.Grp j
local notation "Z'" => X.Grp (j + 1)
local notation "Q" => Config Z n
local notation "Q'" => Config Z' n
local notation "Pair" => X.LocHistory j n × X.LocHistory j n

/-- The affected labels contain every disagreement at the terminal level. -/
@[expose] def supported (S : Finset Z) : Prop :=
  ∀ᵐ p ∂P.law, ∀ x ∉ S, (lastPair X j p).1 x = (lastPair X j p).2 x

/-- The expected last-level maximum chord, in the nonnegative integral. -/
@[expose] noncomputable def expectedChord : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (maxChord (lastPair X j p) : ℝ) ∂P.law

omit [IsProbabilityMeasure (sphUnif n)] in
theorem chord_measurable : Measurable (fun p : Pair => ENNReal.ofReal
    (maxChord (lastPair X j p) : ℝ)) :=
  (measurable_subtype_coe.comp (measurable_maxChord.comp
    (measurable_lastPair X j))).ennreal_ofReal

omit [IsProbabilityMeasure (sphUnif n)] in
/-- The last-level law of the first history. -/
theorem last_fst :
    P.law.map (fun p => p.1 (Fin.last j)) = X.locMarginal g b β j := by
  have hm := (LocHistoryMarginals.proof n H.hn g A b β j X
    (fun k hk => H.compatible k (hk.trans_le hj))
    (fun k hk => H.regular k (hk.trans_le hj))).2 (Fin.last j)
  change P.law.map ((fun p : X.LocHistory j n => p (Fin.last j)) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply _) measurable_fst, P.fst_eq]
  exact hm.2.2.2

omit [IsProbabilityMeasure (sphUnif n)] in
/-- The last-level law of the second history. -/
theorem last_snd :
    P.law.map (fun p => p.2 (Fin.last j)) = X.locMarginal g b β j := by
  have hm := (LocHistoryMarginals.proof n H.hn g A b β j X
    (fun k hk => H.compatible k (hk.trans_le hj))
    (fun k hk => H.regular k (hk.trans_le hj))).2 (Fin.last j)
  change P.law.map ((fun p : X.LocHistory j n => p (Fin.last j)) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply _) measurable_snd, P.snd_eq]
  exact hm.2.2.2

open Classical in
/-- The bonds examined by the length tests. -/
noncomputable def testEdges (T : Finset Z') : Finset (EdgeOf Z) :=
  T.biUnion (blockEdges X G j)

open Classical in
theorem testEdges_card (T : Finset Z') :
    (testEdges (X := X) (g := g) (j := j) T).card ≤ T.card * (2 * (G).block.card) := by
  unfold testEdges
  calc
    _ ≤ ∑ Y ∈ T, (blockEdges X G j Y).card := Finset.card_biUnion_le
    _ ≤ ∑ _Y ∈ T, 2 * (G).block.card :=
      Finset.sum_le_sum fun Y _ => blockEdges_card X G j Y
    _ = _ := by simp

/-- A failed bond test in either copy. -/
@[expose] def badEdges (T : Finset Z') (δ : ℝ) : Set Pair :=
  {p | ∃ e ∈ testEdges (X := X) (g := g) (j := j) T,
    δ < ‖(X.per j).diff (p.1 (Fin.last j)) e‖ ∨
    δ < ‖(X.per j).diff (p.2 (Fin.last j)) e‖}

omit [IsProbabilityMeasure (sphUnif n)] in
private theorem bond_event_measurable (e : EdgeOf Z) (δ : ℝ) :
    MeasurableSet {q : Q | δ < ‖(X.per j).diff q e‖} := by
  have hm : Measurable (fun q : Q => (X.per j).diff q e) :=
    (measurable_subtype_coe.comp (measurable_pi_apply _)).sub
      (measurable_subtype_coe.comp (measurable_pi_apply _))
  exact measurableSet_lt measurable_const hm.norm

omit [IsProbabilityMeasure (sphUnif n)] in
theorem badEdges_measurable (T : Finset Z') (δ : ℝ) :
    MeasurableSet (badEdges (X := X) (g := g) (j := j) (n := n) T δ) := by
  classical
  let E (e : EdgeOf Z) : Set Q := {q | δ < ‖(X.per j).diff q e‖}
  have he : badEdges (X := X) (g := g) (j := j) (n := n) T δ =
      ⋃ e ∈ testEdges (X := X) (g := g) (j := j) T,
      ((fun p : Pair => p.1 (Fin.last j)) ⁻¹' E e ∪
        (fun p : Pair => p.2 (Fin.last j)) ⁻¹' E e) := by ext p; simp [badEdges, E]
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun e _ =>
    (((measurable_pi_apply (Fin.last j)).comp measurable_fst)
      (bond_event_measurable e δ)).union
      (((measurable_pi_apply (Fin.last j)).comp measurable_snd)
        (bond_event_measurable e δ))

omit [IsProbabilityMeasure (sphUnif n)] in
/-- The union bound uses only the two single-level marginals. -/
theorem badEdges_le (T : Finset Z') (δ : ℝ) (ε : ℝ≥0∞)
    (htail : ∀ e : EdgeOf Z,
      (X.locMarginal (n := n) g b β j) {q | δ < ‖(X.per j).diff q e‖} ≤ ε) :
    P.law (badEdges (X := X) (g := g) (j := j) (n := n) T δ) ≤
      (T.card * (4 * (G).block.card) : ℕ) * ε := by
  classical
  let E (e : EdgeOf Z) : Set Q := {q | δ < ‖(X.per j).diff q e‖}
  let U (e : EdgeOf Z) : Set Pair :=
    (fun p => p.1 (Fin.last j)) ⁻¹' E e ∪ (fun p => p.2 (Fin.last j)) ⁻¹' E e
  have he : badEdges (X := X) (g := g) (j := j) (n := n) T δ =
      ⋃ e ∈ testEdges (X := X) (g := g) (j := j) T, U e := by
    ext p
    simp [badEdges,U,E]
  have h1 (e : EdgeOf Z) :
      P.law ((fun p : Pair => p.1 (Fin.last j)) ⁻¹' E e) ≤ ε := by
    have hm : Measurable (fun p : Pair => p.1 (Fin.last j)) :=
      (measurable_pi_apply _).comp measurable_fst
    rw [← Measure.map_apply hm (bond_event_measurable e δ), P.last_fst]
    exact htail e
  have h2 (e : EdgeOf Z) :
      P.law ((fun p : Pair => p.2 (Fin.last j)) ⁻¹' E e) ≤ ε := by
    have hm : Measurable (fun p : Pair => p.2 (Fin.last j)) :=
      (measurable_pi_apply _).comp measurable_snd
    rw [← Measure.map_apply hm (bond_event_measurable e δ), P.last_snd]
    exact htail e
  rw [he]
  calc
    _ ≤ ∑ e ∈ testEdges (X := X) (g := g) (j := j) T, P.law (U e) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ testEdges (X := X) (g := g) (j := j) T, (ε + ε) := by
      apply Finset.sum_le_sum
      intro e _
      exact (measure_union_le _ _).trans (add_le_add (h1 e) (h2 e))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← two_mul, ← mul_assoc]
      gcongr
      exact_mod_cast (show (testEdges (X := X) (g := g) (j := j) T).card * 2 ≤
        T.card * (4 * (G).block.card) by
        have h := Nat.mul_le_mul_right 2 (testEdges_card (X := X) (g := g) (j := j) T)
        convert h using 1; ring)

include H in
omit [IsProbabilityMeasure (sphUnif n)] in
theorem lengthTest_of_good (h : j < J) (T : Finset Z') (δ : ℝ)
    (hδ : 0 ≤ δ) (hs : A 0 * (G).side * δ ≤ 1/4) (p : Pair)
    (hp : p ∉ badEdges (X := X) (g := g) (j := j) (n := n) T δ) :
    lengthTest X G j T (lastPair X j p) := by
  classical
  unfold lengthTest
  intro Y hY
  constructor
  · apply block_mean_length X G j (H.regular j h).1 Y _ δ hδ _ hs
    intro e he
    by_contra! hh
    exact hp ⟨e, Finset.mem_biUnion.mpr ⟨Y,hY,he⟩, Or.inl hh⟩
  · apply block_mean_length X G j (H.regular j h).1 Y _ δ hδ _ hs
    intro e he
    by_contra! hh
    exact hp ⟨e, Finset.mem_biUnion.mpr ⟨Y,hY,he⟩, Or.inr hh⟩

open Classical in
/-- The support propagates by the image under the parent map. -/
theorem append_supported (h : j < J) (K : BlockCoupling n G (b j))
    (S : Finset Z) (hs : P.supported S) :
    (P.append h K).supported
      (S.image (parent X G j (H.regular j h).1.lawful (H.compatible j h))) := by
  let κ := coupledTransition X G j K.kernel
  let η := κ.comap (lastPair X j) (measurable_lastPair X j)
  let T := S.image (parent X G j (H.regular j h).1.lawful (H.compatible j h))
  unfold supported
  rw [append_apply, appendLaw]
  have hset : MeasurableSet {p : X.LocHistory (j+1) n × X.LocHistory (j+1) n |
      ∀ x ∉ T, (lastPair X (j+1) p).1 x = (lastPair X (j+1) p).2 x} := by
    rw [show {p : X.LocHistory (j+1) n × X.LocHistory (j+1) n |
      ∀ x ∉ T, (lastPair X (j+1) p).1 x = (lastPair X (j+1) p).2 x} =
      ⋂ x : Z', {p | x ∉ T → (lastPair X (j+1) p).1 x = (lastPair X (j+1) p).2 x}
      from by ext p; simp]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : x ∈ T
    · simp [hx]
    · simp only [hx, not_false_eq_true, true_implies]
      exact measurableSet_eq_fun
        ((measurable_pi_apply x).comp (measurable_lastPair X _).fst)
        ((measurable_pi_apply x).comp (measurable_lastPair X _).snd)
  apply (ae_map_iff (measurable_appendPair X j).aemeasurable hset).mpr
  apply Measure.ae_compProd_of_ae_ae ((measurable_appendPair X j) hset)
  filter_upwards [hs] with p hp
  have he := coupled_support X G j K (H.regular j h).1.lawful (H.compatible j h)
    S (lastPair X j p) hp
  simpa only [Kernel.comap_apply, appendPair, lastPair, Fin.snoc_last] using he

theorem expectedChord_append (h : j < J) (K : BlockCoupling n G (b j)) :
    (P.append h K).expectedChord =
      ∫⁻ p, ∫⁻ z, ENNReal.ofReal (maxChord z : ℝ)
        ∂coupledTransition X G j K.kernel (lastPair X j p) ∂P.law := by
  rw [expectedChord, append_apply, appendLaw,
    lintegral_map chord_measurable (measurable_appendPair X j)]
  have hm : Measurable (fun z : Pair × (Q' × Q') =>
      ENNReal.ofReal (maxChord (lastPair X (j+1) (appendPair X j z)) : ℝ)) :=
    chord_measurable.comp (measurable_appendPair X j)
  rw [Measure.lintegral_compProd hm]
  simp only [Kernel.comap_apply, lastPair, appendPair, Fin.snoc_last]

open Classical in
/-- The expectation contracts by one half, up to twice the probability of failed tests. -/
theorem append_contract (h : j < J) (K : BlockCoupling n G (b j))
    (S : Finset Z) (hS : S.card ≤ 18) (hs : P.supported S)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : A 0 * (G).side * δ ≤ 1 / 4)
    (hrot : ∀ q q' d, 0 ≤ d → (∀ x, ‖(q x : Amb n) - q' x‖ ≤ d) →
      Nat.card {x : (G).block // q x ≠ q' x} ≤ 18 →
      3 / 4 ≤ ‖liftBlockMean G q‖ → 3 / 4 ≤ ‖liftBlockMean G q'‖ →
      ∀ᵐ z ∂K.kernel (q,q'), ‖(z.1 : Amb n) - z.2‖ ≤ (1/2 : ℝ) * d) :
    (P.append h K).expectedChord ≤ (1 / 2 : ℝ≥0∞) * P.expectedChord +
      2 * P.law (badEdges (X := X) (g := g) (j := j) (n := n)
        (S.image (parent X G j (H.regular j h).1.lawful (H.compatible j h))) δ) := by
  let T := S.image (parent X G j (H.regular j h).1.lawful (H.compatible j h))
  let B := badEdges (X := X) (g := g) (j := j) (n := n) T δ
  let C (p : Pair) := ENNReal.ofReal (maxChord (lastPair X j p) : ℝ)
  have hB := badEdges_measurable (X := X) (g := g) (j := j) (n := n) T δ
  rw [expectedChord_append]
  calc
    _ ≤ ∫⁻ p, (1/2 : ℝ≥0∞) * C p + B.indicator (fun _ => 2) p ∂P.law := by
      apply lintegral_mono_ae
      filter_upwards [hs] with p hp
      by_cases hbad : p ∈ B
      · rw [Set.indicator_of_mem hbad]
        calc
          _ ≤ ∫⁻ _z, (2 : ℝ≥0∞) ∂coupledTransition X G j K.kernel (lastPair X j p) :=
            lintegral_mono fun z => by simpa using ENNReal.ofReal_le_ofReal (maxChord_le_two z)
          _ ≤ _ := by simp
      · rw [Set.indicator_of_notMem hbad, add_zero]
        have hg := lengthTest_of_good (H := H) h T δ hδ hsmall p hbad
        have ha := coupled_contract X G j K (H.regular j h).1.lawful (H.compatible j h)
          S hS (1/2) (by norm_num) hrot (lastPair X j p) hp hg
        calc
          _ ≤ ∫⁻ _z, ENNReal.ofReal ((1/2 : ℝ) * (maxChord (lastPair X j p) : ℝ))
                ∂coupledTransition X G j K.kernel (lastPair X j p) :=
            lintegral_mono_ae (ha.mono fun z hz => ENNReal.ofReal_le_ofReal hz)
          _ = _ := by simp [C]
    _ = _ := by
      have hC : Measurable C := chord_measurable
      have hm : Measurable (fun p : Pair => (1/2:ℝ≥0∞) * C p) := measurable_const.mul hC
      change _ = (1/2:ℝ≥0∞) * (∫⁻ p, C p ∂P.law) + 2 * P.law B
      have hB' : MeasurableSet B := hB
      rw [lintegral_add_left hm, lintegral_const_mul _ hC, lintegral_indicator hB']
      simp

/-- Disagreement at any history level at or above k. -/
@[expose] def disagreement (k : ℕ) : Set Pair :=
  {p | ∃ i : Fin (j+1), k ≤ i.val ∧ p.1 i ≠ p.2 i}

omit [IsProbabilityMeasure (sphUnif n)] in
theorem disagreement_measurable (k : ℕ) :
    MeasurableSet (disagreement (X := X) (j := j) (n := n) k) := by
  rw [show disagreement (X := X) (j := j) (n := n) k =
    ⋃ i : Fin (j+1), {p : Pair | k ≤ i.val ∧ p.1 i ≠ p.2 i} from by ext p; simp [disagreement]]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hi : k ≤ i.val
  · simp only [hi, true_and, ne_eq]
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).compl
  · simp [hi]

omit [IsProbabilityMeasure (sphUnif n)] in
theorem disagreement_last :
    disagreement (X := X) (j := j) (n := n) j =
      {p | (lastPair X j p).1 ≠ (lastPair X j p).2} := by
  ext p
  constructor
  · rintro ⟨i, hi, he⟩
    have heq : i = Fin.last j := Fin.ext (show i.val = j by omega)
    change p.1 (Fin.last j) ≠ p.2 (Fin.last j)
    rw [heq] at he
    exact he
  · intro he
    exact ⟨Fin.last j, le_rfl, he⟩

/-- The probability of disagreement at the new level is the average of the one-step
disagreement probabilities. -/
theorem append_last_disagreement (h : j < J) (K : BlockCoupling n G (b j)) :
    (P.append h K).law (disagreement (X := X) (j := j+1) (n := n) (j+1)) =
      ∫⁻ p, coupledTransition X G j K.kernel (lastPair X j p) {z | z.1 ≠ z.2} ∂P.law := by
  rw [append_apply, appendLaw, Measure.map_apply (measurable_appendPair X j)
    (disagreement_measurable (j+1)), Measure.compProd_apply
      ((measurable_appendPair X j) (disagreement_measurable (j+1)))]
  refine lintegral_congr fun p => ?_
  rw [Kernel.comap_apply]
  congr 1
  ext z
  simp only [Set.mem_preimage, disagreement_last, Set.mem_ofPred_eq, lastPair,
    appendPair, Fin.snoc_last]

open Classical in
/-- The maximal coupling succeeds except for the length-test probability and the
scaled expected chord. -/
theorem append_merge (h : j < J) (K : BlockCoupling n G (b j))
    (S : Finset Z) (hS : S.card ≤ 18) (hs : P.supported S)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : A 0 * (G).side * δ ≤ 1 / 4)
    (c : ℝ) (hc : 0 ≤ c)
    (hmax : ∀ q q' d, 0 ≤ d → (∀ x, ‖(q x : Amb n) - q' x‖ ≤ d) →
      Nat.card {x : (G).block // q x ≠ q' x} ≤ 18 →
      3 / 4 ≤ ‖liftBlockMean G q‖ → 3 / 4 ≤ ‖liftBlockMean G q'‖ →
      K.kernel (q,q') {z | z.1 ≠ z.2} ≤ ENNReal.ofReal (c * d)) :
    (P.append h K).law (disagreement (X := X) (j := j+1) (n := n) (j+1)) ≤
      ENNReal.ofReal (18*c) * P.expectedChord +
      P.law (badEdges (X := X) (g := g) (j := j) (n := n)
        (S.image (parent X G j (H.regular j h).1.lawful (H.compatible j h))) δ) := by
  let T := S.image (parent X G j (H.regular j h).1.lawful (H.compatible j h))
  let B := badEdges (X := X) (g := g) (j := j) (n := n) T δ
  let C (p : Pair) := ENNReal.ofReal (maxChord (lastPair X j p) : ℝ)
  have hB := badEdges_measurable (X := X) (g := g) (j := j) (n := n) T δ
  rw [append_last_disagreement]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (18*c) * C p + B.indicator (fun _ => 1) p ∂P.law := by
      apply lintegral_mono_ae
      filter_upwards [hs] with p hp
      by_cases hbad : p ∈ B
      · rw [Set.indicator_of_mem hbad]
        exact (measure_mono (Set.subset_univ _)).trans (by simp)
      · rw [Set.indicator_of_notMem hbad, add_zero, ← ENNReal.ofReal_mul (by positivity)]
        exact coupled_merge X G j K (H.regular j h).1.lawful (H.compatible j h)
          S hS c hc hmax _ hp (lengthTest_of_good (H := H) h T δ hδ hsmall p hbad)
    _ = _ := by
      have hC : Measurable C := chord_measurable
      have hm : Measurable (fun p : Pair => ENNReal.ofReal (18*c) * C p) :=
        measurable_const.mul hC
      change _ = ENNReal.ofReal (18*c) * (∫⁻ p, C p ∂P.law) + P.law B
      have hB' : MeasurableSet B := hB
      rw [lintegral_add_left hm, lintegral_const_mul _ hC, lintegral_indicator hB']
      simp

/-- Once equal, later levels are equal almost surely. Thus the disagreement probability
after a threshold cannot increase when a new level is appended. -/
theorem append_disagreement_le (h : j < J) (K : BlockCoupling n G (b j))
    (k : ℕ) (hk : k ≤ j) :
    (P.append h K).law (disagreement (X := X) (j := j+1) (n := n) k) ≤
      P.law (disagreement (X := X) (j := j) (n := n) k) := by
  classical
  let B := disagreement (X := X) (j := j) (n := n) k
  let B' := disagreement (X := X) (j := j+1) (n := n) k
  have hB : MeasurableSet B := disagreement_measurable k
  have hB' : MeasurableSet B' := disagreement_measurable k
  rw [append_apply, appendLaw, Measure.map_apply (measurable_appendPair X j) hB',
    Measure.compProd_apply ((measurable_appendPair X j) hB')]
  calc
    _ ≤ ∫⁻ p, B.indicator (fun _ => 1) p ∂P.law := by
      apply lintegral_mono
      intro p
      change ((coupledTransition X G j K.kernel).comap (lastPair X j)
        (measurable_lastPair X j)) p (Prod.mk p ⁻¹' appendPair X j ⁻¹' B') ≤ _
      rw [Kernel.comap_apply]
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp]
        exact (measure_mono (Set.subset_univ _)).trans (by simp)
      · rw [Set.indicator_of_notMem hp]
        refine (measure_eq_zero_iff_ae_notMem.mpr ?_).le
        have hlast : p.1 (Fin.last j) = p.2 (Fin.last j) := by
          by_contra hne
          exact hp ⟨Fin.last j, hk, hne⟩
        have he := coupled_support X G j K (H.regular j h).1.lawful (H.compatible j h)
          ∅ (lastPair X j p) (fun x _ => congrFun hlast x)
        filter_upwards [he] with z hz
        intro hn
        obtain ⟨i, hi, hne⟩ := hn
        revert hi hne
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro _ hne
          apply hne
          change Fin.snoc (α := fun k : Fin (j+2) => Config (X.Grp k) n)
            p.1 z.1 (Fin.last (j+1)) = Fin.snoc
              (α := fun k : Fin (j+2) => Config (X.Grp k) n) p.2 z.2 (Fin.last (j+1))
          simp only [Fin.snoc_last]
          funext x
          exact hz x (by simp)
        · intro hi hne
          apply hp
          refine ⟨i, hi, ?_⟩
          simpa only [appendPair, Fin.snoc_castSucc] using hne
    _ = _ := by rw [lintegral_indicator hB]; simp [B]

omit [IsProbabilityMeasure (sphUnif n)] in
theorem disagreement_mono {k l : ℕ} (h : k ≤ l) :
    disagreement (X := X) (j := j) (n := n) l ⊆ disagreement (X := X) (j := j) (n := n) k := by
  rintro p ⟨i,hi,hne⟩
  exact ⟨i,h.trans hi,hne⟩

end SigmaModel.ResampleCoupled.PairData


