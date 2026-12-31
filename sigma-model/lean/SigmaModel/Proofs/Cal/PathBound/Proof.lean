module

public import SigmaModel.Statements.Cal.SimulatorSteps
import SigmaModel.Proofs.Cal.PathBound.FailureUnion
import SigmaModel.Proofs.Cal.PathBound.Geometry
import SigmaModel.Proofs.Cal.PathBound.Scales
import SigmaModel.Proofs.Cal.PathBound.SimulatorLaw
import SigmaModel.Proofs.Hist.PrefixEndpoints.Transfer

/-! # `CalPathBound`, P2:L4636–4642 -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPathBound

open Compact Hist

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}
  {G : Cal.Simulator d}

private abbrev Coupled (d : StepData X Y (Site R R) J n) :=
  (State X Y n × State X Y n) × Cal.Seeds d

private def mismatch (G : Cal.Simulator d) (S T : Finset J)
    (A : Finset (Site R R)) (s : ℕ) : Set (Coupled d) :=
  {z | d.Agree (Compact.neighbourhood A s) z.1.1 z.1.2 ∧
    ¬ d.Agree A (Cal.simOutput d G S z.1.1 z.2) (Cal.simOutput d G T z.1.2 z.2)}

private def jointFailures (G : Cal.Simulator d) (S T : Finset J) (z : Coupled d) : Finset J :=
  (G S (z.1.1, z.2)).1.failures ∪ (G T (z.1.2, z.2)).1.failures

omit [DecidableEq X] [DecidableEq Y] in
private theorem measurableSet_mismatch (h : ∀ j, (d.rules j).Normalized) (hG : G.Valid d)
    (S T : Finset J) (A : Finset (Site R R)) (s : ℕ) :
    MeasurableSet (mismatch G S T A s) :=
  (measurableSet_agree (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) _).inter
    (measurableSet_agree
      ((measurable_simOutput h hG S).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      ((measurable_simOutput h hG T).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) A).compl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem measurableSet_jointFailures (hG : G.Valid d) (S T I : Finset J) :
    MeasurableSet {z | I ⊆ jointFailures G S T z} := by
  classical
  have he : {z | I ⊆ jointFailures G S T z} = ⋂ j : I,
      ({z : Coupled d | j.val ∈ (G S (z.1.1, z.2)).1.failures} ∪
       {z : Coupled d | j.val ∈ (G T (z.1.2, z.2)).1.failures}) := by
    ext z
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h j => Finset.mem_union.mp (h j.property),
      fun h _ hj => Finset.mem_union.mpr (h ⟨_, hj⟩)⟩
  rw [he]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_label_failure ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      hG S j).union
      (measurableSet_label_failure ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        hG T j)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem joint_failure_le {μ : Measure (State X Y n × State X Y n)}
    [IsFiniteMeasure μ] (h : ∀ j, (d.rules j).Normalized) (hG : G.Valid d)
    (hm₁ : μ.map Prod.fst = d.input) (hm₂ : μ.map Prod.snd = d.input) {a : ℝ} (ha : 0 ≤ a)
    (count : ∀ S I : Finset J, I ⊆ S → (d.restrictedRunLaw S ∅).real
      {z | I ⊆ z.2.1.failures} ≤ Real.exp (-a * I.card))
    (S T I : Finset J) :
    (μ.prod (Cal.seedLaw d)).real {z | I ⊆ jointFailures G S T z} ≤
      (2 * Real.exp (-(a / 2))) ^ I.card := by
  have := seed_probability h
  have hmarg {f : State X Y n × State X Y n → State X Y n} (hf : Measurable f)
      (hm : μ.map f = d.input) :
      (μ.prod (Cal.seedLaw d)).map (Prod.map f id) = d.input.prod (Cal.seedLaw d) := by
    rw [← Measure.map_prod_map μ (Cal.seedLaw d) hf measurable_id, hm, Measure.map_id]
  exact measureReal_subset_union_le
    (fun z : Coupled d => (G S (z.1.1, z.2)).1.failures)
    (fun z : Coupled d => (G T (z.1.2, z.2)).1.failures) ha
    (simulator_failure_le ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      (hmarg measurable_fst hm₁) h hG S (count S))
    (simulator_failure_le ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      (hmarg measurable_snd hm₂) h hG T (count T)) I

omit [DecidableEq X] [DecidableEq Y] in
private theorem mismatch_mono_ae {μ : Measure (State X Y n × State X Y n)}
    {S T : Finset J} {A : Finset (Site R R)} {s : ℕ} [IsProbabilityMeasure (Cal.seedLaw d)]
    (hw : Measurable d.inWeight)
    (hm₁ : μ.map Prod.fst = d.input) (hm₂ : μ.map Prod.snd = d.input)
    (hG : G.Valid d) (he : MeasurableSet (mismatch G S T A s))
    (Q : Finset (Finset J))
    (hcover : ∀ r r' : State X Y n, 0 < d.inWeight r → 0 < d.inWeight r' →
      ∀ᵐ u ∂Cal.seedLaw d, ((r, r'), u) ∈ mismatch G S T A s →
        ∃ I ∈ Q, I ⊆ jointFailures G S T ((r, r'), u)) :
    mismatch G S T A s ≤ᵐ[μ.prod (Cal.seedLaw d)]
      ⋃ I ∈ Q, {z | I ⊆ jointFailures G S T z} := by
  have hm : MeasurableSet (⋃ I ∈ Q, {z | I ⊆ jointFailures G S T z}) :=
    Q.measurableSet_biUnion fun I _ => measurableSet_jointFailures hG S T I
  have hm' : MeasurableSet {z | z ∈ mismatch G S T A s →
      z ∈ ⋃ I ∈ Q, {z | I ⊆ jointFailures G S T z}} := by
    convert he.compl.union hm using 1
    ext z
    simp [imp_iff_not_or]
  apply (Measure.ae_prod_iff_ae_ae hm').mpr
  have hpos₁ : ∀ᵐ r ∂μ, 0 < d.inWeight r.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hm₁ ▸ ae_inWeight_pos hw)
  have hpos₂ : ∀ᵐ r ∂μ, 0 < d.inWeight r.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hm₂ ▸ ae_inWeight_pos hw)
  filter_upwards [hpos₁, hpos₂] with r hr₁ hr₂
  obtain ⟨r, r'⟩ := r
  filter_upwards [hcover r r' hr₁ hr₂] with u hu hz
  obtain ⟨I, hI, hi⟩ := hu hz
  exact Set.mem_iUnion₂.mpr ⟨I, hI, by simpa only [Set.mem_ofPred_eq] using hi⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem radius_bound (hp : RuleProperties d C P c₀ cPath) (hG : G.Valid d)
    (hspread : G.Spreads d) {a : ℝ} (ha : 0 < a)
    (hq : 0 < patchRadius d C P) (hqb : (patchRadius d C P : ℝ) ≤ d.b)
    (hK : 2 * (labelBound d C P : ℝ) ≤ a * d.b / 4)
    (count : ∀ S I : Finset J, I ⊆ S → (d.restrictedRunLaw S ∅).real
      {z | I ⊆ z.2.1.failures} ≤ Real.exp (-(a * d.b) * I.card))
    (S T : Finset J) (A : Finset (Site R R)) (s : ℕ)
    (hsel : ∀ j ∈ Cal.selectNear d A s, j ∈ S ↔ j ∈ T)
    {μ : Measure (State X Y n × State X Y n)} [IsProbabilityMeasure μ]
    (hm₁ : μ.map Prod.fst = d.input) (hm₂ : μ.map Prod.snd = d.input) :
    MeasurableSet (mismatch G S T A s) ∧
      (μ.prod (Cal.seedLaw d)).real (mismatch G S T A s) ≤ A.card * Real.exp (-(a / 32) * s) := by
  classical
  have := seed_probability hp.normalized
  have he := measurableSet_mismatch hp.normalized hG S T A s
  refine ⟨he, ?_⟩
  let m := s / (8 * patchRadius d C P)
  let K := labelBound d C P
  let ν := μ.prod (Cal.seedLaw d)
  let w := 2 * Real.exp (-(a * d.b / 2))
  obtain ⟨Q, hQ, hcard, hfamily⟩ := exists_path_family hp A s
  have hw := HistoryPrefixEndpoints.measurable_inWeight hp
  have hcover := mismatch_mono_ae hw hm₁ hm₂ hG he Q (by
    intro r r' hr hr'
    filter_upwards [hspread r r' hr hr'] with u hu hz
    have hA : d.Agree A r r' := fun x hx => hz.1 x (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, d.blockOf x, hx, by simp [siteDist]⟩)
    exact hfamily r r' S T (jointFailures G S T ((r, r'), u)) hz.1 hsel
      (hu S T A hA hz.2))
  have hqcard : (Q.card : ℝ) ≤ A.card * (K : ℝ) ^ (m + 1) := by exact_mod_cast hQ
  calc
    ν.real (mismatch G S T A s) ≤ ν.real (⋃ I ∈ Q, {z | I ⊆ jointFailures G S T z}) :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hcover)
    _ ≤ ∑ I ∈ Q, ν.real {z | I ⊆ jointFailures G S T z} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _I ∈ Q, w ^ (m + 1) := by
      refine Finset.sum_le_sum fun I hI => ?_
      rw [← hcard I hI]
      exact joint_failure_le hp.normalized hG hm₁ hm₂
        (mul_nonneg ha.le (zero_le_one.trans hp.positive.2.1)) count S T I
    _ = (Q.card : ℝ) * w ^ (m + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A.card : ℝ) * (K : ℝ) ^ (m + 1) * w ^ (m + 1) :=
      mul_le_mul_of_nonneg_right hqcard (by positivity)
    _ = A.card * ((K : ℝ) * w) ^ (m + 1) := by rw [mul_pow (K : ℝ) w, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (path_factor_le ha hq hqb hK) (Nat.cast_nonneg _)

/-- The two-run path estimate from the restricted single-run failure count. -/
theorem proof_of (count : CalFailureCount.Stmt) : CalPathBound.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨a, b₁, ha, hb₁, hcount⟩ := count n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨b₂, _, hscale⟩ := exists_strength_threshold hC ha P
  refine ⟨1, a / 32, max b₁ b₂, one_pos, by positivity, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hp hs ho G hG hspread S T A s _ hsel μ hμ hm₁ hm₂
  obtain ⟨hq, hqb, hK⟩ := hscale d.b ((le_max_right _ _).trans hb)
  have hc : ∀ S I : Finset J, I ⊆ S → (d.restrictedRunLaw S ∅).real
      {z | I ⊆ z.2.1.failures} ≤ Real.exp (-(a * d.b) * I.card) := by
    intro S I hI
    have h := (hcount R hR X Y J d ((le_max_left _ _).trans hb) hp hs ho S I hI).2.2
    simpa only [neg_mul] using h
  simpa only [one_mul, mismatch] using
    radius_bound hp hG hspread ha hq hqb hK hc S T A s hsel hm₁ hm₂

end

end SigmaModel.CalPathBound
