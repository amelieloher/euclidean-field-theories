module

public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Bounds
public import SigmaModel.Proofs.Hist.RunLaw.Proof
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Ends.Weights.Compare

/-!
# The window law of one forward step is Lipschitz

The law of the output on the window `A`, when the labels of `S` are run from a fixed incoming
field, is Lipschitz in the field near `A` and `S`, with a constant which depends on the sizes of
`S` and of the neighbourhood and not on the volume. Used for `CalRestrictedLipschitz`
(P2:L4803–4813).
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryJointLaw
open scoped ENNReal

namespace SigmaModel.CalRestrictedLipschitz

variable {g : Grid} {n P : ℕ} [LinearOrder g.TestLabel] {C c₀ cPath : ℝ}
  {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ} {t : Tests}

/-- The window law of the labels of `S`. -/
@[expose] noncomputable def windowOf (d : StepData g.X g.Y g.Y g.TestLabel n)
    (S : Finset g.TestLabel) (A : Finset g.Y) (v : Config g.X n) : Measure (Config A n) :=
  (Cal.selectedOutput d S v).map fun r => Cal.restrictField A r.2

/-- The words of the selection `S`. -/
private abbrev words (d : StepData g.X g.Y g.Y g.TestLabel n) (S : Finset g.TestLabel) :
    Set d.Word :=
  {w | w.Valid ∧ w.1.1 = S}

/-- The fine part of the run of a list of attempts. -/
private noncomputable def fine (d : StepData g.X g.Y g.Y g.TestLabel n)
    (L : List (Attempt d.rules)) : Config g.X n ≃ Config g.X n :=
  (exists_triangular (X := g.X) (Y := g.Y) L).choose

omit [LinearOrder g.TestLabel] in
private theorem fine_spec (L : List (Attempt d.rules)) :
    ∃ G : Config g.X n → Config g.Y n ≃ Config g.Y n,
      ∀ q V, runState (q, V) L = (fine d L q, G q V) :=
  (exists_triangular (X := g.X) (Y := g.Y) L).choose_spec

/-- The output law of one word. -/
private noncomputable def wordOut (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ)
    (t : Tests) (K A : Finset g.Y) (E : Set (Config A n)) (v : Config g.X n) (w : d.Word) :
    ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (kern d φ t K w.attempts (fine d w.attempts) v z) *
    E.indicator 1 (Cal.restrictField A z) ∂productUnif g.Y n

private theorem measurableSet_words (S : Finset g.TestLabel) : MeasurableSet (words d S) :=
  (measurableSet_valid d.rules).inter (measurableSet_shape d.rules {s | s.1 = S})

private theorem inside_words {S : Finset g.TestLabel} {K : Finset g.Y} {N : ℝ}
    (hS : ∀ j ∈ S, (d.rules j).patch ⊆ K ∧ ((d.rules j).patch.card : ℝ) ≤ N)
    {w : d.Word} (hw : w ∈ words d S) : Inside d K N w.attempts := by
  intro a ha
  have h := label_mem_of_valid w hw.1 a ha
  rw [hw.2] at h
  exact hS _ h

/-- The window law as a sum over the words. -/
private theorem windowOf_apply (hf : StepFacts d φ t C c₀ cPath P) {Mρ Lρ : ℝ}
    (hq : NoiseBounds n t d.b Mρ Lρ) (S : Finset g.TestLabel) {v : Config g.X n}
    (hv : v ∈ chart t.τ) {A K : Finset g.Y} (hAK : A ⊆ K) {N : ℝ} (hN : 0 ≤ N)
    (hS : ∀ j ∈ S, (d.rules j).patch ⊆ K ∧ ((d.rules j).patch.card : ℝ) ≤ N)
    (E : Set (Config A n)) (hE : MeasurableSet E) :
    windowOf d S A v E =
      ∫⁻ w in words d S, wordOut d φ t K A E v w ∂wordReference := by
  have hn := hf.hn
  have hrm : Measurable (fun r : State g.X g.Y n => Cal.restrictField A r.2) :=
    Measurable.of_eval fun x => (measurable_pi_apply (x : g.Y)).comp measurable_snd
  have hend : Measurable (fun p : State g.X g.Y n × d.Word => runState p.1 p.2.attempts) :=
    ((HistoryRunLaw.proof n hf.hn C P c₀ cPath hf.prop.positive.1 hf.prop.positive.2.2.1
      hf.prop.positive.2.2.2 g.coarse hf.hR g.X g.Y g.TestLabel d hf.prop hf.smooth
      ∅).2.2.2.1).fst
  set ρ := (wordReference (rules := d.rules) (budget := d.budget)).restrict (words d S) with hρ
  have : SFinite ρ := by
    have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
      have : ∀ s : Shape g.TestLabel d.budget, IsProbabilityMeasure (mkRef d.rules s) :=
        fun s => mkRef_prob d.rules (fun j => (hf.prop.normalized j).1) s
      unfold wordReference
      infer_instance
    infer_instance
  set Φ : Config g.Y n × d.Word → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (d.forwardDensity ∅ (v, p.1) p.2) *
      E.indicator 1 (Cal.restrictField A (runState (v, p.1) p.2.attempts).2) with hΦ
  have hΦm : Measurable Φ := by
    have h1 : Measurable (fun p : Config g.Y n × d.Word => (((v, p.1) : State g.X g.Y n), p.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    refine ((measurable_forwardDensity hf.prop).comp h1).mul ?_
    exact (measurable_one.indicator hE).comp (hrm.comp (hend.comp h1))
  have hker : ∀ V, ∀ s : Set (State g.X g.Y n), MeasurableSet s →
      (Cal.wordLaw d S (v, V)).map (fun w => runState (v, V) w.attempts) s =
        ∫⁻ w, ENNReal.ofReal (d.forwardDensity ∅ (v, V) w) *
          s.indicator 1 (runState (v, V) w.attempts) ∂ρ := by
    intro V s hs
    have h1 : Measurable (fun w : d.Word => runState (v, V) w.attempts) :=
      hend.comp measurable_prodMk_left
    rw [Measure.map_apply h1 hs]
    unfold Cal.wordLaw
    rw [withDensity_apply _ (h1 hs), ← lintegral_indicator (h1 hs)]
    refine lintegral_congr fun w => ?_
    by_cases hw : runState (v, V) w.attempts ∈ s
    · rw [indicator_of_mem (show w ∈ (fun w => runState (v, V) w.attempts) ⁻¹' s from hw),
        indicator_of_mem hw, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (show w ∉ (fun w => runState (v, V) w.attempts) ⁻¹' s from hw),
        indicator_of_notMem hw, mul_zero]
  have hmeas : Measurable fun V =>
      (Cal.wordLaw d S (v, V)).map fun w => runState (v, V) w.attempts := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [hker _ s hs]
    refine Measurable.lintegral_prod_right' (f := fun p : Config g.Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity ∅ (v, p.1) p.2) *
        s.indicator 1 (runState (v, p.1) p.2.attempts)) ?_
    have h1 : Measurable (fun p : Config g.Y n × d.Word => (((v, p.1) : State g.X g.Y n), p.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact ((measurable_forwardDensity hf.prop).comp h1).mul
      ((measurable_one.indicator hs).comp (hend.comp h1))
  have h1 : windowOf d S A v E =
      ∫⁻ V, ∫⁻ w, Φ (V, w) ∂ρ ∂Cal.noiseLaw d v := by
    unfold windowOf Cal.selectedOutput
    rw [Measure.map_apply hrm hE, Measure.bind_apply (hrm hE) hmeas.aemeasurable]
    refine lintegral_congr fun V => ?_
    rw [hker V _ (hrm hE)]
    exact lintegral_congr fun w => rfl
  obtain ⟨U, Sc, θ, a, hobs⟩ := hf.obs
  have hunit : ∀ y, ‖centre g φ v y‖ = 1 := fun y => norm_centre hf hv y
  rw [h1, noiseLaw_eq hobs hv (fun y => hq.pos _ (hunit y)) (by omega)
    (fun y w => (hq.mem _ (hunit y) w).1)]
  set p : Config g.Y n → ℝ≥0∞ := fun V =>
    ENNReal.ofReal (∏ y, noiseDens t d.b (hat (g.mean φ v y)) (V y)) with hp
  have hpm : Measurable p := by
    refine Measurable.ennreal_ofReal (Finset.measurable_prod _ fun y _ => ?_)
    exact (((continuous_noiseProfile t d.b).comp
      (continuous_subtype_val.sub continuous_const).norm).div_const _).measurable.comp
        (measurable_pi_apply y)
  have := productUnif_probability g.Y (n := n) (by omega)
  have hΦw : Measurable (fun V => ∫⁻ w, Φ (V, w) ∂ρ) := hΦm.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hpm hΦw]
  have h2 : ∫⁻ V, (p * fun V => ∫⁻ w, Φ (V, w) ∂ρ) V ∂productUnif g.Y n =
      ∫⁻ V, ∫⁻ w, p V * Φ (V, w) ∂ρ ∂productUnif g.Y n :=
    lintegral_congr fun V => (lintegral_const_mul (p V)
      (hΦm.comp measurable_prodMk_left)).symm
  rw [h2, lintegral_lintegral_swap (f := fun V w => p V * Φ (V, w))
    ((hpm.comp measurable_fst).mul hΦm).aemeasurable]
  refine lintegral_congr_ae ?_
  refine (ae_restrict_iff' (measurableSet_words S)).mpr (Filter.Eventually.of_forall fun w hw => ?_)
  obtain ⟨G, hFG⟩ := fine_spec (d := d) w.attempts
  exact lintegral_noise hf hFG w rfl hv hq hAK hN (inside_words hS hw) E hE

/-- The number of shapes of words with labels in `S` and length at most `M`. -/
private theorem card_shapes_le {J : Type} [DecidableEq J] [Fintype J] (budget M : ℕ)
    (S : Finset J) (T : Finset (Shape J budget))
    (hT : ∀ s ∈ T, s.1 = S ∧ (∀ i, (s.2.2 i).1 ∈ S) ∧ s.2.1.val ≤ M) :
    T.card ≤ (M + 1) * (2 * S.card + 1) ^ M := by
  classical
  let enc : (Σ m : Fin (M + 1), Fin m.val → S × Bool) → Σ m : ℕ, Fin m → J × Bool :=
    fun p => ⟨p.1.val, fun i => ((p.2 i).1.val, (p.2 i).2)⟩
  let code : Shape J budget → Σ m : ℕ, Fin m → J × Bool := fun s => ⟨s.2.1.val, s.2.2⟩
  have hinj : Set.InjOn code T := by
    rintro ⟨s1, m1, f1⟩ h1 ⟨s2, m2, f2⟩ h2 h
    have e1 : s1 = S := (hT _ h1).1
    have e2 : s2 = S := (hT _ h2).1
    subst e1 e2
    obtain ⟨hm, hf⟩ := Sigma.mk.inj_iff.mp h
    have : m1 = m2 := Fin.ext hm
    subst this
    have : f1 = f2 := eq_of_heq hf
    rw [this]
  have hsub : T.image code ⊆ Finset.univ.image enc := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨-, h2, h3⟩ := hT s hs
    refine Finset.mem_image.mpr ⟨⟨⟨s.2.1.val, Nat.lt_succ_of_le h3⟩,
      fun i => (⟨(s.2.2 i).1, h2 i⟩, (s.2.2 i).2)⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_sigma]
  have h1 : ∀ m : Fin (M + 1), Fintype.card (Fin m.val → S × Bool) ≤ (2 * S.card + 1) ^ M := by
    intro m
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_bool]
    refine (Nat.pow_le_pow_left (by omega : S.card * 2 ≤ 2 * S.card + 1) _).trans ?_
    exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ m.isLt)
  refine (Finset.sum_le_card_nsmul _ _ _ fun m _ => h1 m).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

omit [LinearOrder g.TestLabel] in
/-- The integral over the words of a function of the shape is at most its sum. -/
private theorem lintegral_shape_le (hr : ∀ j, (d.rules j).Normalized)
    (f : Shape g.TestLabel d.budget → ℝ≥0∞) :
    ∫⁻ w : d.Word, f w.1 ∂wordReference ≤ ∑ s, f s := by
  have hm : Measurable (fun w : d.Word => f w.1) := by
    refine measurable_of_Ioi fun a => ?_
    exact measurableSet_shape d.rules {s | a < f s}
  rw [lintegral_wordReference d.rules hm]
  refine Finset.sum_le_sum fun s _ => ?_
  have := mkRef_prob d.rules (fun j => (hr j).1) s
  change ∫⁻ _, f s ∂(prRef s).prod (mkRef d.rules s) ≤ f s
  rw [lintegral_const, measure_univ, mul_one]

/-- Comparing two inputs word by word: short words differ by at most `c` per output point, long
words give nothing. -/
private theorem words_le (hn : 0 < n) (hr : ∀ j, (d.rules j).Normalized)
    (S : Finset g.TestLabel) (K A : Finset g.Y) (E : Set (Config A n)) (v v' : Config g.X n)
    (M : ℕ) (c : ℝ≥0∞)
    (hshort : ∀ w ∈ words d S, w.attempts.length ≤ M → ∀ z,
      ENNReal.ofReal (kern d φ t K w.attempts (fine d w.attempts) v z) ≤
        ENNReal.ofReal (kern d φ t K w.attempts (fine d w.attempts) v' z) + c)
    (hlong : ∀ w ∈ words d S, M < w.attempts.length → ∀ z,
      kern d φ t K w.attempts (fine d w.attempts) v z = 0) :
    ∫⁻ w in words d S, wordOut d φ t K A E v w ∂wordReference ≤
      (∫⁻ w in words d S, wordOut d φ t K A E v' w ∂wordReference) +
        (((M + 1) * (2 * S.card + 1) ^ M : ℕ) : ℝ≥0∞) * c := by
  have := productUnif_probability g.Y hn
  set T : Finset (Shape g.TestLabel d.budget) := Finset.univ.filter fun s =>
    s.1 = S ∧ (∀ i, (s.2.2 i).1 ∈ S) ∧ s.2.1.val ≤ M with hT
  set bnd : Shape g.TestLabel d.budget → ℝ≥0∞ := fun s => if s ∈ T then c else 0 with hbnd
  have hbm : Measurable (fun w : d.Word => bnd w.1) := by
    refine measurable_of_Ioi fun a => ?_
    exact measurableSet_shape d.rules {s | a < bnd s}
  have hword : ∀ w ∈ words d S,
      wordOut d φ t K A E v w ≤ wordOut d φ t K A E v' w + bnd w.1 := by
    intro w hw
    have hlen : w.attempts.length = w.1.2.1.val := List.length_ofFn
    by_cases hs : w.attempts.length ≤ M
    · have hmem : w.1 ∈ T := by
        rw [hT, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hw.2, fun i => ?_, hlen ▸ hs⟩
        have := label_mem_of_valid w hw.1 (w.attempt i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
        rwa [hw.2] at this
      have hbw : bnd w.1 = c := ite_eq_left hmem
      rw [hbw]
      unfold wordOut
      have hc : ∫⁻ _ : Config g.Y n, c ∂productUnif g.Y n = c := by
        rw [lintegral_const, measure_univ, mul_one]
      refine le_trans ?_ (add_le_add le_rfl hc.le)
      rw [← lintegral_add_right _ measurable_const]
      refine lintegral_mono fun z => ?_
      by_cases hz : Cal.restrictField A z ∈ E
      · rw [indicator_of_mem hz, Pi.one_apply, mul_one, mul_one]
        exact hshort w hw hs z
      · rw [indicator_of_notMem hz, mul_zero]
        exact zero_le
    · have hzero : wordOut d φ t K A E v w = 0 := by
        unfold wordOut
        simp [hlong w hw (not_le.mp hs)]
      rw [hzero]
      exact zero_le
  refine (setLIntegral_mono' (measurableSet_words S) hword).trans ?_
  rw [lintegral_add_right _ hbm]
  refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
  refine (lintegral_shape_le hr bnd).trans ?_
  have hsum : ∑ s, bnd s = (T.card : ℝ≥0∞) * c := by
    rw [hbnd, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  refine mul_le_mul_left (Nat.cast_le.mpr ?_) c
  exact card_shapes_le d.budget M S T fun s hs => (Finset.mem_filter.mp hs).2

/-- **The window law of one step is Lipschitz**, with a constant which depends only on the listed
numbers. -/
theorem exists_window_le (n P : ℕ) (C Bmax : ℝ) (t : Tests) (NS NK : ℕ) (hn : 3 ≤ n)
    (ht : t.Valid) (hC : 1 ≤ C) (hB : 0 ≤ Bmax) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (g : Grid) [LinearOrder g.TestLabel]
      (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (c₀ cPath : ℝ),
      StepFacts d φ t C c₀ cPath P → d.b ≤ Bmax →
      ∀ (S : Finset g.TestLabel) (A K : Finset g.Y), S.card ≤ NS → K.card ≤ NK → A ⊆ K →
      (∀ j ∈ S, (d.rules j).patch ⊆ K) →
      ∀ v v' : Config g.X n, v ∈ core t n → v ∈ chart t.τ → v' ∈ core t n → v' ∈ chart t.τ →
      ∀ Δ : ℝ, 0 ≤ Δ → (∀ x, g.index x ∈ K → ‖(v x : Amb n) - v' x‖ ≤ Δ) →
      ∀ E, MeasurableSet E →
        windowOf d S A v E ≤ windowOf d S A v' E + ENNReal.ofReal (Cs * Δ) := by
  obtain ⟨Mρ, Lρ, hMρ, hLρ, hnoise⟩ := exists_noise_bounds hn ht hB
  set ρ : ℕ := ⌈C * (1 + Real.log (max Bmax 1)) ^ P⌉₊ with hρ
  set N : ℝ := (((2 * ρ + 1) ^ 2 : ℕ) : ℝ) with hNdef
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set Mn : ℕ := ⌊(NS : ℝ) + (NS + 1) * (C * C * NS)⌋₊ with hMn
  obtain ⟨Cp, hCp, hker⟩ := exists_kern_lipschitz n P C Bmax N (max Mρ 1) Lρ NK Mn hC hB hN
    (le_max_right _ _) hLρ
  set Nsh : ℕ := (Mn + 1) * (2 * NS + 1) ^ Mn with hNsh
  refine ⟨Nsh * Cp + 1, by positivity, ?_⟩
  intro g _ d φ c₀ cPath hf hb S A K hSc hKc hAK hpatch v v' hv hvc hv' hvc' Δ hΔ hclose E hE
  have := productUnif_probability g.Y (n := n) (by omega)
  have hb1 : 1 ≤ d.b := hf.prop.positive.2.1
  have hb0 : 0 ≤ d.b := zero_le_one.trans hb1
  have hq : NoiseBounds n t d.b (max Mρ 1) Lρ := by
    have h := hnoise d.b ⟨hb0, hb⟩
    exact ⟨fun e he => (h e he).1, fun e he w => ⟨((h e he).2.1 w).1,
      ((h e he).2.1 w).2.trans (le_max_left _ _)⟩, fun e e' he he' w w' =>
      (h e he).2.2 e' he' w w'⟩
  have hS : ∀ j ∈ S, (d.rules j).patch ⊆ K ∧ ((d.rules j).patch.card : ℝ) ≤ N := by
    intro j hj
    refine ⟨hpatch j hj, ?_⟩
    have h1 : ⌈logarithmic C P d.b⌉₊ ≤ ρ := by
      refine Nat.ceil_mono ?_
      unfold logarithmic
      have h2 : 0 ≤ Real.log d.b := Real.log_nonneg hb1
      have h3 : Real.log d.b ≤ Real.log (max Bmax 1) :=
        Real.log_le_log (by linarith) (hb.trans (le_max_left _ _))
      gcongr
    have h2 := (Finset.card_le_card (hf.prop.patch j)).trans
      (CompactReplacementWeights.card_ball_le _ _)
    rw [hNdef]
    exact Nat.cast_le.mpr (h2.trans (Nat.pow_le_pow_left (by omega) 2))
  have hshort : ∀ w ∈ words d S, w.attempts.length ≤ Mn → ∀ z,
      ENNReal.ofReal (kern d φ t K w.attempts (fine d w.attempts) v z) ≤
        ENNReal.ofReal (kern d φ t K w.attempts (fine d w.attempts) v' z) +
          ENNReal.ofReal (Cp * Δ) := by
    intro w hw hlen z
    obtain ⟨G, hFG⟩ := fine_spec (d := d) w.attempts
    have h1 := hker g d φ t c₀ cPath hf hb hq w.attempts _ G hFG hlen K hKc
      (inside_words hS hw) v v' hvc hvc' Δ hΔ hclose z
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [(abs_le.mp h1).2]
  have hlong : ∀ w ∈ words d S, Mn < w.attempts.length → ∀ z,
      kern d φ t K w.attempts (fine d w.attempts) v z = 0 := by
    intro w hw hlen z
    obtain ⟨G, hFG⟩ := fine_spec (d := d) w.attempts
    by_contra hz
    have h1 := length_of_kern_ne_zero hf hq w hw.1 hFG hN (inside_words hS hw) hv hvc z hz
    rw [hw.2] at h1
    have h2 : (S.card : ℝ) ≤ NS := Nat.cast_le.mpr hSc
    have h3 : (w.attempts.length : ℝ) ≤ (NS : ℝ) + (NS + 1) * (C * C * NS) := by
      refine h1.trans (add_le_add h2 (mul_le_mul (add_le_add h2 le_rfl)
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hC0))
        (mul_nonneg (mul_nonneg hC0 hC0) (Nat.cast_nonneg _)) (by positivity)))
    exact absurd (Nat.le_floor h3) (not_le.mpr hlen)
  rw [windowOf_apply hf hq S hvc hAK hN hS E hE, windowOf_apply hf hq S hvc' hAK hN hS E hE]
  refine (words_le (by omega) hf.prop.normalized S K A E v v' Mn _ hshort hlong).trans
    (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (Mn + 1) * (2 * S.card + 1) ^ Mn ≤ Nsh :=
    Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) _)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (mul_nonneg hCp hΔ)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hΔ

end SigmaModel.CalRestrictedLipschitz
