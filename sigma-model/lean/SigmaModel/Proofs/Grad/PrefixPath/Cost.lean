module

public import SigmaModel.Statements.Grad.Initial
public import SigmaModel.Proofs.Grad.PrefixPath.Path
public import SigmaModel.Proofs.Hist.PrefixPaths.Paths
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# `GradPrefixPathCost` (l.grad.initial, Step 1; P2:L3626–3638, used again at L3719)

Target: the squared change of a test function along the `t`-th failure of a prefix costs
`B/b · exp (-c b (t-1))` times the sum, over the spins which the label can move, of the
supremum over omissions of the integrated squared site derivative.

On almost every run with the occurrence, the move is one supported fraction path started in the
running set. The change along it is controlled by the weighted Cauchy–Schwarz inequality, and
`HistoryPrefixPaths` dominates the law of each fraction of the path.
-/

public section

namespace SigmaModel.GradPrefixPathCost

open Compact Hist Grad MeasureTheory
open scoped ENNReal NNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P t : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
/-- A label moves a bounded number of fine spins. -/
theorem card_moved_le (hr : RuleProperties d C P c₀ cPath) (j : J) :
    ((Finset.univ.filter fun x : X => d.block x ∈ (d.rules j).moving).card : ℝ) ≤ C ^ 2 := by
  classical
  set S := Finset.univ.filter fun x : X => d.block x ∈ (d.rules j).moving with hS
  have hC : 0 ≤ C := zero_le_one.trans hr.positive.1
  have hfib (o : Site R R) : ((S.filter fun x => d.block x = o).card : ℝ) ≤ C := by
    refine le_trans (Nat.cast_le.mpr ?_) (hr.blockSize o)
    refine Finset.card_le_card_of_injOn Sum.inl (fun x hx => ?_) Sum.inl_injective.injOn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hsum : S.card = ∑ o ∈ (d.rules j).moving, (S.filter fun x => d.block x = o).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => (Finset.mem_filter.mp hx).2
  rw [hsum, Nat.cast_sum]
  refine (Finset.sum_le_sum fun o _ => hfib o).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, sq]
  exact mul_le_mul_of_nonneg_right (hr.moving j).2 hC

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
/-- On the occurrence the two endpoints of the path are the two fields of the pair. -/
theorem pair_eq_path (hm : ∀ j, (d.rules j).PathMaps C) (o : PrefixOrder d)
    (z : State X Y n × d.Word) {j : J} (h : o.occurs d t j z.2) :
    o.pair d t j z = (o.path d t j 0 z, o.path d t j 1 z) := by
  obtain ⟨ht, i, hi, -⟩ := h
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have he : t - 1 + 1 = t := by omega
  have htake : (o z.2 j).take t = (o z.2 j).take (t - 1) ++ [i] := by
    rw [← he, List.take_succ_eq_append_getElem hlt, hget, he]
  have hafter : o.after d t j z = attemptMap (z.2.attempt i) (o.before d t j z) := by
    simp only [PrefixOrder.after, PrefixOrder.before, htake, List.map_append, List.map_singleton,
      runState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hp (s : ℝ) : o.path d t j s z =
      match (z.2.attempt i).2 with
      | none => (o.before d t j z).1
      | some mark => ((d.rules (z.2.attempt i).1).path mark s (o.before d t j z)).1 := by
    cases h : (z.2.attempt i).2 <;> simp [PrefixOrder.path, hi, h]
  unfold PrefixOrder.pair
  rw [hafter, hp, hp]
  unfold attemptMap
  cases (z.2.attempt i).2 with
  | none => rfl
  | some mark =>
    have h := (hm (z.2.attempt i).1).1 mark (o.before d t j z)
    simp only [h.1, h.2]

omit [DecidableEq X] [DecidableEq Y] in
/-- Almost every run with the occurrence moves along one supported path which starts in the
running set. -/
theorem ae_supported_path (hr : RuleProperties d C P c₀ cPath) {o : PrefixOrder d}
    (hgood : PrefixOrder.Good d o) (F : Finset (J × ℕ)) (ht : 1 ≤ t) (j : J) :
    ∀ᵐ z ∂d.runLaw F, o.occurs d t j z.2 →
      ∃ mark : (d.rules j).Mark, ∃ x ∈ d.running, (x, mark) ∈ (d.rules j).support ∧
        ∀ s, o.path d t j s z = ((d.rules j).path mark s x).1 := by
  have : ∀ k, Nonempty (d.rules k).Mark := HistoryPrefixEndpoints.nonempty_mark hr
  filter_upwards [HistoryPrefixPaths.ae_positive_run hr F] with z hz hocc
  obtain ⟨hw, hg, hu, hfd⟩ := hz
  obtain ⟨hcl, hlen, q, hq, hqs⟩ := HistoryPrefixEndpoints.occurrence hgood hg hu hocc
  have hadm := HistoryPrefixEndpoints.admissible_of_mem hq
  have hS := HistoryPrefixEndpoints.sameTrace_of_code d.rules hadm.realisable hadm.realisable rfl
  have hrep := fun s =>
    HistoryPrefixPaths.replay_fraction hr hfd hw ht hocc hq hq hcl hlen hqs hS s
  set p := (z.1, HistoryPrefixEndpoints.decode q fun i => d.readRequest (q i) z.2) with hp
  have hgd : p ∈ HistoryPrefixEndpoints.good d q := (hrep 0).2.1
  have hlast : (q (HistoryPrefixPaths.lastSlot ht)).1 = j :=
    hadm.last _ (by simp only [HistoryPrefixPaths.lastSlot]; omega)
  have hrun := HistoryPrefixEndpoints.state_running hr q hgd (t - 1) (by omega)
  have hsupp : (HistoryPrefixEndpoints.state q (t - 1) p, p.2 (HistoryPrefixPaths.lastSlot ht)) ∈
      (d.rules (q (HistoryPrefixPaths.lastSlot ht)).1).support :=
    subset_closure (hgd.2 (HistoryPrefixPaths.lastSlot ht))
  have key : ∃ mark : (d.rules (q (HistoryPrefixPaths.lastSlot ht)).1).Mark,
      ∃ x ∈ d.running, (x, mark) ∈ (d.rules (q (HistoryPrefixPaths.lastSlot ht)).1).support ∧
        ∀ s, o.path d t j s z =
          ((d.rules (q (HistoryPrefixPaths.lastSlot ht)).1).path mark s x).1 :=
    ⟨_, _, hrun, hsupp, fun s => (hrep s).2.2⟩
  rwa [hlast] at key

/-- A path domination integrates a function which is bounded under every omission. -/
theorem lintegral_le_of_pathDomination {Z : Type} [Fintype Z] {μ : Measure (Config Z n)}
    {ν : Finset Z → Measure (Config Z n)} {M : ℝ} (h : PathDomination μ ν M)
    (G : Config Z n → ℝ≥0∞) (A : ℝ≥0∞) (hA : ∀ D, ∫⁻ q, G q ∂ν D ≤ A) :
    ∫⁻ q, G q ∂μ ≤ ENNReal.ofReal M * A := by
  obtain ⟨k, η, m, D, hμ, hm, hη⟩ := h
  have hsum : ∑ i, (m i : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sum]
    exact ENNReal.ofReal_le_ofReal hm
  calc ∫⁻ q, G q ∂μ = ∑ i, ∫⁻ q, G q ∂η i := by
        rw [hμ, lintegral_sum_measure, tsum_fintype]
    _ ≤ ∑ i, (m i : ℝ≥0∞) * A := Finset.sum_le_sum fun i _ => by
        refine (lintegral_mono' (hη i) le_rfl).trans ?_
        rw [lintegral_smul_measure]
        exact mul_le_mul_right (hA _) _
    _ = (∑ i, (m i : ℝ≥0∞)) * A := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_left hsum _

/-- The Gaussian weight on the unit interval gains one half power of the rate. -/
theorem sq_integral_gaussian_le {a : ℝ} (ha : 0 < a) :
    (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) ^ 2 ≤ Real.pi / (4 * a) := by
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  have h1 : (∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2)) ≤ Real.sqrt (Real.pi / a) / 2 := by
    rw [← integral_gaussian_Ioi, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq ha).integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ h => h.1)
  refine (pow_le_pow_left₀ h0 h1 2).trans_eq ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- l.grad.initial, Step 1: the cost of the change along one failure of a prefix. -/
theorem proof : GradPrefixPathCost.Stmt := by
  intro n hn C c₀ cPath hC hc₀ hcPath P
  obtain ⟨B₀, c, b₀, hB₀, hc, hb₀, hP⟩ :=
    HistoryPrefixPaths.proof n hn C P c₀ cPath hC hc₀ hcPath
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨Real.pi * B₀ * C ^ 4 / (2 * c), c, b₀, by positivity, hc, hb₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ h hb hr hrS hpaths hm o hgood hOcc hPair hPath U hU hU' f hf
    hfs hint F t ht j
  have hbpos : 0 < h.b := zero_lt_one.trans_le (hb₀.trans hb)
  set S := Finset.univ.filter fun x : X => h.block x ∈ (h.rules j).moving with hS
  set σ : X → ℝ := fun x =>
    sSup (Set.range fun D : Finset X => ∫ q, complexSiteSq f q x ∂h.omittedInputOn U D) with hσ
  have hσ0 (x : X) : 0 ≤ σ x := Real.sSup_nonneg <| by
    rintro _ ⟨D, rfl⟩
    exact integral_nonneg fun q => complexSiteSq_nonneg f q x
  have hfilter : (∑ x : X, if h.block x ∈ (h.rules j).moving then σ x else 0) = ∑ x ∈ S, σ x :=
    (Finset.sum_filter _ _).symm
  change _ ≤ _ * ∑ x : X, if h.block x ∈ (h.rules j).moving then σ x else 0
  rw [hfilter]
  set a := c * h.b / 2 with ha
  have hapos : 0 < a := by positivity
  set A := ∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2) with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  set M := B₀ * Real.exp (-c * h.b * (t - 1 : ℕ)) with hM
  have hM0 : 0 ≤ M := by positivity
  set K : ℝ := S.card * C ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set G : Config X n → ℝ := fun q => K * ∑ x ∈ S, complexSiteSq f q x with hG
  have hGm : Measurable G :=
    (Finset.measurable_sum _ fun x _ => measurable_complexSiteSq f x).const_mul _
  set V := K * ∑ x ∈ S, σ x with hV
  have hV0 : 0 ≤ V := mul_nonneg hK0 (Finset.sum_nonneg fun x _ => hσ0 x)
  -- every omission bounds the integral of `G`
  have hGν (D : Finset X) :
      ∫⁻ q, ENNReal.ofReal (G q) ∂h.omittedInputOn U D ≤ ENNReal.ofReal V := by
    have hi : Integrable G (h.omittedInputOn U D) :=
      (integrable_finsetSum _ fun x _ => hint x D).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun q =>
      mul_nonneg hK0 (Finset.sum_nonneg fun x _ => complexSiteSq_nonneg f q x))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hG, hV]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => hint x D]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      le_csSup (Set.finite_range _).bddAbove ⟨D, rfl⟩) hK0
  set μ := (h.runLaw F).restrict {z | o.occurs h t j z.2} with hμ
  have : SFinite μ := by
    have := HistorySelectedMarks.isProbability_priority
    have : ∀ s : Shape J h.budget, ∀ i,
        IsProbabilityMeasure (markReference (rules := h.rules) s i) :=
      fun s i => HistorySelectedMarks.isProbability_mref h hr.normalized (s.2.2 i)
    have : SFinite (wordReference (rules := h.rules) (budget := h.budget)) := by
      unfold wordReference
      infer_instance
    have : SFinite h.input := by
      unfold StepData.input normalize
      infer_instance
    have : SFinite (h.runLaw F) := by
      unfold StepData.runLaw StepData.restrictedRunLaw
      infer_instance
    rw [hμ]
    infer_instance
  set W : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (a * s ^ 2)) with hW
  have hWm : Measurable W := by fun_prop
  -- the pointwise estimate along the path
  have hpoint : ∀ᵐ z ∂μ,
      ENNReal.ofReal (‖f (o.pair h t j z).1 - f (o.pair h t j z).2‖ ^ 2) ≤
        ENNReal.ofReal A * ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          W s * ENNReal.ofReal (G (o.path h t j s z)) := by
    refine (ae_restrict_iff' (hOcc t j)).2 ?_
    filter_upwards [ae_supported_path hr hgood F ht j] with z hz hocc
    obtain ⟨mark, x, hx, hsupp, hpath⟩ := hz hocc
    have hchart : x ∈ h.chart := hr.domains.2.2.2.2.1 hx
    rw [pair_eq_path hm o z hocc]
    refine sq_norm_sub_path_le f (Prod.fst '' h.chart) (isOpenMap_fst _ hr.domains.1) hfs
      (fun s => o.path h t j s z) (fun y => ?_) (fun s hs => ?_) S (fun y hy s hs => ?_)
      C hC0.le (fun s hs s' hs' y => ?_) a
    · simp only [hpath]
      exact (hm j).2.2.1 mark x (Sum.inl y)
    · exact ⟨_, ((hr.path hpaths j mark x hsupp hchart).2.2 s hs.1 hs.2).2.1, (hpath s).symm⟩
    · have hfix (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : o.path h t j r z y = x.1 y := by
        obtain ⟨e, g, hg, -⟩ := (hm j).2.1 mark r hr0 hr1
        rw [hpath]
        exact (hg x).2.2.1 y fun h' => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
      change o.path h t j s z y = o.path h t j 0 z y
      rw [hfix s hs.1 hs.2, hfix 0 le_rfl zero_le_one]
    · simp only [hpath]
      exact (hm j).2.2.2 mark x s s' hs.1 hs.2 hs'.1 hs'.2 (Sum.inl y)
  -- the law of each fraction of the path
  have hslice : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      (∫⁻ z, W s * ENNReal.ofReal (G (o.path h t j s z)) ∂μ) ≤
        ENNReal.ofReal (Real.exp (-a * s ^ 2)) * (ENNReal.ofReal M * ENNReal.ofReal V) := by
    intro s hs
    have hps : Measurable (o.path h t j s) :=
      (hPath t j).comp (measurable_const.prodMk measurable_id)
    have hdom := hP R hR X Y J h hb hr hrS hpaths o hgood hOcc hPath U hU hU' F t ht j s
      hs.1.le hs.2
    have hlaw : (∫⁻ z, ENNReal.ofReal (G (o.path h t j s z)) ∂μ) =
        ∫⁻ q, ENNReal.ofReal (G q) ∂o.pathLaw h F t j s :=
      (lintegral_map hGm.ennreal_ofReal hps).symm
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlaw]
    refine (mul_le_mul_right (lintegral_le_of_pathDomination hdom _ _ hGν) _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    have he : B₀ * Real.exp (-c * h.b * (t - 1 : ℕ) - c * h.b * s ^ 2) =
        M * Real.exp (-c * h.b * s ^ 2) := by
      rw [hM, mul_assoc B₀, ← Real.exp_add]
      ring_nf
    have he' : Real.exp (a * s ^ 2) * Real.exp (-c * h.b * s ^ 2) =
        Real.exp (-a * s ^ 2) := by
      rw [← Real.exp_add, ha]
      ring_nf
    rw [he, ← he']
    ring_nf
  have hjoint : Measurable (fun p : (State X Y n × h.Word) × ℝ =>
      W p.2 * ENNReal.ofReal (G (o.path h t j p.2 p.1))) :=
    (hWm.comp measurable_snd).mul
      ((hGm.comp ((hPath t j).comp measurable_swap)).ennreal_ofReal)
  have hgauss : (∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-a * s ^ 2))) =
      ENNReal.ofReal A := by
    have hw : Continuous fun s : ℝ => Real.exp (-a * s ^ 2) := by fun_prop
    rw [hA, intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal
        (hw.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have htotal : (∫⁻ z, ENNReal.ofReal (‖f (o.pair h t j z).1 - f (o.pair h t j z).2‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (A ^ 2 * M * V) := by
    have hsplit : ENNReal.ofReal (A ^ 2 * M * V) =
        ENNReal.ofReal A * (ENNReal.ofReal A * (ENNReal.ofReal M * ENNReal.ofReal V)) := by
      clear_value A M V
      rw [sq, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA0 hA0) hM0),
        ENNReal.ofReal_mul (mul_nonneg hA0 hA0), ENNReal.ofReal_mul hA0]
      ring
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal A * ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          W s * ENNReal.ofReal (G (o.path h t j s z))) ∂μ := lintegral_mono_ae hpoint
      _ = ENNReal.ofReal A * ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          (∫⁻ z, W s * ENNReal.ofReal (G (o.path h t j s z)) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hjoint.aemeasurable]
      _ ≤ ENNReal.ofReal A * ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-a * s ^ 2)) * (ENNReal.ofReal M * ENNReal.ofReal V) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hslice) _
      _ = _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top), hgauss, hsplit]
  -- back to the pair law
  have hgm : Measurable fun z : Config X n × Config X n => ‖f z.1 - f z.2‖ ^ 2 :=
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2
  have hleft : (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂o.pairLaw h F t j) ≤ A ^ 2 * M * V := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hgm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine le_of_eq_of_le ?_ htotal
    exact lintegral_map hgm.ennreal_ofReal (hPair t j)
  refine hleft.trans ?_
  have hA2 : A ^ 2 ≤ Real.pi / (4 * a) := sq_integral_gaussian_le hapos
  have hVle : V ≤ C ^ 4 * ∑ x ∈ S, σ x := by
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => hσ0 x)
    calc K ≤ C ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_right (card_moved_le hr j) (sq_nonneg _)
      _ = C ^ 4 := by ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hA2 hM0) hVle hV0
    (mul_nonneg (by positivity) hM0)).trans_eq ?_
  rw [hM, ha]
  field_simp
  ring

end SigmaModel.GradPrefixPathCost
