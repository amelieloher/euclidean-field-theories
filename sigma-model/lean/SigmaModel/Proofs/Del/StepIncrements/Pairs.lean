module

public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Proofs.Grad.PrefixPath.Cost
public import SigmaModel.Proofs.Del.StepIncrements.Path

/-!
# `DelStepIncrements`: the increments of one prefix step (p.del.removal, P2:L3708–3724)

Two facts on any step with the properties of the rules.

* On almost every run with the `t`-th failure the move is one supported mark applied to a
  running state (`ae_supported_move`), and the cost of the change along it is bounded by the
  omitted inputs on the moved spins (`lintegral_pair_le`).  This is `GradPrefixPathCost`
  in integral form and without smoothness of the paths.
* A domination of the pair law by omitted inputs, with pairs which agree off one disk, is
  bounded by the disk cost (`pairCost_le_of_pairDomination`).
-/

public section

namespace SigmaModel.DelStepIncrements

open Compact Hist Grad Del MeasureTheory GradPrefixPathCost
open scoped ENNReal NNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P t : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- A positive forward density gives a positive failure density at every failed attempt. -/
theorem fail_pos_of_forwardDensity (hn : ∀ j, (d.rules j).Normalized) {g : d.Word}
    {r : State X Y n} {F : Finset (J × ℕ)} (h : 0 < d.forwardDensity F r g)
    (i : Fin g.1.2.1.val) {mark : (d.rules (g.attempt i).1).Mark}
    (hm : (g.attempt i).2 = some mark) :
    0 < (d.rules (g.attempt i).1).fail (runState r (g.attempts.take i.val), mark) := by
  have hnz := (ENNReal.ofReal_pos.mpr h).ne'
  rw [HistorySelectedMarks.forwardDensity_eq_prod d hn] at hnz
  have hfactor := fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  by_cases hi : d.index g i ∈ F
  · exact (hfactor (by simp [HistorySelectedMarks.fac, hi, hm])).elim
  · exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (by
      simpa only [HistorySelectedMarks.fac, hi, ite_false, hm] using hfactor))

omit [DecidableEq X] [DecidableEq Y] in
/-- The first `t` failures of a label form a supported word from the input. -/
theorem supportedWord_take (hr : RuleProperties d C P c₀ cPath) {o : PrefixOrder d}
    (hgood : PrefixOrder.Good d o) {g : d.Word} (hg : g.Valid) (hu : g.1.1 = Finset.univ)
    {r : State X Y n} {F : Finset (J × ℕ)} (hfd : 0 < d.forwardDensity F r g) {j : J}
    (hocc : o.occurs d t j g) :
    SupportedWord r (((o g j).take t).map g.attempt) := by
  obtain ⟨hcl, -, -⟩ := HistoryPrefixEndpoints.occurrence hgood hg hu hocc
  intro k
  have hk : k.val < ((o g j).take t).length := by simpa using k.isLt
  set i := getElem ((o g j).take t) k.val hk with hi
  have hmem : i ∈ (o g j).take t := List.getElem_mem hk
  have hget : (((o g j).take t).map g.attempt)[k] = g.attempt i := by simp [hi]
  have hidx : ((o g j).take t).idxOf i = k.val := hcl.nodup.idxOf_getElem k.val hk
  have htake : (((o g j).take t).map g.attempt).take k.val =
      (((o g j).take t).take (((o g j).take t).idxOf i)).map g.attempt := by
    rw [hidx]
    exact List.map_take.symm
  rw [hget, htake]
  have hfails := hcl.fails i hmem
  unfold Supported
  cases hm : (g.attempt i).2 with
  | none => trivial
  | some mark =>
    have hagree := HistoryPrefixEndpoints.agree_selected hr.locality hcl r i hmem
    have hpos := fail_pos_of_forwardDensity hr.normalized hfd i hm
    refine subset_closure ?_
    change 0 < (d.rules (g.attempt i).1).fail _
    rw [HistoryPrefixEndpoints.fail_congr hr.locality _ hagree mark]
    exact hpos

omit [DecidableEq X] [DecidableEq Y] in
/-- Almost every run with the occurrence applies one supported mark to a running state. -/
theorem ae_supported_move (hr : RuleProperties d C P c₀ cPath) {o : PrefixOrder d}
    (hgood : PrefixOrder.Good d o) (F : Finset (J × ℕ)) (j : J) :
    ∀ᵐ z ∂d.runLaw F, o.occurs d t j z.2 →
      ∃ mark : (d.rules j).Mark, o.before d t j z ∈ d.running ∧
        (o.before d t j z, mark) ∈ (d.rules j).support ∧
        (∀ s, o.path d t j s z = ((d.rules j).path mark s (o.before d t j z)).1) ∧
        o.pair d t j z =
          ((o.before d t j z).1, ((d.rules j).map mark (o.before d t j z)).1) := by
  filter_upwards [HistoryPrefixPaths.ae_positive_run hr F] with z hz hocc
  obtain ⟨hw, hg, hu, hfd⟩ := hz
  have hocc' := hocc
  obtain ⟨ht, i, hi, hj⟩ := hocc'
  subst hj
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have he : t - 1 + 1 = t := by omega
  have htake : (o z.2 (z.2.attempt i).1).take t =
      (o z.2 (z.2.attempt i).1).take (t - 1) ++ [i] := by
    rw [← he, List.take_succ_eq_append_getElem hlt, hget, he]
  have hsup := supportedWord_take hr hgood hg hu hfd hocc
  set word := ((o z.2 (z.2.attempt i).1).take t).map z.2.attempt with hword
  have hword' : word =
      ((o z.2 (z.2.attempt i).1).take (t - 1)).map z.2.attempt ++ [z.2.attempt i] := by
    rw [hword, htake, List.map_append, List.map_singleton]
  have hlen : (((o z.2 (z.2.attempt i).1).take (t - 1)).map z.2.attempt).length = t - 1 := by
    rw [List.length_map, List.length_take]
    omega
  have hpre : word.take (t - 1) =
      ((o z.2 (z.2.attempt i).1).take (t - 1)).map z.2.attempt := by
    rw [hword', List.take_left' hlen]
  have hbefore : runState z.1 (word.take (t - 1)) =
      o.before d t (z.2.attempt i).1 z := by
    rw [hpre]
    rfl
  have hwl : word.length = t := by
    rw [hword', List.length_append, hlen, List.length_singleton, he]
  have hrun : o.before d t (z.2.attempt i).1 z ∈ d.running := by
    rw [← hbefore]
    exact (hr.runCount z.1 (subset_closure hw) word hsup).1 (t - 1) (by omega)
  have hlast := hsup ⟨t - 1, by omega⟩
  have hat : word[(⟨t - 1, by omega⟩ : Fin word.length)] = z.2.attempt i := by
    change getElem word (t - 1) (by omega) = z.2.attempt i
    simp only [hword']
    rw [List.getElem_append_right (by omega)]
    simp
  rw [hat, hbefore] at hlast
  have hfail : (z.2.attempt i).2.isSome = true :=
    ((hgood z.2 hg hu (z.2.attempt i).1).2.1 i).mp (List.mem_of_getElem? hi) |>.1
  obtain ⟨mark, hmark⟩ := Option.isSome_iff_exists.mp hfail
  have hafter : o.after d t (z.2.attempt i).1 z =
      attemptMap (z.2.attempt i) (o.before d t (z.2.attempt i).1 z) := by
    simp only [PrefixOrder.after, PrefixOrder.before, htake, List.map_append,
      List.map_singleton, runState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨mark, hrun, ?_, fun s => ?_, ?_⟩
  · simpa only [Supported, hmark] using hlast
  · simp [PrefixOrder.path, hi, hmark]
  · have hmap : attemptMap (z.2.attempt i) (o.before d t (z.2.attempt i).1 z) =
        (d.rules (z.2.attempt i).1).map mark (o.before d t (z.2.attempt i).1 z) := by
      simp only [attemptMap, hmark]
    unfold PrefixOrder.pair
    rw [hafter, hmap]

/-- The cost of the change along the `t`-th failure of a prefix, in terms of bounds `S x`
of the squared site derivative under every omitted input (l.grad.initial, Step 1;
P2:L3626–3638, L3719). -/
theorem lintegral_pair_le (n : ℕ) (hn : 3 ≤ n) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → d.hasPaths = true →
    ∀ o : PrefixOrder d, PrefixOrder.Good d o →
      (∀ t j, MeasurableSet {z : State X Y n × d.Word | o.occurs d t j z.2}) →
      (∀ t j, Measurable (o.pair d t j)) →
      (∀ t j, Measurable (fun z : ℝ × (State X Y n × d.Word) => o.path d t j z.1 z.2)) →
    ∀ U : Set (Config X n), MeasurableSet U → Prod.fst '' d.running ⊆ U →
    ∀ f : Config X n → ℂ, Measurable f →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart (Prod.fst '' d.chart)) →
    ∀ S : X → ℝ≥0∞,
      (∀ x D, (∫⁻ q, ENNReal.ofReal (complexSiteSq f q x) ∂d.omittedInputOn U D) ≤ S x) →
    ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
      (∫⁻ z, ENNReal.ofReal (‖f z.1 - f z.2‖ ^ 2) ∂o.pairLaw d F t j) ≤
        ENNReal.ofReal (B / d.b * Real.exp (-c * d.b * (t - 1 : ℕ))) *
          ∑ x : X, if d.block x ∈ (d.rules j).moving then S x else 0 := by
  obtain ⟨B₀, c, b₀, hB₀, hc, hb₀, hP⟩ :=
    HistoryPrefixPaths.proof n hn C P c₀ cPath hC hc₀ hcPath
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨Real.pi * B₀ * C ^ 4 / (2 * c), c, b₀, by positivity, hc, hb₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ h hb hr hrS hpaths o hgood hOcc hPair hPath U hU hU' f hf
    hfs S hS F t ht j
  have hbpos : 0 < h.b := zero_lt_one.trans_le (hb₀.trans hb)
  set Z := Finset.univ.filter fun x : X => h.block x ∈ (h.rules j).moving with hZ
  have hfilter : (∑ x : X, if h.block x ∈ (h.rules j).moving then S x else 0) = ∑ x ∈ Z, S x :=
    (Finset.sum_filter _ _).symm
  rw [hfilter]
  set a := c * h.b / 2 with ha
  have hapos : 0 < a := by positivity
  set A := ∫ s in (0 : ℝ)..1, Real.exp (-a * s ^ 2) with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  set M := B₀ * Real.exp (-c * h.b * (t - 1 : ℕ)) with hM
  have hM0 : 0 ≤ M := by positivity
  set K : ℝ := Z.card * C ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set G : Config X n → ℝ := fun q => K * ∑ x ∈ Z, complexSiteSq f q x with hG
  have hGm : Measurable G :=
    (Finset.measurable_sum _ fun x _ => measurable_complexSiteSq f x).const_mul _
  set V := ENNReal.ofReal K * ∑ x ∈ Z, S x with hV
  -- every omission bounds the integral of `G`
  have hGν (D : Finset X) : ∫⁻ q, ENNReal.ofReal (G q) ∂h.omittedInputOn U D ≤ V := by
    have he : (fun q => ENNReal.ofReal (G q)) =
        fun q => ENNReal.ofReal K * ∑ x ∈ Z, ENNReal.ofReal (complexSiteSq f q x) := by
      funext q
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => complexSiteSq_nonneg f q x,
        ← ENNReal.ofReal_mul hK0]
    rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun x _ =>
      (measurable_complexSiteSq f x).ennreal_ofReal]
    exact mul_le_mul_right (Finset.sum_le_sum fun x _ => hS x D) _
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
    filter_upwards [ae_supported_move hr hgood F j] with z hz hocc
    obtain ⟨mark, hrun, hsupp, hpath, hpair⟩ := hz hocc
    set x := o.before h t j z with hx
    have hchart : x ∈ h.chart := hr.domains.2.2.2.2.1 hrun
    have hends := hr.path hpaths j mark x hsupp hchart
    have h0 : o.path h t j 0 z = x.1 := by rw [hpath, hends.1]
    have h1 : o.path h t j 1 z = ((h.rules j).map mark x).1 := by rw [hpath, hends.2.1]
    have hp1 : (o.pair h t j z).1 = o.path h t j 0 z := by rw [hpair, h0]
    have hp2 : (o.pair h t j z).2 = o.path h t j 1 z := by rw [hpair, h1]
    rw [hp1, hp2]
    refine sq_norm_sub_lip_path_le f (Prod.fst '' h.chart) (isOpenMap_fst _ hr.domains.1) hfs
      (fun s => o.path h t j s z) (fun s hs => ?_) Z (fun y hy s hs => ?_)
      C hC0.le (fun s hs s' hs' y => ?_) a
    · exact ⟨_, (hends.2.2 s hs.1 hs.2).2.1, (hpath s).symm⟩
    · have hfix (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : o.path h t j v z y = x.1 y := by
        rw [hpath]
        exact hr.pathLocal hpaths j mark v hv0 hv1 x (h.block y)
          (fun h' => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)) (Sum.inl y)
          (Finset.mem_singleton_self _)
      change o.path h t j s z y = o.path h t j 0 z y
      rw [hfix s hs.1 hs.2, hfix 0 le_rfl zero_le_one]
    · simp only [hpath]
      exact hr.pathSpeed hpaths j mark x s s' hs.1 hs.2 hs'.1 hs'.2 (Sum.inl y)
  -- the law of each fraction of the path
  have hslice : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      (∫⁻ z, W s * ENNReal.ofReal (G (o.path h t j s z)) ∂μ) ≤
        ENNReal.ofReal (Real.exp (-a * s ^ 2)) * (ENNReal.ofReal M * V) := by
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
    have he : B₀ * Real.exp (-c * h.b * (t - 1 : ℕ) - c * h.b * s ^ 2) =
        M * Real.exp (-c * h.b * s ^ 2) := by
      rw [hM, mul_assoc B₀, ← Real.exp_add]
      ring_nf
    have he' : Real.exp (a * s ^ 2) * Real.exp (-c * h.b * s ^ 2) =
        Real.exp (-a * s ^ 2) := by
      rw [← Real.exp_add, ha]
      ring_nf
    have hprod : Real.exp (a * s ^ 2) *
        (B₀ * Real.exp (-c * h.b * (t - 1 : ℕ) - c * h.b * s ^ 2)) =
        Real.exp (-a * s ^ 2) * M := by
      rw [he, mul_left_comm, he', mul_comm]
    rw [← mul_assoc (ENNReal.ofReal (Real.exp (a * s ^ 2))),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, hprod, ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_assoc]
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
      ENNReal.ofReal A * (ENNReal.ofReal A * (ENNReal.ofReal M * V)) := by
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal A * ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          W s * ENNReal.ofReal (G (o.path h t j s z))) ∂μ := lintegral_mono_ae hpoint
      _ = ENNReal.ofReal A * ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          (∫⁻ z, W s * ENNReal.ofReal (G (o.path h t j s z)) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hjoint.aemeasurable]
      _ ≤ ENNReal.ofReal A * ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-a * s ^ 2)) * (ENNReal.ofReal M * V) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hslice) _
      _ = _ := by
        have hm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-a * s ^ 2)) := by
          fun_prop
        rw [lintegral_mul_const _ hm, hgauss]
  -- back to the pair law
  have hgm : Measurable fun z : Config X n × Config X n =>
      ENNReal.ofReal (‖f z.1 - f z.2‖ ^ 2) :=
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
  have hleft : (∫⁻ z, ENNReal.ofReal (‖f z.1 - f z.2‖ ^ 2) ∂o.pairLaw h F t j) ≤
      ENNReal.ofReal A * (ENNReal.ofReal A * (ENNReal.ofReal M * V)) :=
    (lintegral_map hgm (hPair t j)).le.trans htotal
  refine hleft.trans ?_
  -- the constant
  have hA2 : A ^ 2 ≤ Real.pi / (4 * a) := sq_integral_gaussian_le hapos
  have hKle : K ≤ C ^ 4 := by
    calc K ≤ C ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_right (card_moved_le hr j) (sq_nonneg _)
      _ = C ^ 4 := by ring
  have hreal : A * A * M * K ≤
      Real.pi * B₀ * C ^ 4 / (2 * c) / h.b * Real.exp (-c * h.b * (t - 1 : ℕ)) := by
    have h2 : A * A ≤ Real.pi / (4 * a) := by rw [← sq]; exact hA2
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h2 hM0) hKle hK0
      (mul_nonneg (by positivity) hM0)).trans_eq ?_
    rw [hM, ha]
    field_simp
    ring
  have hcoef : ENNReal.ofReal A * (ENNReal.ofReal A * (ENNReal.ofReal M * V)) =
      ENNReal.ofReal (A * A * M * K) * ∑ x ∈ Z, S x := by
    rw [hV, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA0 hA0) hM0),
      ENNReal.ofReal_mul (mul_nonneg hA0 hA0), ENNReal.ofReal_mul hA0]
    ring
  rw [hcoef]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _

/-- A dominated pair law whose pairs agree off the disk about `y` costs at most its mass
times the disk cost at `y`. -/
theorem pairCost_le_of_pairDomination {pair : Measure (Spins R n × Spins R n)}
    {ν : Finset (Site R R) → Measure (Spins R n)} {M : ℝ} (h : PairDomination pair ν M)
    {r : ℕ} {y : Site R R}
    (hag : ∀ᵐ z ∂pair, agreesOff (neighbourhood {y} r) z.1 z.2) (f : Spins R n → ℂ) :
    pairCost f pair ≤ ENNReal.ofReal M * diskCostAt ν f r y := by
  obtain ⟨k, η, m, Dm, Dp, hμ, hm, hη⟩ := h
  have hsum : ∑ i, (m i : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sum]
    exact ENNReal.ofReal_le_ofReal hm
  have hpiece (i : Fin k) : pairCost f (η i) ≤ (m i : ℝ≥0∞) * diskCostAt ν f r y := by
    have hle : η i ≤ pair := hμ ▸ Measure.le_sum η i
    rcases eq_or_ne (m i) 0 with h0 | h0
    · have hz : η i = 0 := by
        have h1 := (hη i).1
        rw [h0, ENNReal.coe_zero, zero_smul] at h1
        have h2 := h1 Set.univ
        rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h2
        exact Measure.measure_univ_eq_zero.mp (le_antisymm (by simpa using h2) zero_le)
      simp [pairCost, hz]
    · have h0' : (m i : ℝ≥0∞) ≠ 0 := by simpa using h0
      set ρ := (m i : ℝ≥0∞)⁻¹ • η i with hρ
      have hcancel (μ : Measure (Spins R n)) :
          (m i : ℝ≥0∞)⁻¹ • ((m i : ℝ≥0∞) • μ) = μ := by
        rw [smul_smul, ENNReal.inv_mul_cancel h0' ENNReal.coe_ne_top, one_smul]
      have hdisk : DiskPair ν r y ρ := by
        refine ⟨Measure.ae_smul_measure (ae_mono hle hag) _, Dm i, Dp i, ?_, ?_⟩
        · rw [hρ, Measure.map_smul _ measurable_fst.aemeasurable, ← hcancel (ν (Dm i))]
          gcongr
          exact (hη i).1
        · rw [hρ, Measure.map_smul _ measurable_snd.aemeasurable, ← hcancel (ν (Dp i))]
          gcongr
          exact (hη i).2
      have hηρ : η i = (m i : ℝ≥0∞) • ρ := by
        rw [hρ, smul_smul, ENNReal.mul_inv_cancel h0' ENNReal.coe_ne_top, one_smul]
      have hcost : pairCost f (η i) = (m i : ℝ≥0∞) * pairCost f ρ := by
        unfold pairCost
        rw [hηρ, lintegral_smul_measure, smul_eq_mul]
      rw [hcost]
      exact mul_le_mul_right (le_iSup₂ (f := fun pair (_ : DiskPair ν r y pair) =>
        pairCost f pair) ρ hdisk) _
  calc pairCost f pair = ∑ i, pairCost f (η i) := by
        unfold pairCost
        rw [hμ, lintegral_sum_measure, tsum_fintype]
    _ ≤ ∑ i, (m i : ℝ≥0∞) * diskCostAt ν f r y := Finset.sum_le_sum fun i _ => hpiece i
    _ = (∑ i, (m i : ℝ≥0∞)) * diskCostAt ν f r y := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_left hsum _

end SigmaModel.DelStepIncrements
