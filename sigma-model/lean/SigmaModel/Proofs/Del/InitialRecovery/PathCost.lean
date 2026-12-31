module

public import SigmaModel.Proofs.Del.InitialRecovery.LipschitzPath
public import SigmaModel.Proofs.Grad.PrefixPath.Cost
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Order
import SigmaModel.Proofs.Hist.PrefixEndpoints.Commute
import SigmaModel.Proofs.Hist.SelectedMarks.Proof
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The cost of one failure of a prefix without `PathMaps` (P2:L3626–3638)

`GradPrefixPathCost.proof` asks the move rules for smooth paths (`MoveRule.PathMaps`), which
`l.del.initial` does not assume. Here the chart is the whole space, as at the first change, and
the paths need only be Lipschitz. Adapted from
`SigmaModel/Proofs/Grad/PrefixPath/Cost.lean` of this library.
-/

public section

namespace SigmaModel.DelInitialRecovery

open Compact Hist Grad MeasureTheory
open scoped ENNReal NNReal ContDiff

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P t : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
/-- On almost every run with the occurrence, the `t`-th selected attempt is a failure whose
mark is supported at the field on which it is replayed. -/
theorem ae_supported_attempt (hr : RuleProperties d C P c₀ cPath) {o : PrefixOrder d}
    (hgood : PrefixOrder.Good d o) (F : Finset (J × ℕ)) (ht : 1 ≤ t) (j : J) :
    ∀ᵐ z ∂d.runLaw F, o.occurs d t j z.2 →
      ∃ i, (o z.2 j)[t - 1]? = some i ∧ (z.2.attempt i).1 = j ∧
        ∃ mark : (d.rules (z.2.attempt i).1).Mark, (z.2.attempt i).2 = some mark ∧
          (o.before d t j z, mark) ∈ (d.rules (z.2.attempt i).1).support := by
  filter_upwards [HistoryPrefixPaths.ae_positive_run hr F] with z hz hocc
  obtain ⟨-, hg, hu, hfd⟩ := hz
  obtain ⟨hcl, -, -⟩ := HistoryPrefixEndpoints.occurrence hgood hg hu hocc
  obtain ⟨-, i, hi, hij⟩ := hocc
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have he : t - 1 + 1 = t := by omega
  have htake : (o z.2 j).take t = (o z.2 j).take (t - 1) ++ [i] := by
    rw [← he, List.take_succ_eq_append_getElem hlt, hget, he]
  have hmem : i ∈ (o z.2 j).take t := by
    rw [htake]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hidx : ((o z.2 j).take t).idxOf i = t - 1 := by
    have hlen : ((o z.2 j).take (t - 1)).length = t - 1 := by
      rw [List.length_take]
      omega
    have hni : i ∉ (o z.2 j).take (t - 1) := by
      have hnd := hcl.nodup
      rw [htake, List.nodup_append] at hnd
      exact fun h => hnd.2.2 i h i (List.mem_singleton_self _) rfl
    rw [htake, List.idxOf_append_of_notMem hni, List.idxOf_cons_self, hlen, Nat.add_zero]
  obtain ⟨mark, hmark⟩ := Option.isSome_iff_exists.mp (hcl.fails i hmem)
  refine ⟨i, hi, hij, mark, hmark, subset_closure ?_⟩
  have hagree := HistoryPrefixEndpoints.agree_selected hr.locality hcl z.1 i hmem
  rw [hidx, List.take_take, min_eq_left (Nat.sub_le t 1)] at hagree
  change 0 < (d.rules (z.2.attempt i).1).fail (o.before d t j z, mark)
  rw [PrefixOrder.before,
    HistoryPrefixEndpoints.fail_congr hr.locality (z.2.attempt i).1 hagree mark]
  have hnz := (ENNReal.ofReal_pos.mpr hfd).ne'
  rw [HistorySelectedMarks.forwardDensity_eq_prod d hr.normalized] at hnz
  have hfactor := fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  by_cases hF : d.index z.2 i ∈ F
  · exact (hfactor (by simp [HistorySelectedMarks.fac, hF, hmark])).elim
  · exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (by
      simpa only [HistorySelectedMarks.fac, hF, ite_false, hmark, Word.attempts] using hfactor))

/-- l.grad.initial, Step 1, for Lipschitz move paths on the whole space. -/
theorem prefix_path_cost (n : ℕ) (hn : 3 ≤ n) (C c₀ cPath : ℝ) (hC : 1 ≤ C) (hc₀ : 0 < c₀)
    (hcPath : 0 < cPath) (P : ℕ) : ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ h : StepData X Y (Site R R) J n, b₀ ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P → h.hasPaths = true →
      h.chart = Set.univ →
    ∀ o : PrefixOrder h, PrefixOrder.Good h o →
      (∀ t j, MeasurableSet {z : State X Y n × h.Word | o.occurs h t j z.2}) →
      (∀ t j, Measurable (o.pair h t j)) →
      (∀ t j, Measurable (fun z : ℝ × (State X Y n × h.Word) =>
        o.path h t j z.1 z.2)) →
    ∀ f : Config X n → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      (∀ x D, Integrable (fun q => complexSiteSq f q x) (h.omittedInputOn Set.univ D)) →
    ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t → ∀ j,
      (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂o.pairLaw h F t j) ≤
        B / h.b * Real.exp (-c * h.b * (t - 1 : ℕ)) *
          ∑ x : X, if h.block x ∈ (h.rules j).moving then
            sSup (Set.range (fun D : Finset X =>
              ∫ q, complexSiteSq f q x ∂h.omittedInputOn Set.univ D)) else 0 := by
  obtain ⟨B₀, c, b₀, hB₀, hc, hb₀, hP⟩ :=
    HistoryPrefixPaths.proof n hn C P c₀ cPath hC hc₀ hcPath
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨Real.pi * B₀ * C ^ 4 / (2 * c), c, b₀, by positivity, hc, hb₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ h hb hr hrS hpaths hchart o hgood hOcc hPair hPath f hf
    hfs hint F t ht j
  have hbpos : 0 < h.b := zero_lt_one.trans_le (hb₀.trans hb)
  set S := Finset.univ.filter fun x : X => h.block x ∈ (h.rules j).moving with hS
  set σ : X → ℝ := fun x =>
    sSup (Set.range fun D : Finset X =>
      ∫ q, complexSiteSq f q x ∂h.omittedInputOn Set.univ D) with hσ
  have hσ0 (x : X) : 0 ≤ σ x := Real.sSup_nonneg <| by
    rintro _ ⟨D, rfl⟩
    exact integral_nonneg fun q => GradPrefixPathCost.complexSiteSq_nonneg f q x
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
    (Finset.measurable_sum _ fun x _ =>
      GradPrefixPathCost.measurable_complexSiteSq f x).const_mul _
  set V := K * ∑ x ∈ S, σ x with hV
  have hV0 : 0 ≤ V := mul_nonneg hK0 (Finset.sum_nonneg fun x _ => hσ0 x)
  have hGν (D : Finset X) :
      ∫⁻ q, ENNReal.ofReal (G q) ∂h.omittedInputOn Set.univ D ≤ ENNReal.ofReal V := by
    have hi : Integrable G (h.omittedInputOn Set.univ D) :=
      (integrable_finsetSum _ fun x _ => hint x D).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun q =>
      mul_nonneg hK0 (Finset.sum_nonneg fun x _ =>
        GradPrefixPathCost.complexSiteSq_nonneg f q x))]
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
    filter_upwards [ae_supported_attempt hr hgood F ht j] with z hz hocc
    obtain ⟨i, hi, hij, mark, hmark, hsupp⟩ := hz hocc
    set x := o.before h t j z with hx
    have hpath (s : ℝ) : o.path h t j s z = ((h.rules (z.2.attempt i).1).path mark s x).1 := by
      simp [PrefixOrder.path, hi, hmark, ← hx]
    have hends := hr.path hpaths _ mark x hsupp (by rw [hchart]; trivial)
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
    have he : t - 1 + 1 = t := by have := hocc.1; omega
    have htake : (o z.2 j).take t = (o z.2 j).take (t - 1) ++ [i] := by
      rw [← he, List.take_succ_eq_append_getElem hlt, hget, he]
    have hafter : o.after h t j z = attemptMap (z.2.attempt i) x := by
      simp only [hx, PrefixOrder.after, PrefixOrder.before, htake, List.map_append,
        List.map_singleton, runState, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpair : o.pair h t j z = (o.path h t j 0 z, o.path h t j 1 z) := by
      unfold PrefixOrder.pair
      rw [hafter, hpath, hpath, hends.1, hends.2.1, ← hx]
      unfold attemptMap
      rw [hmark]
    rw [hpair]
    refine sq_norm_sub_lipschitzPath_le f hfs (fun s => o.path h t j s z) S
      (fun y hy s hs => ?_) C hC0.le (fun s hs s' hs' y => ?_) a
    · have hy' : h.block y ∉ (h.rules (z.2.attempt i).1).moving := fun h' =>
        hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij ▸ h'⟩)
      have hfix (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : o.path h t j r z y = x.1 y := by
        rw [hpath]
        exact hr.pathLocal hpaths _ mark r hr0 hr1 x _ hy' (Sum.inl y)
          (Finset.mem_singleton_self _)
      change o.path h t j s z y = o.path h t j 0 z y
      rw [hfix s hs.1 hs.2, hfix 0 le_rfl zero_le_one]
    · simp only [hpath]
      exact hr.pathSpeed hpaths _ mark x s s' hs.1 hs.2 hs'.1 hs'.2 (Sum.inl y)
  -- the law of each fraction of the path
  have hslice : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      (∫⁻ z, W s * ENNReal.ofReal (G (o.path h t j s z)) ∂μ) ≤
        ENNReal.ofReal (Real.exp (-a * s ^ 2)) * (ENNReal.ofReal M * ENNReal.ofReal V) := by
    intro s hs
    have hps : Measurable (o.path h t j s) :=
      (hPath t j).comp (measurable_const.prodMk measurable_id)
    have hdom := hP R hR X Y J h hb hr hrS hpaths o hgood hOcc hPath Set.univ
      MeasurableSet.univ (Set.subset_univ _) F t ht j s hs.1.le hs.2
    have hlaw : (∫⁻ z, ENNReal.ofReal (G (o.path h t j s z)) ∂μ) =
        ∫⁻ q, ENNReal.ofReal (G q) ∂o.pathLaw h F t j s :=
      (lintegral_map hGm.ennreal_ofReal hps).symm
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlaw]
    refine (mul_le_mul_right
      (GradPrefixPathCost.lintegral_le_of_pathDomination hdom _ _ hGν) _).trans_eq ?_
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
  have hgm : Measurable fun z : Config X n × Config X n => ‖f z.1 - f z.2‖ ^ 2 :=
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2
  have hleft : (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂o.pairLaw h F t j) ≤ A ^ 2 * M * V := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hgm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine le_of_eq_of_le ?_ htotal
    exact lintegral_map hgm.ennreal_ofReal (hPair t j)
  refine hleft.trans ?_
  have hA2 : A ^ 2 ≤ Real.pi / (4 * a) := GradPrefixPathCost.sq_integral_gaussian_le hapos
  have hVle : V ≤ C ^ 4 * ∑ x ∈ S, σ x := by
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => hσ0 x)
    calc K ≤ C ^ 2 * C ^ 2 :=
          mul_le_mul_of_nonneg_right (GradPrefixPathCost.card_moved_le hr j) (sq_nonneg _)
      _ = C ^ 4 := by ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hA2 hM0) hVle hV0
    (mul_nonneg (by positivity) hM0)).trans_eq ?_
  rw [hM, ha]
  field_simp
  ring

end SigmaModel.DelInitialRecovery
