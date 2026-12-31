module

public import SigmaModel.Proofs.Hist.PrefixPaths.Cover
public import SigmaModel.Proofs.Hist.PrefixPaths.Pieces
public import SigmaModel.Proofs.Hist.PrefixPaths.Scales

/-! # HistoryPrefixPaths (P2:L1925–1926, L1939–1963)

One representative per trace code supplies a finite measurable cover of the
occurrence. The selected-mark law bounds each replay, which is split by the
fine cutoffs at the fractional endpoint.
-/

public section

namespace SigmaModel

open Compact Hist MeasureTheory
open scoped ENNReal NNReal

namespace HistoryPrefixPaths

open HistoryPrefixEndpoints

noncomputable section

private def prefactor (C cPath : ℝ) : ℝ :=
  2 ^ C * (C ^ 2 * Real.exp (C ^ 2 / (2 * cPath)))

private theorem budget_le {C c₀ cPath b N : ℝ} {P t : ℕ} {s : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hRate : entropyRate C P b ≤ c₀ * b / 4)
    (h₁ : t = 1 → N ≤ 1) (hN : N ≤ (2 : ℝ) ^ (19 * degreeBound C P b * t : ℕ)) :
    N * (2 : ℝ) ^ (C * t) * fractionCost C c₀ cPath b t s ≤
      prefactor C cPath * Real.exp (-(min (c₀ / 2) (cPath / 2)) * b * (t - 1 : ℕ) -
        min (c₀ / 2) (cPath / 2) * b * s ^ 2) := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have ha : 0 ≤ b * s ^ 2 := mul_nonneg (zero_le_one.trans hb) (sq_nonneg _)
  have hpath := mul_le_mul_of_nonneg_right
    (min_le_right (c₀ / 2) (cPath / 2)) ha
  rcases eq_or_lt_of_le ht with he | he
  · subst t
    have hn := h₁ rfl
    simp only [Nat.cast_one, mul_one, Nat.sub_self, Nat.cast_zero, mul_zero, zero_sub,
      pow_one, fractionCost]
    calc
      _ ≤ 1 * 2 ^ C * (C * (C *
          (Real.exp (C ^ 2 / (2 * cPath)) * Real.exp (-(cPath / 2 * b * s ^ 2))))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
      _ = prefactor C cPath * Real.exp (-(cPath / 2 * b * s ^ 2)) := by
        unfold prefactor
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hpath]))
        (by unfold prefactor; positivity)
  · let K := Real.exp (C ^ 2 / (2 * cPath))
    have hK : K ≤ prefactor C cPath := by
      unfold prefactor
      have h2 : 1 ≤ (2 : ℝ) ^ C :=
        Real.one_le_rpow (by norm_num) hCp.le
      calc
        K = 1 * (1 * K) := by ring
        _ ≤ _ :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_right (one_le_pow₀ hC) (by dsimp [K]; positivity))
            (by dsimp [K]; positivity) (by positivity)
    have hcount : (2 : ℝ) ^ (19 * degreeBound C P b * t : ℕ) =
        Real.exp (19 * degreeBound C P b * t * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast
      rw [mul_comm (Real.log 2)]
    have hpow : C ^ t = Real.exp (t * Real.log C) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hCp, mul_comm]
    have hcomb : (2 : ℝ) ^ (19 * degreeBound C P b * t : ℕ) * 2 ^ (C * t) *
          fractionCost C c₀ cPath b t s =
        K * Real.exp (entropyRate C P b * t - c₀ * b * (t - 1 : ℕ) -
          cPath / 2 * b * s ^ 2) := by
      rw [hcount, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), fractionCost, hpow]
      dsimp [K]
      simp only [← Real.exp_add]
      congr 1
      unfold entropyRate
      ring
    have hcardt : (t : ℝ) ≤ 2 * (t - 1 : ℕ) := by
      exact_mod_cast (show t ≤ 2 * (t - 1) by omega)
    have hdec :=
      (mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg t)).trans
        (mul_le_mul_of_nonneg_left hcardt (by positivity : 0 ≤ c₀ * b / 4))
    have hcompleted := mul_le_mul_of_nonneg_right
      (min_le_left (c₀ / 2) (cPath / 2))
      (mul_nonneg (zero_le_one.trans hb) (Nat.cast_nonneg (t - 1)))
    have hExp : entropyRate C P b * t - c₀ * b * (t - 1 : ℕ) -
          cPath / 2 * b * s ^ 2 ≤
        -(min (c₀ / 2) (cPath / 2)) * b * (t - 1 : ℕ) -
          min (c₀ / 2) (cPath / 2) * b * s ^ 2 := by
      linarith only [hdec, hcompleted, hpath]
    calc
      _ ≤ (2 : ℝ) ^ (19 * degreeBound C P b * t : ℕ) * 2 ^ (C * t) *
          fractionCost C c₀ cPath b t s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (by positivity))
          (by unfold fractionCost; positivity)
      _ ≤ _ := hcomb ▸ mul_le_mul hK (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by
        unfold prefactor
        positivity)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P t : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem one_record {j : J} :
  ((records d j 1).image (code d.rules)).card ≤ 1 := by
  classical
  refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun q hq q' hq' => ?_)
  funext a
  rw [(admissible_of_mem hq).first rfl a, (admissible_of_mem hq').first rfl a]

omit [DecidableEq Y] in
private theorem dominate (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
  {o : PrefixOrder d} (hgood : PrefixOrder.Good d o) (F : Finset (J × ℕ))
  (ht : 1 ≤ t) (j : J) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
  (hOcc : MeasurableSet {z : State X Y n × d.Word | o.occurs d t j z.2})
  (hPath : Measurable (o.path d t j s))
  (hreq : ∀ q : Request (J := J) t, Function.Injective q →
    d.requestLaw F q ≤ ENNReal.ofReal (C ^ t) • (d.input.prod (d.requestReference q)))
  (U : Set (Config X n)) (hU : MeasurableSet U) (hU' : Prod.fst '' d.running ⊆ U)
  (hRate : entropyRate C P d.b ≤ c₀ * d.b / 4) (hc₀ : 0 < c₀) :
  PathDomination (o.pathLaw d F t j s) (d.omittedInputOn U)
    (prefactor C cPath * Real.exp (-(min (c₀ / 2) (cPath / 2)) * d.b * (t - 1 : ℕ) -
      min (c₀ / 2) (cPath / 2) * d.b * s ^ 2)) := by
  classical
  have : ∀ k, Nonempty (d.rules k).Mark := nonempty_mark hr
  have hC := hr.positive.1
  let Cs := (records d j t).image (code d.rules)
  let K := Cs.card
  have hrep : ∀ i : Fin K, ∃ q ∈ records d j t, code d.rules q = (Cs.equivFin.symm i).1 :=
    fun i => Finset.mem_image.mp (Cs.equivFin.symm i).2
  choose rep hrepm hrepc using hrep
  have hinj (i : Fin K) : Function.Injective (rep i) := by
    refine List.nodup_ofFn.mp ?_
    refine (admissible_of_mem (hrepm i)).realisable.increasing.imp fun {a b} hab e => ?_
    subst e
    exact lt_irrefl _ (hab rfl)
  let Aff (i : Fin K) := (pathCutoffs d (pathLabels (rep i) ht)).powerset
  let ι := Σ i : Fin K, ↥(Aff i)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A (x : ι) := fractionEvent o j (rep x.1) ht s x.2.1
  let μ := (d.runLaw F).restrict {z | o.occurs d t j z.2}
  have hcover : ∀ᵐ z ∂μ, z ∈ ⋃ i, A (e i) := by
    refine (ae_restrict_iff' hOcc).2 ?_
    filter_upwards [ae_positive_run hr F] with z hz hocc
    obtain ⟨hw, hg, hu, hfd⟩ := hz
    obtain ⟨hcl, hlen, q, hq, hqs⟩ := occurrence hgood hg hu hocc
    let i := Cs.equivFin ⟨code d.rules q, Finset.mem_image_of_mem _ hq⟩
    have hci : code d.rules q = code d.rules (rep i) := by rw [hrepc]; simp [i]
    have hS := sameTrace_of_code d.rules (admissible_of_mem hq).realisable
      (admissible_of_mem (hrepm i)).realisable hci
    obtain ⟨hasked, hsup, hpath⟩ := replay_fraction hr hfd hw ht hocc hq (hrepm i)
      hcl hlen hqs hS s
    let p := decodedPoint (rep i) z
    let D := pathOmissions d (pathLabels (rep i) ht) (fraction (rep i) ht s p)
    have hD : D ∈ Aff i := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    let a : ι := ⟨i, ⟨D, hD⟩⟩
    refine Set.mem_iUnion.mpr ⟨e.symm a, ?_⟩
    rw [e.apply_symm_apply]
    exact ⟨hasked, ⟨hsup, rfl⟩, hpath⟩
  have hcost : 0 ≤ fractionCost C c₀ cPath d.b t s := by
    have : 0 ≤ C := zero_le_one.trans hC
    unfold fractionCost
    positivity
  let m : ℝ≥0 := ⟨_, hcost⟩
  let D (a : Fin (Fintype.card ι)) := (e a).2.1
  have hpiece (a : Fin (Fintype.card ι)) :
      (μ.restrict (A (e a))).map (o.path d t j s) ≤ (m : ℝ≥0∞) • d.omittedInputOn U (D a) := by
    have h := fraction_piece hr hp F (rep (e a).1) (hreq _ (hinj _))
      o j ht hs hs₁ hPath U hU hU' (D a)
    have hm : (m : ℝ≥0∞) = ENNReal.ofReal (fractionCost C c₀ cPath d.b t s) :=
      ENNReal.ofReal_coe_nnreal.symm
    rw [hm]
    exact h
  obtain ⟨η, heq, hη⟩ := map_fin_cover hPath (A ∘ e)
    (fun a => measurableSet_fractionEvent hr o j _ ht s _ hPath) hcover hpiece
  refine ⟨Fintype.card ι, η, fun _ => m, D, heq, ?_, hη⟩
  have hcard : (Fintype.card ι : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (C * t) := by
    rw [Fintype.card_sigma]
    push_cast
    simp only [Fintype.card_coe]
    calc
      _ ≤ ∑ _ : Fin K, (2 : ℝ) ^ (C * t) :=
        Finset.sum_le_sum fun i _ => by
          simpa only [Aff, pathLabels_length] using
            path_omission_count hr (pathLabels (rep i) ht)
      _ = _ := by simp
  have hN : K ≤ (2 : ℕ) ^ (19 * degreeBound C P d.b * t) :=
    card_code_le (rules := d.rules) (degreeBound_pos hC P d.b) ht j (square_degree_le hr)
      (records d j t) fun _ h => (admissible_of_mem h).enclosed
  have h₁ (ht₁ : t = 1) : (K : ℝ) ≤ 1 := by
    subst t
    exact_mod_cast (one_record (d := d) (j := j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
  exact (mul_le_mul_of_nonneg_right hcard hcost).trans
    (budget_le (P := P) hC hc₀ hr.positive.2.1 ht hRate h₁ (by exact_mod_cast hN))

/-- The path marginal of a good occurrence order has the additional Gaussian decay in time. -/
theorem proof : HistoryPrefixPaths.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨b₀, hb₀, hRate⟩ := eventually_entropyRate (P := P) hC hc₀
  let c := min (c₀ / 2) (cPath / 2)
  have hCp := zero_lt_one.trans_le hC
  refine ⟨prefactor C cPath, c, b₀, ?_, lt_min (by positivity) (by positivity), hb₀, ?_⟩
  · unfold prefactor
    positivity
  intro R hR _ X Y J _ _ _ _ _ _ d hb hr hrS hp o hgood hOcc hPath U hU hU' F t ht j s hs hs₁
  have hm : Measurable (o.path d t j s) :=
    (hPath t j).comp (measurable_const.prodMk measurable_id)
  exact dominate hr hp hgood F ht j hs hs₁ (hOcc t j) hm (fun q hq =>
    (HistorySelectedMarks.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hr hrS t F q hq).2.2)
    U hU hU' (hRate d.b hb) hc₀

end
end HistoryPrefixPaths
end SigmaModel


