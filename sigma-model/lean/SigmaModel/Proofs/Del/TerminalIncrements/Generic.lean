module

public import SigmaModel.Defs.Del.Removal
public import SigmaModel.Proofs.Del.StepIncrements.Pairs
public import SigmaModel.Proofs.Del.StepIncrements.Sums
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Closed.HistoryPrefixEndpoints
public import SigmaModel.Proofs.Hist.PrefixPaths.Motion

/-!
# The increments of one history step for every label (P2:L3708–3724)

Target: `DelTerminalIncrements`. For any step whose rules have the properties of the move
family and move the spins of one label within one disk, there are majorants `M j` of the
weighted increments of a test along the prefixes. Their sum is bounded by the site gradients
under the omitted inputs (when the step has paths) and by the disk cost of the omitted inputs.
The majorant `M j` is the supremum over imposed successes and prefix lengths of the weighted
increment. The lemma does not use which step of the chain it is applied to.
-/

public section

namespace SigmaModel.DelTerminalIncrements

open Compact Hist Grad Del MeasureTheory DelStepIncrements
open scoped ENNReal

/-- The pairs of a prefix agree off every set which contains the moved spins. -/
private theorem ae_agree_moved {Rf Rb n : ℕ} [NeZero Rf] [NeZero Rb] {Y J : Type} [Fintype Y]
    [DecidableEq Y] [Fintype J] [LinearOrder J]
    {p : StepData (Site Rf Rf) Y (Site Rb Rb) J n} {C c₀ cPath : ℝ} {P : ℕ}
    (hn : 3 ≤ n) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) (hR : 3 ≤ Rb)
    (hr : RuleProperties p C P c₀ cPath) (hrS : RuleSmooth p C P) {o : PrefixOrder p}
    (hgood : PrefixOrder.Good p o)
    (hocc : ∀ t j, MeasurableSet {z : State (Site Rf Rf) Y n × p.Word | o.occurs p t j z.2})
    (hpair : ∀ t j, Measurable (o.pair p t j))
    (F : Finset (J × ℕ)) (t : ℕ) (j : J) (N : Finset (Site Rf Rf))
    (hN : ∀ x, p.block x ∈ (p.rules j).moving → x ∈ N) :
    ∀ᵐ z ∂o.pairLaw p F t j, agreesOff N z.1 z.2 := by
  have hm : MeasurableSet {z : Config (Site Rf Rf) n × Config (Site Rf Rf) n |
      agreesOff N z.1 z.2} := by
    unfold agreesOff
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst)
        ((measurable_pi_apply x).comp measurable_snd)
  refine (ae_map_iff (hpair t j).aemeasurable hm).2 ?_
  refine (ae_restrict_iff' (hocc t j)).2 (Filter.Eventually.of_forall fun z hz x hx => ?_)
  exact (HistoryPrefixMotion.proof n hn C P c₀ cPath hC hc₀ hcP Rb hR _ _ _ p hr hrS o hgood
    t j z hz).1 x fun h => hx (hN x h)

/-- Majorants of the increments of one step for every label, with the two bounds of their sum:
by the squared site derivatives under the omitted inputs, along the move paths, and by the
disk cost of the omitted inputs (p.del.removal, P2:L3708–3724). -/
theorem exists_increment_majorants (n : ℕ) (hn : 3 ≤ n) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) (radius : ℕ) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ Rb : ℕ, 3 ≤ Rb → ∀ [NeZero Rb] (Rf : ℕ) [NeZero Rf],
    ∀ (Y J : Type) [Fintype Y] [DecidableEq Y] [Fintype J] [LinearOrder J],
    ∀ p : StepData (Site Rf Rf) Y (Site Rb Rb) J n, b₀ ≤ p.b →
      RuleProperties p C P c₀ cPath → RuleSmooth p C P →
      (∀ j, ∃ y : Site Rf Rf, ∀ x, p.block x ∈ (p.rules j).moving → siteDist y x ≤ radius) →
    ∀ o : PrefixOrder p, PrefixOrder.Good p o →
      (∀ t j, MeasurableSet {z : State (Site Rf Rf) Y n × p.Word | o.occurs p t j z.2}) →
      (∀ t j, Measurable (o.pair p t j)) →
      (∀ t j, Measurable (fun z : ℝ × (State (Site Rf Rf) Y n × p.Word) =>
        o.path p t j z.1 z.2)) →
    ∀ U : Set (Config (Site Rf Rf) n), MeasurableSet U → Prod.fst '' p.running ⊆ U →
    ∀ f : Config (Site Rf Rf) n → ℂ,
      ∃ M : J → ℝ≥0∞, IncrementBound p o f c p.b M ∧
        (p.hasPaths = true → Measurable f →
          ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart (Prod.fst '' p.chart)) →
          ∀ S : Site Rf Rf → ℝ≥0∞,
          (∀ x E, (∫⁻ q, ENNReal.ofReal (complexSiteSq f q x) ∂p.omittedInputOn U E) ≤ S x) →
          ∑ j, M j ≤ ENNReal.ofReal (B / p.b) * ∑ x, S x) ∧
        ∀ s : ℕ, radius ≤ s →
          ∑ j, M j ≤ ENNReal.ofReal B * diskCost (p.omittedInputOn U) f s := by
  obtain ⟨Be, ce, be, hBe, hce, -, hends⟩ :=
    HistoryPrefixEndpoints.proof n hn C P c₀ cPath hC hc₀ hcP
  obtain ⟨Bp, cp, bp, hBp, hcp, hbp1, hpaths⟩ :=
    lintegral_pair_le n hn C P c₀ cPath hC hc₀ hcP
  set N : ℝ := (2 * radius + 1) ^ 2 * C with hN
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h1 : 0 ≤ Be * N := mul_nonneg hBe.le (mul_nonneg (by positivity) hC0)
  have h2 : 0 ≤ Bp * C := mul_nonneg hBp.le hC0
  refine ⟨Be * N + Bp * C + 1, min ce cp, max be bp, by linarith, lt_min hce hcp,
    hbp1.trans (le_max_right _ _), ?_⟩
  intro Rb hRb _ Rf _ Y J _ _ _ _ p hb rp rs hdisk o hgood hocc hpair hpath U hUm hUr f
  have hbe : be ≤ p.b := (le_max_left _ _).trans hb
  have hbp : bp ≤ p.b := (le_max_right _ _).trans hb
  have hb0 : 0 < p.b := zero_lt_one.trans_le rp.positive.2.1
  set c := min ce cp with hc
  set M : J → ℝ≥0∞ := fun j =>
    ⨆ (F : Finset (J × ℕ)) (t : ℕ) (_ : 1 ≤ t),
      ENNReal.ofReal (Real.exp (c * p.b * ((t - 1 : ℕ) : ℝ))) *
        pairCost f (o.pairLaw p F t j) with hM
  have hMle (j : J) (B : ℝ≥0∞) (h : ∀ (F : Finset (J × ℕ)) (t : ℕ), 1 ≤ t →
      ENNReal.ofReal (Real.exp (c * p.b * ((t - 1 : ℕ) : ℝ))) *
        pairCost f (o.pairLaw p F t j) ≤ B) : M j ≤ B :=
    iSup_le fun F => iSup_le fun t => iSup_le fun ht => h F t ht
  set moves : J → Finset (Site Rf Rf) := fun j =>
    Finset.univ.filter fun x => p.block x ∈ (p.rules j).moving with hmoves
  have hov (x : Site Rf Rf) : ((Finset.univ.filter fun j => x ∈ moves j).card : ℝ) ≤ C := by
    have he : (Finset.univ.filter fun j => x ∈ moves j) =
        Finset.univ.filter fun j => p.block x ∈ (p.rules j).moving := by
      ext j
      simp [hmoves]
    rw [he]
    exact rp.overlap (p.block x)
  refine ⟨M, fun F t ht j => ?_, fun hflag hfm hfs S hS => ?_, fun s hs => ?_⟩
  · have h : ENNReal.ofReal (Real.exp (c * p.b * ((t - 1 : ℕ) : ℝ))) *
        pairCost f (o.pairLaw p F t j) ≤ M j :=
      le_iSup_of_le F (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
    refine (le_of_weighted h).trans_eq ?_
    congr 3
    ring
  · have hMj (j : J) : M j ≤ ENNReal.ofReal (Bp / p.b) * ∑ x ∈ moves j, S x := by
      refine hMle j _ fun F t ht => ?_
      refine le_weighted (min_le_right _ _) hb0.le (div_nonneg hBp.le hb0.le) ?_
      have h := hpaths Rb hRb (Site Rf Rf) Y J p hbp rp rs hflag o hgood hocc hpair hpath
        U hUm hUr f hfm hfs S hS F t ht j
      rw [hmoves, Finset.sum_filter]
      exact h
    calc ∑ j, M j
        ≤ ∑ j, ENNReal.ofReal (Bp / p.b) * ∑ x ∈ moves j, S x :=
          Finset.sum_le_sum fun j _ => hMj j
      _ = ENNReal.ofReal (Bp / p.b) * ∑ j, ∑ x ∈ moves j, S x := (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (Bp / p.b) * (ENNReal.ofReal C * ∑ x, S x) :=
          mul_le_mul_right (sum_moved_le moves C hov _) _
      _ ≤ ENNReal.ofReal ((Be * N + Bp * C + 1) / p.b) * ∑ x, S x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hBp.le hb0.le)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hb0.le
  · have hcentre (j : J) : ∃ y : Site Rf Rf, ∀ x ∈ moves j, siteDist y x ≤ radius := by
      obtain ⟨y, hy⟩ := hdisk j
      exact ⟨y, fun x hx => hy x (Finset.mem_filter.mp hx).2⟩
    choose y hy using hcentre
    set Q := p.omittedInputOn U with hQ
    have hMj (j : J) : M j ≤ if (moves j).Nonempty then
        ENNReal.ofReal Be * diskCostAt Q f s (y j) else 0 := by
      refine hMle j _ fun F t ht => ?_
      have hag (A : Finset (Site Rf Rf)) (hA : ∀ x ∈ moves j, x ∈ A) :
          ∀ᵐ z ∂o.pairLaw p F t j, agreesOff A z.1 z.2 :=
        ae_agree_moved hn hC hc₀ hcP hRb rp rs hgood hocc hpair F t j A fun x hx =>
          hA x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      split_ifs with hne
      · have hdom := hends Rb hRb (Site Rf Rf) Y J p hbe rp rs o hgood hocc hpair U hUm hUr
          F t ht j
        have hag' : ∀ᵐ z ∂o.pairLaw p F t j,
            agreesOff (Compact.neighbourhood {y j} s) z.1 z.2 :=
          hag _ fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y j,
            Finset.mem_singleton_self _,
            (CompactHistoryInput.siteDist_comm _ _).le.trans ((hy j x hx).trans hs)⟩
        refine le_weighted (min_le_left _ _) hb0.le hBe.le ?_
        exact pairCost_le_of_pairDomination hdom hag' f
      · have h0 : pairCost f (o.pairLaw p F t j) = 0 := by
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hag ∅ fun x hx => (hne ⟨x, hx⟩).elim] with z hz
          have he : z.1 = z.2 := funext fun x => hz x (Finset.notMem_empty x)
          simp [he]
        rw [h0, mul_zero]
    have h := sum_disk_le moves radius C hov y hy
      (fun z => diskCostAt Q f s z) (ENNReal.ofReal Be) M hMj
    refine h.trans ?_
    change _ ≤ ENNReal.ofReal (Be * N + Bp * C + 1) * ∑ z, diskCostAt Q f s z
    rw [← ENNReal.ofReal_mul hBe.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by rw [← hN]; linarith)) _

end SigmaModel.DelTerminalIncrements
