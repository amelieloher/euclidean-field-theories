module

public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Proofs.Hist.Restriction.Weighted
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Balance.Generator

/-!
# HistoryRestriction: u.hist.restrict (P2:L2157–2169)

Excluding the histories which leave a neighbourhood of the test set, or have many
failures, changes the expectation of a local test by an exponentially small amount.
Stationarity of the restricted generator is applied to the inverse of the
unrestricted one; only the excluded additions remain.

The inverse, its oscillation, the birth rates and the word bounds are taken from
their statements; normalisation and stationarity are proved in this library.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

theorem HistoryRestriction.proof_of (hExists : HistoryInverseExists.Stmt)
    (hOsc : HistoryInverseOscillation.Stmt) (hRate : HistoryBirthRates.Stmt)
    (hSum : HistoryWordSum.Stmt) (hCount : HistoryWordCount.Stmt) :
    HistoryRestriction.Stmt := by
  intro α hα
  refine ⟨α / 32, by positivity, fun n hn C P c₀ cPath sStar hC hc₀ hcP cStar hcStar => ?_⟩
  obtain ⟨B, c, bW, hB, hc, hbW, hW⟩ := HistoryRestriction.birth_integral_le hRate hSum hCount
    hα hn C P c₀ cPath sStar hC hc₀ hcP hcStar
  obtain ⟨bE, _, hEx⟩ := hExists n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨bO, _, hO⟩ := hOsc n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨4 * B, c, max bW (max bE bO), by positivity, hc, hbW.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hP hS hI E Bex hE hBex r hr A l hA hcond F hF h1
  classical
  have hbW' : bW ≤ d.b := (le_max_left _ _).trans hb
  have hbE : bE ≤ d.b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbO : bO ≤ d.b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨hrate, hmeas, hint⟩ := hW R hR X Y J d hbW' hP hS hI E hE r hr
  have hFb : boundedTest F := ⟨1, zero_le_one, h1⟩
  obtain ⟨G, hG, -⟩ := (hEx R hR X Y J d hbE hP hS hI E hE).1 r hr F hF.1 hFb
  have hosc := hO R hR X Y J d hbO hP hS hI E hE r hr F G hF.1 hFb hG (α / 16) 2 A
    (by positivity) le_rfl zero_le_two hA
    (fun γ g _ => HistoryRestriction.norm_delta_le_coverWeight hF h1 _ E r γ g)
  obtain ⟨hGm, hGb, -, hGeq, -⟩ := hG
  have hEB : MeasurableSet (E ∪ Bex) := hE.union hBex
  obtain ⟨-, -, -, -, -, hN⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS (E ∪ Bex) hEB
  obtain ⟨-, -, hprob, hae⟩ := hN r hr
  obtain ⟨-, hbal⟩ := HistoryGeneratorBalance.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d
    hP hS (E ∪ Bex) hEB r hr
  obtain ⟨-, hLint, hL0, -⟩ := hbal G G hGm hGm hGb hGb
  obtain ⟨m, hm⟩ : ∃ m : ℂ, ∫ γ, F γ ∂d.π E r = m := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, 4 * B * A.card * Real.exp (-c * d.b - α / 32 * l) = W :=
    ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [← hWdef]; positivity
  rw [hm] at hGeq
  rw [hm, hWdef]
  have hFint : Integrable F (d.π (E ∪ Bex) r) :=
    Integrable.of_bound hF.1.aestronglyMeasurable 1 (Filter.Eventually.of_forall h1)
  have hstate : ∀ γ, d.active (E ∪ Bex) r γ →
      ‖(F γ - m) + d.generator (E ∪ Bex) r G γ‖ ≤ W := by
    intro γ hγ
    have hγE : d.active E r γ :=
      ⟨hγ.1, hγ.2.1, fun g hg => ⟨fun h => (hγ.2.2 g hg).1 (Or.inl h), (hγ.2.2 g hg).2⟩⟩
    set Φ : d.Word → ℂ := fun g => (d.rate E r γ g : ℂ) * d.delta E r G γ g with hΦ
    -- the rate vanishes wherever the difference is not the difference of the insertion
    have hform (E' : Set d.Word) (g : d.Word) :
        (d.rate E' r γ g : ℂ) * d.delta E' r G γ g =
          (d.rate E' r γ g : ℂ) * (G (Collection.insert γ g) - G γ) := by
      unfold StepData.rate StepData.delta
      split_ifs <;> simp
    have hΦm : Measurable Φ := by
      have hΦform : Φ = fun g =>
          (d.rate E r γ g : ℂ) * (G (Collection.insert γ g) - G γ) := funext fun g => hform E g
      rw [hΦform]
      have h1 : Measurable (fun g => d.rate E r γ g) :=
        hmeas.comp (measurable_const.prodMk measurable_id)
      have h3 : Measurable (fun g : d.Word => Collection.insert γ g) :=
        (HistoryRestriction.measurable_insert (d := d)).of_uncurry_left
      have h2 : Measurable (fun g : d.Word => G (Collection.insert γ g)) := hGm.comp h3
      exact (Complex.measurable_ofReal.comp h1).mul (h2.sub measurable_const)
    have hΦnorm (g : d.Word) : ENNReal.ofReal ‖Φ g‖ =
        ENNReal.ofReal (d.rate E r γ g) * ENNReal.ofReal ‖d.delta E r G γ g‖ := by
      simp only [hΦ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrate γ g)]
      exact ENNReal.ofReal_mul (hrate γ g)
    have hdelta4 (g : d.Word) : ENNReal.ofReal ‖d.delta E r G γ g‖ ≤
        ENNReal.ofReal (4 * coverWeight d A (α / 16) g) := by
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h0 : d.delta E r G γ g = 0
      · rw [h0, norm_zero]
        exact mul_nonneg (by norm_num) (HistoryRestriction.coverWeight_nonneg _ _ _)
      have h' := h0
      unfold StepData.delta at h'
      split_ifs at h' with ha
      · exact (hosc γ g ha).trans_eq (by ring)
      · exact absurd rfl h'
    have hΦint : Integrable Φ
        (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
      refine ⟨hΦm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp only [hΦnorm]
      refine (hint A hA 0 4 le_rfl (by norm_num) γ _ fun g _ _ => ?_).trans_lt
        ENNReal.ofReal_lt_top
      refine ⟨Or.inr ?_, hdelta4 g⟩
      rw [mul_zero]
      exact Nat.cast_nonneg _
    have hΦ' : (fun g => (d.rate (E ∪ Bex) r γ g : ℂ) * d.delta (E ∪ Bex) r G γ g) =
        Bexᶜ.indicator Φ := by
      funext g
      rw [hform]
      by_cases hg : g ∈ Bex
      · have h0 : d.rate (E ∪ Bex) r γ g = 0 := by
          unfold StepData.rate
          exact ite_eq_right fun h => h.2.2.1 (Or.inr hg)
        rw [Set.indicator_of_notMem (by simpa using hg), h0, Complex.ofReal_zero, zero_mul]
      · have heq : d.rate (E ∪ Bex) r γ g = d.rate E r γ g := by
          unfold StepData.rate
          exact if_congr
            ⟨fun h => ⟨hγE, h.2.1, fun h' => h.2.2.1 (Or.inl h'), h.2.2.2⟩,
              fun h => ⟨hγ, h.2.1, fun h' => h'.elim h.2.2.1 hg, h.2.2.2⟩⟩ rfl rfl
        rw [Set.indicator_of_mem (by simpa using hg), heq]
        exact (hform E g).symm
    have hgen : (F γ - m) + d.generator (E ∪ Bex) r G γ = -∫ g, Bex.indicator Φ g
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap := by
      have h1 := hGeq γ hγE
      rw [← h1, StepData.generator, StepData.generator, ite_eq_left hγE, ite_eq_left hγ, hΦ',
        integral_indicator hBex.compl, integral_indicator hBex, ← hΦ,
        ← integral_add_compl hBex hΦint]
      ring
    rw [hgen, norm_neg]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hW0 ?_)
    have hind (g : d.Word) : ENNReal.ofReal ‖Bex.indicator Φ g‖ =
        ENNReal.ofReal (d.rate E r γ g) *
          Bex.indicator (fun g => ENNReal.ofReal ‖d.delta E r G γ g‖) g := by
      by_cases hg : g ∈ Bex
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, hΦnorm]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, norm_zero,
          ENNReal.ofReal_zero, mul_zero]
    simp only [hind]
    refine (hint A hA l 4 (Nat.cast_nonneg _) (by norm_num) γ _ fun g _ hg => ?_).trans_eq
      (by rw [← hWdef])
    have hgB : g ∈ Bex := Set.mem_of_indicator_ne_zero hg
    rw [Set.indicator_of_mem hgB]
    refine ⟨?_, hdelta4 g⟩
    refine (hcond g hgB).imp_left fun hsub => ?_
    obtain ⟨z, hz, hzA⟩ := Finset.not_subset.mp hsub
    refine ⟨z, hz, ?_⟩
    obtain ⟨a, ha, hza⟩ := HistoryRestriction.exists_setDistance_singleton hA z
    have hlt : ¬siteDist z a ≤ l := fun h =>
      hzA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, h⟩)
    rw [hza]
    exact_mod_cast (not_le.mp hlt).le
  have htotal : (∫ γ, ((F γ - m) + d.generator (E ∪ Bex) r G γ) ∂d.π (E ∪ Bex) r) =
      (∫ γ, F γ ∂d.π (E ∪ Bex) r) - m := by
    have h1 : Integrable (fun γ => F γ - m) (d.π (E ∪ Bex) r) :=
      hFint.sub (integrable_const m)
    rw [integral_add h1 hLint, hL0, add_zero, integral_sub hFint (integrable_const m),
      integral_const, probReal_univ, one_smul]
  have h := norm_integral_le_of_norm_le_const (μ := d.π (E ∪ Bex) r)
    (f := fun γ => (F γ - m) + d.generator (E ∪ Bex) r G γ) (C := W) (hae.mono hstate)
  rw [htotal, probReal_univ, mul_one, norm_sub_rev] at h
  exact h

end SigmaModel
