module

public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Proofs.Hist.Restriction.Weighted
public import SigmaModel.Proofs.Hist.Balance.Insertion
public import SigmaModel.Proofs.Hist.Balance.Generator
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# HistoryLocalCovariance: l.hist.local/cov (P2:L2143–2145, L2170–2174)

The covariance of two local tests is the Dirichlet pairing of the inverse of the
first with the second. Palm balance turns it into an integral over added histories,
which must meet the second test set and are weighted by their covering of the first:
the restriction integral of u.hist.restrict at the distance of the two sets.

The inverse, its oscillation, the birth rates and the word bounds are taken from
their statements; normalisation, stationarity and Palm balance are proved in this
library.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ComplexConjugate

namespace SigmaModel

theorem HistoryLocalCovariance.proof_of (hExists : HistoryInverseExists.Stmt)
    (hOsc : HistoryInverseOscillation.Stmt) (hRate : HistoryBirthRates.Stmt)
    (hSum : HistoryWordSum.Stmt) (hCount : HistoryWordCount.Stmt) :
    HistoryLocalCovariance.Stmt := by
  intro α hα
  refine ⟨α / 32, by positivity, fun n hn C P c₀ cPath sStar hC hc₀ hcP => ?_⟩
  obtain ⟨B, c, bW, hB, hc, hbW, hW⟩ := HistoryRestriction.birth_integral_le hRate hSum hCount
    hα hn C P c₀ cPath sStar hC hc₀ hcP zero_lt_one
  obtain ⟨bE, _, hEx⟩ := hExists n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨bO, _, hO⟩ := hOsc n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨8 * B, c, max bW (max bE bO), by positivity, hc, hbW.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hP hS hI E hE r hr A D hA _ F G hF hG hF1 hG1
  classical
  have hbW' : bW ≤ d.b := (le_max_left _ _).trans hb
  have hbE : bE ≤ d.b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbO : bO ≤ d.b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨hrate0, -, hint⟩ := hW R hR X Y J d hbW' hP hS hI E hE r hr
  have hFb : boundedTest F := ⟨1, zero_le_one, hF1⟩
  obtain ⟨H, hH, -⟩ := (hEx R hR X Y J d hbE hP hS hI E hE).1 r hr F hF.1 hFb
  have hosc := hO R hR X Y J d hbO hP hS hI E hE r hr F H hF.1 hFb hH (α / 16) 2 A
    (by positivity) le_rfl zero_le_two hA
    (fun γ g _ => HistoryRestriction.norm_delta_le_coverWeight hF hF1 _ E r γ g)
  obtain ⟨hHm, hHb, -, hHeq, -⟩ := hH
  obtain ⟨-, -, -, -, -, hN⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS E hE
  obtain ⟨-, -, hprob, hae⟩ := hN r hr
  obtain ⟨-, hbal⟩ :=
    HistoryGeneratorBalance.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS E hE r hr
  obtain ⟨mF, hmF⟩ : ∃ m : ℂ, ∫ γ, F γ ∂d.π E r = m := ⟨_, rfl⟩
  obtain ⟨mG, hmG⟩ : ∃ m : ℂ, ∫ γ, G γ ∂d.π E r = m := ⟨_, rfl⟩
  rw [hmF] at hHeq
  have hG'm : Measurable (fun γ => G γ - mG) := hG.1.sub measurable_const
  have hG'b : boundedTest (fun γ => G γ - mG) :=
    ⟨1 + ‖mG‖, by positivity, fun γ => (norm_sub_le _ _).trans (by linarith [hG1 γ])⟩
  obtain ⟨-, -, -, hpair⟩ := hbal H (fun γ => G γ - mG) hHm hG'm hHb hG'b
  simp only [sub_sub_sub_cancel_right] at hpair
  have hcov : histCov (d.π E r) F G = conj (∫ γ, ∑ j ∈ members γ,
      conj (G γ - G (Collection.erase γ j)) * (H γ - H (Collection.erase γ j)) ∂d.π E r) := by
    rw [← hpair, ← integral_conj, histCov, hmF, hmG]
    refine integral_congr_ae (hae.mono fun γ hγ => ?_)
    simp only [map_mul, Complex.conj_conj, ← hHeq γ hγ]
    ring
  rw [hcov, RCLike.norm_conj]
  -- the Palm balance with the product of the two insertion differences
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : d.Collection × d.Word → ℝ≥0∞, Φ = fun z =>
      ENNReal.ofReal (‖G (Collection.insert z.1 z.2) - G z.1‖ *
        ‖H (Collection.insert z.1 z.2) - H z.1‖) := ⟨_, rfl⟩
  have hΦm : Measurable Φ := by
    have hins : Measurable (fun z : d.Collection × d.Word => Collection.insert z.1 z.2) :=
      HistoryRestriction.measurable_insert (d := d)
    have h1 : Measurable (fun z : d.Collection × d.Word =>
        G (Collection.insert z.1 z.2) - G z.1) :=
      (hG.1.comp hins).sub (hG.1.comp measurable_fst)
    have h2 : Measurable (fun z : d.Collection × d.Word =>
        H (Collection.insert z.1 z.2) - H z.1) :=
      (hHm.comp hins).sub (hHm.comp measurable_fst)
    rw [hΦ]
    exact (h1.norm.mul h2.norm).ennreal_ofReal
  have hpalm := HistoryInsertionBalance.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS
    E hE r hr Φ hΦm
  have hterm : ∀ γ, d.active E r γ →
      ENNReal.ofReal ‖∑ j ∈ members γ, conj (G γ - G (Collection.erase γ j)) *
          (H γ - H (Collection.erase γ j))‖ ≤
        ∑ j : J, match γ j with
          | Sum.inl _ => 0
          | Sum.inr g => Φ (Collection.erase γ j, g) := by
    intro γ hγ
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset (Finset.subset_univ (members γ)))
    have hsome : (γ j).isRight = true := (Finset.mem_filter.mp hj).2
    obtain ⟨g, hg⟩ := Sum.isRight_iff.mp hsome
    obtain ⟨hhist, hjg, hmin⟩ := hγ.2.1.1 j g hg
    have hne : g.1.failures.Nonempty := ⟨j, hjg⟩
    have hmin' : g.1.failures.min' hne = j :=
      le_antisymm (Finset.min'_le _ _ hjg) (hmin _ (Finset.min'_mem _ _))
    have hins : Collection.insert (Collection.erase γ j) g = γ := by
      rw [Collection.insert, dite_eq_left hne, hmin', Collection.erase, Function.update_idem,
        ← hg, Function.update_eq_self]
    simp only [hg, hΦ, hins, norm_mul, RCLike.norm_conj, le_refl]
  have hinner (γ : d.Collection) :
      ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * Φ (γ, g)
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
      ENNReal.ofReal (8 * B * A.card *
        Real.exp (-c * d.b - α / 32 * setDistance A D)) := by
    have heq (g : d.Word) : ENNReal.ofReal (d.rate E r γ g) * Φ (γ, g) =
        ENNReal.ofReal (d.rate E r γ g) *
          ENNReal.ofReal (‖d.delta E r G γ g‖ * ‖d.delta E r H γ g‖) := by
      simp only [hΦ]
      unfold StepData.rate StepData.delta
      split_ifs <;> simp
    simp only [heq]
    refine hint A hA (setDistance A D) 8 (Nat.cast_nonneg _) (by norm_num) γ _ fun g _ hg => ?_
    have hHd : ‖d.delta E r H γ g‖ ≤ 4 * coverWeight d A (α / 16) g := by
      by_cases h0 : d.delta E r H γ g = 0
      · rw [h0, norm_zero]
        exact mul_nonneg (by norm_num) (HistoryRestriction.coverWeight_nonneg _ _ _)
      have h' := h0
      unfold StepData.delta at h'
      split_ifs at h' with ha
      · exact (hosc γ g ha).trans_eq (by ring)
      · exact absurd rfl h'
    have hGd := HistoryRestriction.norm_delta_localTest_le hG hG1 E r γ g
    have hmeet : (g.sites ∩ D).Nonempty := by
      by_contra h
      rw [ite_eq_right h] at hGd
      refine hg ?_
      rw [le_antisymm hGd (norm_nonneg _), zero_mul, ENNReal.ofReal_zero]
    rw [ite_eq_left hmeet] at hGd
    refine ⟨Or.inl ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · obtain ⟨z, hz⟩ := hmeet
      rw [Finset.mem_inter] at hz
      refine ⟨z, hz.1, ?_⟩
      obtain ⟨a, ha, hza⟩ := HistoryRestriction.exists_setDistance_singleton hA z
      rw [hza, SquareTorus.siteDist_comm]
      exact_mod_cast HistoryRestriction.setDistance_le_siteDist ha hz.2
    · refine (mul_le_mul hGd hHd (norm_nonneg _) zero_le_two).trans_eq ?_
      ring
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  refine (lintegral_mono_ae (hae.mono hterm)).trans ?_
  refine hpalm.trans_le ((lintegral_mono hinner).trans_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]

end SigmaModel
