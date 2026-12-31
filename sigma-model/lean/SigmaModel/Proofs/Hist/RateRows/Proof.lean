module

public import SigmaModel.Statements.Hist.Rates
import SigmaModel.Proofs.Hist.RateRows.Geometry
import SigmaModel.Proofs.Hist.RateRows.WordSupport

/-!
# HistoryRateRows (P2:L2072–2080)

A nearest pair charges the rate change to a site of each history. Summing over
all such sites allows the one-site word budget to be used without a selection.
-/

public section

open Filter MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal Topology

namespace SigmaModel.HistoryRateRows

noncomputable section

variable {X Y J : Type} {R n : ℕ}
  {d : StepData X Y (Site R R) J n}

private theorem coverWeight_le {A : Finset (Site R R)} (hA : A.Nonempty)
    {u : ℝ} (hu : 0 ≤ u) (h : d.Word) {y z : Site R R} (hz : z ∈ h.sites) :
    coverWeight d A u h ≤ (h.sites.card : ℝ) *
      Real.exp (u * ((setDiameter h.sites : ℝ) + siteDist y z)) *
      Real.exp (-u * setDistance {y} A) := by
  unfold coverWeight
  -- Bound each cover summand by the cost of going through the nearest pair.
  calc
    _ ≤ ∑ _q ∈ h.sites, Real.exp (u * ((setDiameter h.sites : ℝ) + siteDist y z)) *
        Real.exp (-u * setDistance {y} A) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← Real.exp_add, Real.exp_le_exp]
      have hdist : setDistance {y} A ≤ siteDist y z + setDiameter h.sites + setDistance {q} A := by
        have h₁ := singleton_setDistance_le hA y q
        have h₂ := CompactLocalCentres.siteDist_triangle y z q
        have h₃ := siteDist_le_setDiameter hz hq
        omega
      have hdist' : (setDistance {y} A : ℝ) ≤
          (siteDist y z : ℝ) + setDiameter h.sites + setDistance {q} A := by
        exact_mod_cast hdist
      linarith [mul_le_mul_of_nonneg_left hdist' hu]
    _ = _ := by simp [mul_assoc]

private theorem spatialWeight_le {u : ℝ} (hu : 0 ≤ u) (x : Site R R)
    (g h : d.Word) {y z : Site R R} (hy : y ∈ g.sites) (hz : z ∈ h.sites) :
    (h.sites.card : ℝ) / spatialWeight d x u h ≤ (h.sites.card : ℝ) *
      Real.exp (u * ((setDiameter h.sites : ℝ) + siteDist y z)) *
      Real.exp (u * g.sites.sup (siteDist x)) := by
  rw [spatialWeight, div_eq_mul_inv, neg_mul, Real.exp_neg, inv_inv, mul_assoc,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.exp_le_exp]
  have hdist : h.sites.sup (siteDist x) ≤
      setDiameter h.sites + siteDist y z + g.sites.sup (siteDist x) := by
    apply Finset.sup_le
    intro q hq
    have h₁ := CompactLocalCentres.siteDist_triangle x y q
    have h₂ := CompactLocalCentres.siteDist_triangle y z q
    have h₃ := siteDist_le_setDiameter hz hq
    have h₄ := Finset.le_sup (f := siteDist x) hy
    omega
  have hdist' : ((h.sites.sup (siteDist x) : ℕ) : ℝ) ≤
      (setDiameter h.sites : ℝ) + siteDist y z + g.sites.sup (siteDist x) := by
    exact_mod_cast hdist
  linarith [mul_le_mul_of_nonneg_left hdist' hu]

private structure WeightProfile (g : d.Word) (u : ℝ) (w : d.Word → ℝ) where
  coeff : Site R R → ℝ
  coeff_nonneg : ∀ y, 0 ≤ coeff y
  nonneg : ∀ h, 0 ≤ w h
  measurable : Measurable w
  sum_coeff : ∑ y ∈ g.sites, coeff y = w g
  bound : ∀ h y z, y ∈ g.sites → z ∈ h.sites →
    w h ≤ (h.sites.card : ℝ) * Real.exp (u * ((setDiameter h.sites : ℝ) + siteDist y z)) *
      coeff y

private theorem weights_have_profile (g : d.Word) {u : ℝ} (hu : 0 ≤ u)
    {w : d.Word → ℝ}
    (hw : (∃ A : Finset (Site R R), A.Nonempty ∧ w = coverWeight d A u) ∨
      (∃ x : Site R R, w = fun h => h.sites.card / spatialWeight d x u h)) :
    Nonempty (WeightProfile g u w) := by
  rcases hw with ⟨A, hA, rfl⟩ | ⟨x, rfl⟩
  · refine ⟨⟨fun y => Real.exp (-u * setDistance {y} A), fun _ => (Real.exp_pos _).le,
      fun h => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le), ?_, rfl, ?_⟩⟩
    · exact measurable_word_shape (fun s => ∑ y ∈ s.1.biUnion (fun j => (d.rules j).patch),
        Real.exp (-u * setDistance {y} A))
    · intro h y z _ hz
      exact coverWeight_le hA hu h hz
  · refine ⟨⟨fun _ => Real.exp (u * g.sites.sup (siteDist x)), fun _ => (Real.exp_pos _).le,
      fun h => div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le, ?_, ?_, ?_⟩⟩
    · exact measurable_word_shape (fun s =>
        let S := s.1.biUnion (fun j => (d.rules j).patch)
        (S.card : ℝ) / Real.exp (-u * S.sup (siteDist x)))
    · rw [Finset.sum_const, nsmul_eq_mul, spatialWeight, div_eq_mul_inv, neg_mul,
        Real.exp_neg, inv_inv]
    · exact fun h _ _ => spatialWeight_le hu x g h

private def wordEnvelope (c p : ℝ) (h : d.Word) : ℝ :=
  Real.exp (-c * d.b * h.1.count + p * (h.1.count + setDiameter h.sites))

private def siteEnvelope (c p : ℝ) (z : Site R R) : d.Word → ℝ≥0∞ :=
  {h : d.Word | z ∈ h.sites}.indicator fun h => ENNReal.ofReal (wordEnvelope c p h)

private theorem measurable_site_mem (z : Site R R) :
    MeasurableSet {h : d.Word | z ∈ h.sites} := by
  apply Measurable.setOf
  exact measurable_word_shape (fun s => z ∈ s.1.biUnion (fun j => (d.rules j).patch))

private theorem measurable_siteEnvelope (c p : ℝ) (z : Site R R) :
    Measurable (siteEnvelope (d := d) c p z) := by
  apply Measurable.indicator _ (measurable_site_mem z)
  exact measurable_word_shape (fun s =>
    let S := s.1.biUnion (fun j => (d.rules j).patch)
    ENNReal.ofReal (Real.exp (-c * d.b * s.count + p * (s.count + setDiameter S))))

private def radial (α : ℝ) (y z : Site R R) : ℝ :=
  Real.exp (-(α / 4) * siteDist y z)

private theorem pair_bound {α B K c u : ℝ} (hα : 0 < α) (huα : u ≤ α / 16)
    (hB : 0 ≤ B) (hK : 0 ≤ K) {g h : d.Word} {w : d.Word → ℝ}
    (profile : WeightProfile g u w) {y z : Site R R}
    (hy : y ∈ g.sites) (hz : z ∈ h.sites)
    (hcard : (h.sites.card : ℝ) ≤ K * Real.exp (α / 4 * setDiameter h.sites))
    {v : ℝ} (hv : v ≤ B * Real.exp (-c * d.b * h.1.count - α * siteDist y z / 2)) :
    v * w h ≤ (B * K * profile.coeff y * radial α y z) * wordEnvelope c (α / 2) h := by
  let k : ℝ := h.1.count
  let D : ℝ := setDiameter h.sites
  let δ : ℝ := siteDist y z
  have hδ : 0 ≤ δ := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right huα (show 0 ≤ D + δ by positivity)
  have h₂ := mul_nonneg hα.le (show 0 ≤ k + D + δ by positivity)
  have h₃ := mul_nonneg hα.le hk
  have hw : w h ≤ K * Real.exp (α / 4 * D) * Real.exp (u * (D + δ)) * profile.coeff y := by
    refine (profile.bound h y z hy hz).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le) (profile.coeff_nonneg y)
  calc
    v * w h ≤ (B * Real.exp (-c * d.b * k - α * δ / 2)) *
        (K * Real.exp (α / 4 * D) * Real.exp (u * (D + δ)) * profile.coeff y) :=
      mul_le_mul hv hw (profile.nonneg h) (by positivity)
    _ = B * K * profile.coeff y *
        (Real.exp (-c * d.b * k - α * δ / 2) * Real.exp (α / 4 * D) *
          Real.exp (u * (D + δ))) := by ring
    _ ≤ _ := by
      unfold radial wordEnvelope
      rw [mul_assoc (B * K * profile.coeff y), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by have := profile.coeff_nonneg y; positivity)
      rw [Real.exp_le_exp]
      change -c * d.b * k - α * δ / 2 + α / 4 * D + u * (D + δ) ≤
        -(α / 4) * δ + (-c * d.b * k + α / 2 * (k + D))
      nlinarith only [h₁, h₂, h₃]

private def rowKernel (α B K a : ℝ) (y z : Site R R) : ℝ :=
  B * K * a * radial α y z

variable [NeZero R]

section Pointwise

variable [Fintype J] [LinearOrder J]

private theorem row_pointwise {α B K c u : ℝ} (hα : 0 < α) (huα : u ≤ α / 16)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hspace : ∀ y : Site R R, ∑ z, radial α y z ≤ K)
    {g : d.Word} (hg : g.sites.Nonempty) {w : d.Word → ℝ}
    (profile : WeightProfile g u w) {f : d.Word → ℝ}
    (hsites : ∀ h : d.Word, h.IsHistory d.cap → h.sites.Nonempty)
    (hbound : ∀ h : d.Word, h.IsHistory d.cap →
      f h ≤ B * Real.exp (-c * d.b * h.1.count - α * setDistance h.sites g.sites / 2))
    (hzero : ∀ h : d.Word, ¬ h.IsHistory d.cap → f h = 0) (h : d.Word) :
    ENNReal.ofReal (f h * w h) ≤
      ∑ y ∈ g.sites, ∑ z : Site R R,
        ENNReal.ofReal (rowKernel α B K (profile.coeff y) y z) *
          siteEnvelope c (α / 2) z h := by
  classical
  by_cases hh : h.IsHistory d.cap
  · obtain ⟨z, hz, y, hy, he⟩ := exists_siteDist_eq_setDistance (hsites h hh) hg
    rw [SquareTorus.siteDist_comm z y] at he
    have hcard := card_le_exp_diameter hz (show 0 ≤ α / 4 by positivity) (hspace z)
    have hrate := hbound h hh
    rw [he] at hrate
    calc
      _ ≤ ENNReal.ofReal (rowKernel α B K (profile.coeff y) y z) *
          siteEnvelope c (α / 2) z h := by
        rw [siteEnvelope, Set.indicator_of_mem (show h ∈ {h : d.Word | z ∈ h.sites} from hz),
          ← ENNReal.ofReal_mul (show 0 ≤ rowKernel α B K (profile.coeff y) y z by
            have := profile.coeff_nonneg y
            unfold rowKernel radial
            positivity)]
        exact ENNReal.ofReal_le_ofReal (pair_bound hα huα hB hK profile hy hz hcard hrate)
      _ ≤ ∑ z : Site R R, ENNReal.ofReal (rowKernel α B K (profile.coeff y) y z) *
          siteEnvelope c (α / 2) z h :=
        Finset.single_le_sum (f := fun z => ENNReal.ofReal (rowKernel α B K (profile.coeff y) y z) *
          siteEnvelope c (α / 2) z h) (fun _ _ => zero_le) (Finset.mem_univ z)
      _ ≤ _ := Finset.single_le_sum (f := fun y => ∑ z : Site R R,
        ENNReal.ofReal (rowKernel α B K (profile.coeff y) y z) *
          siteEnvelope c (α / 2) z h) (fun _ _ => zero_le) hy
  · simp [hzero h hh]

end Pointwise

private theorem integrated_site_row (μ : Measure d.Word) {α B K a c M : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (ha : 0 ≤ a) (hM : 0 ≤ M) (y : Site R R)
    (hspace : ∑ z : Site R R, radial α y z ≤ K)
    (hmass : ∀ z, ∫⁻ h, siteEnvelope c (α / 2) z h ∂μ ≤ ENNReal.ofReal M) :
    (∫⁻ h, ∑ z : Site R R,
      ENNReal.ofReal (rowKernel α B K a y z) * siteEnvelope c (α / 2) z h ∂μ) ≤
      ENNReal.ofReal (B * K * K * M * a) := by
  have hradial (z : Site R R) : 0 ≤ rowKernel α B K a y z := by
    unfold rowKernel radial
    positivity
  rw [lintegral_finsetSum Finset.univ (f := fun z h =>
    ENNReal.ofReal (rowKernel α B K a y z) * siteEnvelope c (α / 2) z h)
    (fun z _ => measurable_const.mul (measurable_siteEnvelope c (α / 2) z))]
  calc
    _ ≤ ∑ z : Site R R, ENNReal.ofReal (rowKernel α B K a y z) * ENNReal.ofReal M := by
      apply Finset.sum_le_sum
      intro z _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hmass z
    _ = ENNReal.ofReal (∑ z : Site R R, rowKernel α B K a y z * M) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (hradial z) hM)]
      exact Finset.sum_congr rfl (fun z _ => (ENNReal.ofReal_mul (hradial z)).symm)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he : (∑ z : Site R R, rowKernel α B K a y z * M) =
          (B * K * a * M) * ∑ z : Site R R, radial α y z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        unfold rowKernel
        ring
      rw [he]
      calc
        _ ≤ (B * K * a * M) * K :=
          mul_le_mul_of_nonneg_left hspace (by positivity)
        _ = _ := by ring

private theorem integrated_row (μ : Measure d.Word) {α B K c M u : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hspace : ∀ y : Site R R, ∑ z, radial α y z ≤ K)
    (hmass : ∀ z, ∫⁻ h, siteEnvelope c (α / 2) z h ∂μ ≤ ENNReal.ofReal M)
    {g : d.Word} {w : d.Word → ℝ} (profile : WeightProfile g u w)
    {f : d.Word → ℝ} (hf : Measurable f) (hf₀ : ∀ h, 0 ≤ f h)
    (hpoint : ∀ h : d.Word, ENNReal.ofReal (f h * w h) ≤
      ∑ y ∈ g.sites, ∑ z : Site R R,
        ENNReal.ofReal (rowKernel α B K (profile.coeff y) y z) *
          siteEnvelope c (α / 2) z h) :
    (∫ h, f h * w h ∂μ) ≤ B * K * K * M * w g := by
  classical
  let F (y : Site R R) (h : d.Word) :=
    ∑ z : Site R R, ENNReal.ofReal (rowKernel α B K (profile.coeff y) y z) *
      siteEnvelope c (α / 2) z h
  have hF (y : Site R R) : Measurable (F y) := by
    apply Finset.measurable_sum
    intro z _
    exact measurable_const.mul (measurable_siteEnvelope c (α / 2) z)
  have hle : (∫⁻ h, ENNReal.ofReal (f h * w h) ∂μ) ≤ ENNReal.ofReal (B * K * K * M * w g) := by
    calc
      _ ≤ ∫⁻ h, ∑ y ∈ g.sites, F y h ∂μ := lintegral_mono hpoint
      _ = ∑ y ∈ g.sites, ∫⁻ h, F y h ∂μ := lintegral_finsetSum _ (fun y _ => hF y)
      _ ≤ ∑ y ∈ g.sites, ENNReal.ofReal (B * K * K * M * profile.coeff y) :=
        Finset.sum_le_sum fun y _ =>
          integrated_site_row μ hB hK (profile.coeff_nonneg y) hM y (hspace y) hmass
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun y _ => mul_nonneg (by positivity) (profile.coeff_nonneg y)),
          ← Finset.mul_sum, profile.sum_coeff]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun h => mul_nonneg (hf₀ h) (profile.nonneg h)))
    (hf.mul profile.measurable).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by have := profile.nonneg g; positivity))

private theorem eventually_small_row {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ b : ℝ in atTop, D * Real.exp (-c * b / 2) ≤ 1 / 2 := by
  have hl : Tendsto (fun b : ℝ => (-c / 2) * b) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have ht : Tendsto (fun b : ℝ => D * Real.exp (-c * b / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_mul_eq_mul_div] using
      (Real.tendsto_exp_atBot.comp hl).const_mul D
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with b hb
  exact hb.le

/-- Weighted row contraction from the rate variation estimate and the one-site word sum. -/
theorem proof_of (hRates : HistoryBirthRates.Stmt) (hSum : HistoryWordSum.Stmt) :
    HistoryRateRows.Stmt := by
  classical
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B, c, bRate, hB, hc, hbRate, hRates⟩ :=
    hRates n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨D, bSum, hD, _, hSum⟩ :=
    hSum n hn C P c₀ cPath hC hc₀ hcPath (α / 2) c (by positivity) hc
  obtain ⟨K, hK, hSpace⟩ := CompactLocalCentres.exp_siteDist_sum (a := α / 4) (by positivity)
  obtain ⟨bSmall, hSmall⟩ := eventually_atTop.mp (eventually_small_row hc (B * K * K * D))
  refine ⟨max bRate (max bSum bSmall), hbRate.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hRules hSmooth hIncoming E hE r hr γ g hg u hu huu w hw
  obtain ⟨profile⟩ := weights_have_profile g hu hw
  have hb₁ : bRate ≤ d.b := (le_max_left _ _).trans hb
  have hb₂ : bSum ≤ d.b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb₃ : bSmall ≤ d.b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨_, hMeas, hVariation⟩ :=
    hRates R hR X Y J d hb₁ hRules hSmooth hIncoming E hE r hr
  let μ : Measure d.Word := historyReference (rules := d.rules) (budget := d.budget) d.cap
  let M := D * Real.exp (-c * d.b / 2)
  let f (h : d.Word) := |d.rate E r (Collection.insert γ g) h - d.rate E r γ h|
  have hf : Measurable f := by
    have hdiff : Measurable (fun h : d.Word =>
        d.rate E r (Collection.insert γ g) h - d.rate E r γ h) :=
      (hMeas.comp (measurable_const.prodMk measurable_id)).sub
        (hMeas.comp (measurable_const.prodMk measurable_id))
    simpa only [f, Real.norm_eq_abs] using hdiff.norm
  have hsites (h : d.Word) (hh : h.IsHistory d.cap) : h.sites.Nonempty :=
    history_sites_nonempty (fun j => (hRules.moving j).1.mono (hRules.locality j).1) hh
  have hzero (h : d.Word) (hh : ¬ h.IsHistory d.cap) : f h = 0 := by
    have hrate (δ : d.Collection) : d.rate E r δ h = 0 := by
      unfold StepData.rate
      split
      · rename_i hvalid
        exact (hh hvalid.2.1).elim
      · rfl
    simp [f, hrate]
  have hmass (z : Site R R) : (∫⁻ h, siteEnvelope c (α / 2) z h ∂μ) ≤ ENNReal.ofReal M := by
    rw [siteEnvelope, lintegral_indicator (measurable_site_mem z)]
    exact hSum R hR X Y J d hb₂ hRules hSmooth z
  have hpoint := row_pointwise hα huu hB.le (by linarith : 0 ≤ K) (hSpace R)
    (hsites g hg.2.1) profile hsites (fun h hh => hVariation γ h g hg hh) hzero
  have hInt := integrated_row μ hB.le (by linarith : 0 ≤ K) (by dsimp [M]; positivity)
    (hSpace R) hmass profile hf (fun h => abs_nonneg _) hpoint
  refine hInt.trans ?_
  calc
    B * K * K * M * w g = (B * K * K * D * Real.exp (-c * d.b / 2)) * w g := by
      dsimp [M]
      ring
    _ ≤ (1 / 2) * w g := mul_le_mul_of_nonneg_right (hSmall d.b hb₃) (profile.nonneg g)
    _ = w g / 2 := by ring

end

end SigmaModel.HistoryRateRows
