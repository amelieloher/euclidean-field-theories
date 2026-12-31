module

public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Proofs.S1314.Cubic.LowRate
public import Phi44.Proofs.S1314.Cubic.TunedEnergy
public import Phi44.Proofs.S1314.Cubic.FixedLevelConsequences
public import Phi44.Proofs.S1314.Cubic.TunedDepth
public import Phi44.Proofs.S1314.Cubic.FormContinuity
import Phi44.Proofs.S1314.Cubic.RateComparison
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Lemma 13.10, the cubic integral

The rate identity compares the interacting resolvent to the
reference Wick-cube resolvent, whose Fourier sum has the continuum
value computed in lines 4864–4872.
-/

open Matrix MeasureTheory Filter Set
open scoped ENNReal Topology Matrix Interval

namespace Phi44.Proofs

public theorem cubicIntegral_of (h1 : Phi44.FlowExports.Stmt) (h2 : Phi44.TunedMass.Stmt)
    (h3 : Phi44.SourceResolvent.Stmt) (h4 : Phi44.FormResolvent.ExistsUnique.Stmt)
    (h5 : Phi44.GaussianChainComparison.Stmt) (h6 : Phi44.WickMoments.Stmt)
    (h7 : Phi44.OddObservable.Stmt) (h8 : Phi44.EnergyExpansion.Stmt)
    (h9 : Phi44.GaussianReference.Stmt) (h10 : Phi44.GaussianReference.alias.Stmt)
    (h11 : Phi44.ResponseUpToWavelength.Stmt) (h12 : Phi44.ResponseIdentities.Stmt)
    (h13 : Phi44.ResponseComparison.Stmt) (h14 : Phi44.TestedEquation.Stmt)
    (h15 : Phi44.AveragedGradients.Stmt) (_h16 : Phi44.ConditionalChainRule.Stmt)
    (_h17 : Phi44.TransferOfGradients.Stmt) (h18 : Phi44.ResponseFamily.ExistsUnique.Stmt)
    (_h19 : Phi44.TransferMatrix.ExistsUnique.Stmt) (_h20 : Phi44.SpinPotential.Regular.Stmt)
    (h21 : Phi44.ChainConsistency.Stmt) : Phi44.CubicIntegral.Stmt := by
  obtain ⟨B, hB, hGaussian⟩ := cubic_gaussian_momentum_uniform h9 h10
  have hLow := cubic_lowRate_of h2 h3 h4 h5 h11 h12 h13 h14 h15 h18 h21
  have hEnergy := cubic_tuned_energies h1 h2 h3 h5 h6 h7 h8 h9 h10
  have hOddSetup : TunedSetup.Eventually (fun D => Odd D.b) := by
    unfold TunedSetup.Eventually
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ ho =>
      Eventually.of_forall fun _ _ _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ho
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and h3
    (MobilityAux.tunedEventually_and hLow (MobilityAux.tunedEventually_and hEnergy
      (MobilityAux.tunedEventually_and MobilityAux.tunedEventually_three_le_b
        hOddSetup))))
  intro D ⟨hSrc, ⟨A, hA, hLow⟩, ⟨gE, hgE, hEnergy⟩, hD₃, hOddDepth⟩
  obtain ⟨gS, hgS, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hSrc.and hLow)
  let g₀ := min gS gE
  refine ⟨g₀, lt_min hgS hgE, ?_⟩
  intro ε hε
  obtain ⟨sMax, hsMax, hMassless⟩ := cubic_massless_gaussian_small_rate h9 h10 (show 0 < ε / 4 by positivity)
  let s₀ := min sMax 1
  have hs₀₁ : s₀ ≤ 1 := min_le_right ..
  refine ⟨s₀, lt_min hsMax zero_lt_one, ?_⟩
  intro s₁ hs₁
  let e := ε * s₁ / 8
  have he : 0 < e := mul_pos hε hs₁.1 |> fun h => div_pos h (by norm_num)
  let m (a : ℝ) := A ^ 2 * (a * (1 + Real.log (1 / a)) ^ 2) + 16 * (B * a)
  have hm : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (cubic_tendsto_lowRate_error.const_mul (A ^ 2)).add
      (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul B).const_mul 16)
    simpa only [m, id_eq, mul_zero, add_zero] using h
  obtain ⟨s₂, ha, ha₁, hma⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ s₁ ∧ m a < e := by
    have ht := (hm.eventually (gt_mem_nhds he)).and ((Iio_mem_nhds hs₁.1) |> mem_nhdsWithin_of_mem_nhds)
    obtain ⟨a, ⟨h₁, h₂⟩, h₃⟩ := (ht.and self_mem_nhdsWithin).exists
    exact ⟨a, h₃, h₂.le, h₁⟩
  obtain ⟨K, hK, hEnergy⟩ := hEnergy s₂ ha
  let δ := min s₂ (e / (4 * K))
  have hδ : 0 < δ := lt_min ha (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro g hg T j
  have hgS' : g ∈ Ioo 0 gS := ⟨hg.1, hg.2.trans_le (min_le_left ..)⟩
  have hgE' : g ∈ Ioo 0 gE := ⟨hg.1, hg.2.trans_le (min_le_right ..)⟩
  obtain ⟨hSrc, hLow⟩ := hSmall hgS'
  obtain ⟨ME, hME⟩ := hEnergy g hgE' T j
  obtain ⟨N₀, t₀, ht₀, hLimit⟩ := cubic_gaussian_fixed_level h9 h10 hD₃ hOddDepth j hs₁.1
    (show 0 < ε / 64 by positivity)
  obtain ⟨MD, hMD⟩ := cubic_tuned_depth D hD₃ j N₀ (D.ell j / Real.sqrt s₂) ht₀ (by positivity : 0 < e / (4 * K))
  refine ⟨max ME MD, ?_⟩
  intro M hM hM₁ hj hγδ s hs μ S z
  have hspos := hs₁.1.trans_le hs.1
  have hs₁' := hs.2.trans hs₀₁
  have has := ha₁.trans hs.1
  obtain ⟨hb, ho, hEven, ht, hm, hγ, hν, hC, hY, _⟩ :=
    hME M ((le_max_left ..).trans hM) hM₁ hj s has
  obtain ⟨hN, ht₁, hDeep, hDecay⟩ := hMD M ((le_max_right ..).trans hM)
  obtain ⟨_, _, _, hz, hExist⟩ := hSrc T M hM₁ 0 j hj
  refine ⟨hγ, hz, hExist s hspos, ?_⟩
  intro f G hf
  let N := D.levSide M j
  let γ := T.coup M j
  let ν := T.nu M j
  let t := schedAt D.b M D.θ j
  let μ₀ := refLaw D.b j N ν t
  let SS := cubicSectorSubmodule μ (0 : TorusSite N) hY
  have hSS : (SS : Set (TorusField N → ℂ)) = S := by
    change sectorPerp μ (0 : TorusSite N) = sectorPerp μ (foldMomentum (0 : TorusSite (D.side M)))
    rw [cubic_foldMomentum_zero]
  let F₀ (u : ℝ) (φ : TorusField N) : ℂ := cubicReferenceSolution D.b j N ν t u φ
  let G₀ (u : ℝ) (φ : TorusField N) (i : TorusSite N) : ℂ :=
    sitePartial i (cubicReferenceSolution D.b j N ν t u) φ
  have hChosen : ∀ u : ℝ, ∃ f' G', 0 < u → IsFormResolvent μ S u z f' G' := by
    intro u
    by_cases h : 0 < u
    · obtain ⟨f', G', h'⟩ := hExist u h
      exact ⟨f', G', fun _ => h'⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose F' G' h' using hChosen
  classical
  let F (u : ℝ) := if u = s then f else F' u
  let V (u : ℝ) := if u = s then G else G' u
  have hFV (u : ℝ) (hu : 0 < u) : IsFormResolvent μ S u z (F u) (V u) := by
    by_cases he : u = s
    · subst u
      simpa only [F, V, ite_true] using hf
    · simpa only [F, V, ite_eq_right he] using h' u hu
  have hFVs (u : ℝ) (hu : 0 < u) : IsFormResolvent μ SS u z (F u) (V u) := by
    rw [hSS]
    exact hFV u hu
  have hF₀G₀ (u : ℝ) (hu : 0 < u) : IsFormResolvent μ₀ (⊤ : Submodule ℝ (TorusField N → ℂ)) u
      (wickCube D.b j N ν t 0) (F₀ u) (G₀ u) := cubic_gaussian_form_resolvent j hC hu
  let A₁ (u : ℝ) := (sqNorm μ (F u)).toReal / γ ^ 2
  let A₀ (u : ℝ) := (sqNorm μ₀ (F₀ u)).toReal
  let E₁ (u : ℝ) := (sqNormField μ (V u)).toReal / γ ^ 2
  let E₀ (u : ℝ) := (sqNormField μ₀ (G₀ u)).toReal
  have hE := cubic_weak_form_rate_integrable μ SS z hf.1 F V hFVs ha has
  have hE₁ : IntervalIntegrable E₁ volume s₂ s := hE.div_const _
  have hE₀ : IntervalIntegrable E₀ volume s₂ s :=
    cubic_weak_form_rate_integrable μ₀ ⊤ _ (hF₀G₀ s₂ ha).1 F₀ G₀ hF₀G₀ ha has
  have hId : s ^ 2 * A₁ s = s₂ ^ 2 * A₁ s₂ + s₂ * E₁ s₂ - s * E₁ s + ∫ u in s₂..s, E₁ u := by
    have hI := cubic_weak_form_rate_integration μ SS z hf.1 F V hFVs ha has
    unfold A₁ E₁
    rw [intervalIntegral.integral_div]
    simp only [← mul_div_assoc, ← sub_div, ← add_div, hI]
  have hId₀ : s ^ 2 * A₀ s = s₂ ^ 2 * A₀ s₂ + s₂ * E₀ s₂ - s * E₀ s + ∫ u in s₂..s, E₀ u :=
    cubic_gaussian_rate_identity j hC ha has
  have hKE (u : ℝ) (hu : u ∈ Icc s₂ s) : |E₁ u - ν ^ 4 * E₀ u| ≤ K * (γ + (1 / 2 : ℝ) ^ (M - j)) :=
    (hME M ((le_max_left ..).trans hM) hM₁ hj u hu.1).2.2.2.2.2.2.2.2.2 (F u) (V u) (hFV u (ha.trans_le hu.1))
  have hU : s₂ ^ 2 * A₁ s₂ ≤ A ^ 2 * (s₂ * (1 + Real.log (1 / s₂)) ^ 2) := by
    have hh := hLow T M hM₁ j hj s₂ ⟨ha, ha₁.trans (hs₁.2.trans hs₀₁)⟩
      hγ (hγδ.trans (min_le_left ..)) hDeep (F s₂) (V s₂) (hFV s₂ ha)
    have hq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt s₂ * Real.sqrt (sqNorm μ (F s₂)).toReal by positivity) hh 2
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt ENNReal.toReal_nonneg, mul_pow, mul_pow] at hq
    unfold A₁
    rw [← mul_div_assoc]
    have hq' := mul_le_mul_of_nonneg_left hq ha.le
    have hγ' : 0 < γ := hγ
    apply (div_le_iff₀ (sq_pos_of_pos hγ')).mpr
    nlinarith only [hq']
  have hV : s₂ ^ 2 * A₀ s₂ ≤ B * s₂ :=
    (show s₂ ^ 2 * A₀ s₂ = s₂ * (s₂ * A₀ s₂) by ring).le.trans
      ((mul_le_mul_of_nonneg_left (hGaussian D.b hb ho N hEven j ν hν t ht hm s₂ ha) ha.le).trans_eq (mul_comm ..))
  have hν₄ : ν ^ 4 ≤ 16 := (pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1) hν.2 4).trans_eq (by norm_num)
  have hCmp := cubic_subtract_rate_identities ha.le has hs₁' (show 0 ≤ ν ^ 4 by positivity)
    A₁ A₀ E₁ E₀ hId hId₀ hE₁ hE₀ hKE (by unfold A₁; positivity) ENNReal.toReal_nonneg hU hV
  have hδ' : γ ≤ e / (4 * K) := hγδ.trans (min_le_right ..)
  have hKerr : 2 * (K * (γ + (1 / 2 : ℝ) ^ (M - j))) ≤ e := by
    have hd := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp hDecay
    have hg := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp hδ'
    linarith only [hd, hg]
  have hSharp : s ^ 2 * |A₁ s - ν ^ 4 * A₀ s| ≤ ε * s / 2 := by
    have hQ := mul_le_mul_of_nonneg_right hν₄ (mul_nonneg hB.le ha.le)
    have hh := mul_le_mul_of_nonneg_left hs.1 hε.le
    have hbnd : m s₂ + 2 * (K * (γ + (1 / 2 : ℝ) ^ (M - j))) ≤ e + e :=
      add_le_add hma.le hKerr
    calc
      _ ≤ m s₂ + 2 * (K * (γ + (1 / 2 : ℝ) ^ (M - j))) :=
        hCmp.trans (add_le_add (add_le_add le_rfl hQ) le_rfl)
      _ ≤ e + e := hbnd
      _ = ε * s₁ / 4 := by dsimp [e]; ring
      _ ≤ _ := by linarith only [hh, mul_nonneg hε.le hspos.le]
  have hrate : |s * A₁ s - s * (ν ^ 4 * A₀ s)| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hspos.le]
    apply le_of_mul_le_mul_left _ hspos
    nlinarith only [hSharp]
  let I := cubicMasslessGaussianNorm (D.b ^ j) (tau D.b j) s ν
  let w := s * ν ^ 4
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw' : w ≤ 16 := (mul_le_of_le_one_left (by positivity : 0 ≤ ν ^ 4) hs₁').trans hν₄
  have hFixed : |A₀ s - I| ≤ ε / 64 := hLimit N hN hEven ν hν t ht ht₁ hm s ⟨hs.1, hs₁'⟩
  have hAng : |w * A₀ s - w * I| ≤ ε / 4 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul hw' hFixed (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hValue : |w * I - cubicIntegral| ≤ ε / 4 := by
    simpa only [w, I, mul_assoc] using hMassless D.b hb ho j ν hν s ⟨hspos, hs.2.trans (min_le_left ..)⟩
  have hcont : |s * (ν ^ 4 * A₀ s) - cubicIntegral| ≤ ε / 2 := by
    rw [← mul_assoc]
    exact ((abs_sub_le (w * A₀ s) (w * I) cubicIntegral).trans (add_le_add hAng hValue)).trans_eq (by ring)
  have hsum := (abs_sub_le (s * A₁ s) (s * (ν ^ 4 * A₀ s)) cubicIntegral).trans
    (add_le_add hrate hcont)
  simpa only [A₁, F, ite_true, ← mul_div_assoc, mul_comm, div_mul_eq_mul_div, add_halves] using hsum

end Phi44.Proofs
