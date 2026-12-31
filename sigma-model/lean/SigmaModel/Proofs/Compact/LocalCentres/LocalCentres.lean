module

public import SigmaModel.Proofs.Compact.LocalCentres.FinalEstimates
public import SigmaModel.Proofs.Compact.LocalCentres.Scales
public import SigmaModel.Proofs.Compact.Minimum.Minimum
public import SigmaModel.Proofs.Compact.MinimumMatch.Locality
public import SigmaModel.Proofs.Compact.MinimumMatch.Match
public import SigmaModel.Proofs.Compact.Fold.BoxRetraction
public import SigmaModel.Proofs.Compact.Fold.FoldContract
public import SigmaModel.Proofs.Compact.Covariance.Covariance
public import SigmaModel.Proofs.Compact.Covariance.Prediction

/-!
# CompactLocalCentres (P2:L1008–1016, L1076–1093)

The two grids use one common family of patch approximants. The minimum
comparison controls the value errors at all the common representatives.
-/

public section

open SigmaModel.Compact SigmaModel.CompactLocalCentres

namespace SigmaModel

theorem CompactLocalCentres.proof : CompactLocalCentres.Stmt := by
  intro n hn φ hφ cstar Cstar csp agr hcstar hCstar hcsp hagr
  obtain ⟨Lmin, hLmin, hminimum⟩ := CompactMinimum.proof n hn φ hφ
    cstar Cstar csp hcstar hCstar hcsp
  obtain ⟨Dpred, τpred, hDpred, hτpred, hprediction⟩ :=
    CompactPredictionTransfer.proof n hn cstar Cstar hcstar hCstar
  let L₀ := max Lmin 1000001
  refine ⟨L₀, by dsimp [L₀]; omega, ?_⟩
  intro L hL C rate hC hrate
  have hL10 : 10 ≤ L := by dsimp [L₀] at hL; omega
  have hLlarge : 1000000 < L := by dsimp [L₀] at hL; omega
  obtain ⟨Dmin, ηmin, τmin, hDmin, hηmin, hτmin, hτmin', hminimum⟩ :=
    hminimum L ((le_max_left _ _).trans hL) C rate hC hrate
  obtain ⟨Dmatch, ηmatch, τmatch, hDmatch, hηmatch, hτmatch, hτmatch', hmatching⟩ :=
    CompactMinimumMatch.proof n hn φ hφ cstar Cstar csp hcstar hCstar hcsp L hL10
      C rate agr hC hrate hagr
  obtain ⟨Dloc, ηloc, τloc, hDloc, hηloc, hτloc, hτloc', hlocality⟩ :=
    CompactMinimumLocality.proof n hn φ hφ cstar Cstar csp hcstar hCstar hcsp
      L hL10 C rate agr hC hrate hagr
  obtain ⟨_, _, _, _, _, _, hcov⟩ := CompactCovariance.proof φ hφ
    cstar Cstar csp hcstar hCstar hcsp L hL10
  let Bnear := 1 + Dmin + 16 * Dpred
  have hBnear : 0 < Bnear := by dsimp [Bnear]; positivity
  obtain ⟨Bpatch, hBpatch, hpatch⟩ := uniform_patchFamily CompactBoxRetraction.proof
    n Dmin ηmin Dloc ηloc Bnear hDmin hηmin
  let ηpatch := ηmin / 12
  have hηpatch : 0 < ηpatch := by dsimp [ηpatch]; positivity
  obtain ⟨Cev, hCev, hev⟩ := witness_family_low n Bpatch ηpatch
    (hDmin.trans_le hBpatch) hηpatch
  let Cjet := max Dmin Cev
  let ρ := min ηmin (ηpatch / 6)
  let a := min (ρ / 4) (min (cstar / 4) (ηloc / 4))
  have hCjet : 0 < Cjet := hDmin.trans_le (le_max_left _ _)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have haρ : a ≤ ρ / 4 := min_le_left _ _
  have hac : a ≤ cstar / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have haloc : a ≤ ηloc / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Bmajor, hBmajor, hmajor⟩ := refined_centre_uniform CompactFoldContract.proof n hn
    a ρ cstar ηloc Cjet Cstar (2 * Dloc) ha (by linarith) (by linarith)
    (by linarith) hCjet hCstar (by positivity)
  let Dfinal := max Cjet Bmajor
  let τ₀ := min τmin (min τmatch (min τloc (min (τpred / 8)
    (min (1 / (4 * Bnear)) (min (1 / (16 * Dpred)) (1 / 2))))))
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτ₀' : τ₀ < 1 := by
    dsimp [τ₀]
    exact lt_of_le_of_lt (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans
      (min_le_right _ _) |>.trans (min_le_right _ _) |>.trans (min_le_right _ _) |>.trans
      (min_le_right _ _)) (by norm_num)
  refine ⟨Dfinal, a, τ₀, hCjet.trans_le (le_max_left _ _), ha, hτ₀, hτ₀', ?_⟩
  intro k τ σ hk hτ hτ' hσ
  have hτs := hτ'
  change τ ≤ min τmin (min τmatch (min τloc (min (τpred / 8)
    (min (1 / (4 * Bnear)) (min (1 / (16 * Dpred)) (1 / 2)))))) at hτs
  simp only [le_min_iff] at hτs
  obtain ⟨hτm, hτmat, hτloc', hτp, hτnear, hτsmall, hτhalf⟩ := hτs
  have hnearτ : Bnear * τ ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * Bnear)).mp hτnear
    nlinarith
  have hsmallτ : Dpred * (4 * τ) ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16 * Dpred)).mp hτsmall
    nlinarith
  let t := (τ / 16) ^ 4
  have ht : 0 < t := by dsimp [t]; positivity
  have htt : t ≤ τ / 16 := by
    dsimp [t]
    have h3 : (τ / 16) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h := mul_le_mul_of_nonneg_left h3 (show 0 ≤ τ / 16 by positivity)
    nlinarith only [h]
  have ht₁ : t ≤ 1 / 4 := htt.trans (by linarith)
  have ht₂ : t ≤ τ ^ 4 := by dsimp [t]; gcongr; linarith
  let δ₀ := min (1 / 16 : ℝ) (min (t ^ 2 / 8) (min (k / 4096) (8 * σ ^ 2 / k)))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  obtain ⟨A, hA, hscales⟩ := logarithmic_patch_scales L hLlarge Dloc ηloc Dmatch ηmatch τ
    hDloc hηloc hDmatch hηmatch
  refine ⟨δ₀, A, hδ₀, (min_le_left _ _).trans_lt (by norm_num), hA, ?_⟩
  intro δ hδ hδ'
  have hδs := hδ'
  change δ ≤ min (1 / 16 : ℝ) (min (t ^ 2 / 8) (min (k / 4096) (8 * σ ^ 2 / k))) at hδs
  simp only [le_min_iff] at hδs
  obtain ⟨hδ16, hδt, hδk, hδσ⟩ := hδs
  have hδsmall : 8 * δ ≤ t ^ 2 := by linarith
  have hδsqrt : 8 * δ ≤ Real.sqrt (k * δ) / 8 := by
    have hs := Real.sq_sqrt (mul_nonneg hk.le hδ.le)
    have hp := Real.sqrt_nonneg (k * δ)
    have hh : 0 ≤ δ * (k - 4096 * δ) :=
      mul_nonneg hδ.le (sub_nonneg.mpr (show 4096 * δ ≤ k by linarith))
    have h' : (64 * δ) ^ 2 ≤ (Real.sqrt (k * δ)) ^ 2 := by nlinarith only [hh, hs]
    have hle := le_of_sq_le_sq h' hp
    linarith only [hle]
  have hσsqrt : Real.sqrt (k * δ) / 8 < σ / 2 := by
    have h := (le_div_iff₀ hk).mp hδσ
    have hs := Real.sq_sqrt (mul_nonneg hk.le hδ.le)
    by_contra hn'
    push Not at hn'
    have hh : (4 * σ) ^ 2 ≤ (Real.sqrt (k * δ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hn']) 2
    nlinarith only [hh,hs,h,sq_pos_of_pos hσ]
  obtain ⟨j, smin, hj, hsmin, hsminL, hjlog, hsminlog, hjD, hjloc, hjmatch, hscalar⟩ :=
    hscales δ hδ (hδ16.trans (by norm_num))
  obtain ⟨Apatch, hApatch, hpatch'⟩ := hpatch j τ δ hτ hδ hjD
  obtain ⟨Ader, hAder, hhigh⟩ := witness_family_high n j (2 * a) (by positivity) Apatch hApatch
  refine ⟨j, smin, hj, hsmin, hsminL, hjlog, hsminlog, Ader, hAder, ?_⟩
  intro s₀ hs₀ b hb g g' I I' hg hg' hgL hg'L hside hcoarse hfine hrem hsym hI hI' hIM
  let l := s₀ / 1000
  obtain ⟨hjl, hlower⟩ := hscalar s₀ hs₀
  have hsg : 100 * s₀ ≤ g.coarse := (by
    exact (hside.trans (min_le_left _ _)))
  have hsg' : 100 * s₀ ≤ g'.coarse := hside.trans (min_le_right _ _)
  have hsL := hsmin.trans hs₀
  have H : LocalComparisonScales g s₀ j l :=
    ⟨hg, by rw [hgL]; omega, hsg, by omega, hjl, by dsimp [l]; omega,
      by dsimp [l]; rw [hgL]; omega, by dsimp [l]; rw [hgL]; omega⟩
  have hRg : 2 * j < g.coarse := by have := H.sideRadius; omega
  have hRg' : 2 * j < g'.coarse := by omega
  have h8g : 8 * j < g.coarse := by have := H.sideRadius; omega
  have h8g' : 8 * j < g'.coarse := by omega
  have hcovg := hcov g I.K hg hgL hI.2.2.1
  have hcovg' := hcov g' I'.K hg' hg'L hI'.2.2.1
  -- All exact minimizers are supplied by the two named minimum estimates.
  obtain ⟨hdom, Sstar, hM, huniq, hclose, _, hsmooth, hjet, hder⟩ :=
    hminimum τ hτ hτm b hb g hg hgL I hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
  obtain ⟨hdom', Sstar', hM', huniq', hclose', _, hsmooth', hjet', hder'⟩ :=
    hminimum τ hτ hτm b hb g' hg' hg'L I' hI'.1 hI'.2.1 hI'.2.2.1 hI'.2.2.2.1
  let M : MinimumMapData g n τ Dmin ηmin Dloc ηloc :=
    ⟨Sstar, hsmooth, fun V hV a => minimumFamily_rotate g φ I hτ hI.1 hdom Sstar hM huniq a V hV,
      hjet, hlocality τ hτ hτloc' s₀ b hb g I hg hgL hI hdom Sstar hM⟩
  let M' : MinimumMapData g' n τ Dmin ηmin Dloc ηloc :=
    ⟨Sstar', hsmooth', fun V hV a =>
      minimumFamily_rotate g' φ I' hτ hI'.1 hdom' Sstar' hM' huniq' a V hV,
      hjet', hlocality τ hτ hτloc' s₀ b hb g' I' hg' hg'L hI' hdom' Sstar' hM'⟩
  have minNear (g : Grid) (I : Incoming g n) (S : Config g.Y n → Config g.X n)
      (hg : g.Legal) (hgL : g.L = L) (hI : I.Valid φ τ C rate cstar Cstar csp agr s₀)
      (hclose : ∀ V ∈ chart (8 * τ), ∀ x, ‖(S V x : Amb n) - g.T φ I.K V x‖ ≤ Dmin * τ ^ 3) :
      ∀ V ∈ chart (8 * τ), ∀ x, ‖(S V x : Amb n) - V (g.index x)‖ ≤ Bnear * τ := by
    intro V hV x
    have hpred := hprediction g φ I.K hg (hcov g I.K hg hgL hI.2.2.1).2.2.2.2.2
      hI.2.2.2.1 (8 * τ) (by positivity) (by linarith) V (fun e => (hV e).le) x 0
    have hT := LocScore.normalize_near_spin _ (V (g.index x)) hpred.1 (by linarith [hpred.2.1])
    change ‖g.T φ I.K V x - (V (g.index x) : Amb n)‖ ≤ _ at hT
    have ht := norm_sub_le_norm_sub_add_norm_sub (S V x : Amb n) (g.T φ I.K V x)
      (V (g.index x) : Amb n)
    dsimp [Bnear]
    have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le (by linarith)
    have hτ3 : τ ^ 3 ≤ τ := by
      nlinarith only [mul_le_mul_of_nonneg_left hτ2 hτ.le]
    nlinarith only [ht, hclose V hV x, hT,
      mul_le_mul_of_nonneg_left hτ3 hDmin.le, hτ]
  obtain ⟨F, hFhigh, hFclose⟩ := hpatch' g hg h8g M (minNear g I Sstar hg hgL hI hclose)
  obtain ⟨F', hFhigh', hFclose'⟩ := hpatch' g' hg' h8g' M'
    (minNear g' I' Sstar' hg' hg'L hI' hclose')
  have hFC (x : g.X) (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      ‖((F x).F (V ∘ patchEmbed (g.index x)) : Amb n) - Sstar V x‖ ≤ 2 * δ := by
    have hh := hFclose x V hV
    change _ ≤ Dloc * Real.exp (-ηloc * j) + δ at hh
    exact hh.trans (by linarith)
  have hFC' (x : g'.X) (V : Config g'.Y n) (hV : V ∈ chart (4 * τ)) :
      ‖((F' x).F (V ∘ patchEmbed (g'.index x)) : Amb n) - Sstar' V x‖ ≤ 2 * δ := by
    have hh := hFclose' x V hV
    change _ ≤ Dloc * Real.exp (-ηloc * j) + δ at hh
    exact hh.trans (by linarith)
  have href := referenceMinimum_symmetry g' hn φ hφ hg' hrem I' hτ hI'.1 hI'.2.1
    hsym hcovg'.2.1 hcovg'.2.2.1 hdom' Sstar' hM' huniq'
  have hsmallmatch : Dmatch * Real.exp (-ηmatch * l) ≤ δ := by
    have hjl' : (j : ℝ) ≤ l := by exact_mod_cast hjl
    have he : Real.exp (-ηmatch * l) ≤ Real.exp (-ηmatch * j) :=
      Real.exp_le_exp.mpr (by nlinarith only [hjl', hηmatch])
    exact (mul_le_mul_of_nonneg_left he hDmatch.le).trans hjmatch
  have hsame : SameComparison g n τ δ l Sstar := by
    intro V hV V' hV' x y m hm hms hag
    have hh := hmatching τ hτ hτmat s₀ b hb g g I I hg hg hgL hgL hI hI hdom hdom true
      (fun _ => ⟨rfl, rfl⟩) (fun h => False.elim (by cases h))
      hI.2.2.2.2 Sstar Sstar hM hM V hV V' hV' x y l hlower
      (by dsimp [l]; omega)
    rw [← hgL] at hh
    have hh := hh m hm hms hag
    exact hh.trans hsmallmatch
  have hcross : CrossComparison g g' n τ δ l Sstar Sstar' := by
    intro V hV V' hV' x y m hm hms hag
    have hh := hmatching τ hτ hτmat s₀ b hb g g' I I' hg hg' hgL hg'L hI hI' hdom hdom'
      false (fun h => False.elim (by cases h)) (fun _ => ⟨hfine,hrem⟩) hIM
      Sstar Sstar' hM hM' V hV V' hV' x y l hlower
      (by dsimp [l]; omega)
    rw [← hgL] at hh
    have hh := hh m hm hms hag
    exact hh.trans hsmallmatch
  let S := cutCentre F F' s₀
  let S' := referenceCentre F'
  have hW : ∀ x, ∃ W : EvaluationWitness g x j n τ Bpatch ηpatch Dloc ηloc Bnear Apatch,
      ∀ V, S V x = W.eval V := cutCentre_witness F F' hFhigh hFhigh' s₀ hRg
  have hW' : ∀ x, ∃ W : EvaluationWitness g' x j n τ Bpatch ηpatch Dloc ηloc Bnear Apatch,
      ∀ V, S' V x = W.eval V := referenceCentre_witness F' hFhigh' hRg'
  obtain ⟨hSlocal, hSsmooth, hSjet, hSconst, hSloc⟩ :=
    hev g j τ Dloc ηloc Bnear Apatch hτ hnearτ S hW
  obtain ⟨hSlocal', hSsmooth', hSjet', hSconst', hSloc'⟩ :=
    hev g' j τ Dloc ηloc Bnear Apatch hτ hnearτ S' hW'
  have hSclose : ∀ V ∈ chart (4 * τ), ∀ x, ‖(S V x : Amb n) - Sstar V x‖ ≤ 6 * δ := by
    intro V hV x
    exact (cutCentre_close CompactBoxRetraction.proof H hg' hrem (hgL.trans hg'L.symm)
      hcoarse (by linarith) Sstar Sstar' href hsame hcross F F' hFC hFC' V hV x).trans_eq
        (by ring)
  have hSclose' : ∀ V ∈ chart (4 * τ), ∀ x, ‖(S' V x : Amb n) - Sstar' V x‖ ≤ 6 * δ := by
    intro V hV x
    exact (referenceCentre_close hg' hrem (by linarith) Sstar' href F' hFC' V hV x).trans
      (by linarith)
  have hhighRate : 2 * a / 2 = a := by ring
  have hJ : ∀ m, g.CentreJetBound (4 * τ) (Ader m) a S m := by
    rw [← hhighRate]
    exact hhigh g τ Bpatch ηpatch Dloc ηloc Bnear hτ hnearτ S hW
  have hJ' : ∀ m, g'.CentreJetBound (4 * τ) (Ader m) a S' m := by
    rw [← hhighRate]
    exact hhigh g' τ Bpatch ηpatch Dloc ηloc Bnear hτ hnearτ S' hW'
  let E : CentreEstimateData g φ I b τ j δ Dmin ηmin Cev (ηpatch / 6) Dloc ηloc a Ader :=
    ⟨Sstar, S, hM, hSlocal, hSsmooth, hSjet, hsmooth, hjet, hder, hSconst, hSloc, hSclose, hJ⟩
  let E' : CentreEstimateData g' φ I' b τ j δ Dmin ηmin Cev (ηpatch / 6) Dloc ηloc a Ader :=
    ⟨Sstar', S', hM', hSlocal', hSsmooth', hSjet', hsmooth', hjet', hder',
      hSconst', hSloc', hSclose', hJ'⟩
  have hρev : ρ ≤ ηpatch / 6 := min_le_right _ _
  have hρmin : ρ ≤ ηmin := min_le_left _ _
  have haev : a ≤ ηpatch / 6 := by linarith only [haρ, hρev, hρ]
  have assemble (g : Grid) (I : Incoming g n) (hg : g.Legal) (hgL : g.L = L)
      (hI : I.Valid φ τ C rate cstar Cstar csp agr s₀)
      (E : CentreEstimateData g φ I b τ j δ Dmin ηmin Cev (ηpatch / 6) Dloc ηloc a Ader) :
      CompactCentreEstimates g φ I b τ k δ σ Dfinal a Ader j E.star E.S := by
    have hrow := (hcov g I.K hg hgL hI.2.2.1).2.2.2.2.2
    have hP (x : g.X) (Y : g.Y) :
        |g.P φ I.K x Y| ≤ Cstar * Real.exp (-cstar * siteDist (g.index x) Y) :=
      (le_add_of_nonneg_right (by positivity)).trans (hI.2.2.2.1 x Y 0)
    have hpred (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) (x : g.X) :
        ‖g.predict φ I.K V x - (V (g.index x) : Amb n)‖ ≤ 1 / 4 :=
      ((hprediction g φ I.K hg hrow hI.2.2.2.1 (4 * τ)
        (by positivity) (by linarith) V (fun e => (hV e).le) x 0).1).trans hsmallτ
    exact centre_estimates_assemble E hτ ht htt ht₁ ht₂ (by linarith) (by linarith) hσsqrt
      hCjet.le (le_max_right _ _) (le_max_left _ _) hρev hρmin haev hDloc.le
      (le_max_left _ _) (le_max_right _ _) hmajor hrow hP hpred
  refine ⟨Sstar, S, Sstar', S', assemble g I hg hgL hI E, assemble g' I' hg' hg'L hI' E',
    referenceCentre_symmetry F' hg' hrem, ?_, ?_, ?_⟩
  · intro V hV V' hV' x x' s hs m hm hsites hag
    exact cutCentre_match_cross F F' (by omega) hRg m hm hs hsites V V' hag
  · intro V hV V' hV' x x' s hs m hm hsites hag
    exact cutCentre_match_same F F' hg (hgL.trans hg'L.symm) (by rw [hgL]; omega)
      (by omega) hRg m hm hs hsites V V' hag
  · intro V hV V' hV' x x' s hs m hm hsites hag
    exact referenceCentre_match F' hg' hrem (by omega) hRg' m hm hsites V V' hag

end SigmaModel




