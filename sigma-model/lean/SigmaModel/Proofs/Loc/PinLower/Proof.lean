module

public import SigmaModel.Proofs.Loc.PinLower.Rectangle

/-! LocPinLower (L3152–L3177). The lower bound uses a tangent-coordinate box of radius
(log b)^2 / sqrt b, the pinned Gaussian determinant and the pointwise short-field density. -/

public section

open MeasureTheory Filter

namespace SigmaModel

open LocPin DriftTorus Bg.TorusGreenLemmas

theorem LocPinLower.proof : LocPinLower.Stmt := by
  unfold LocPinLower.Stmt LocPinnedBound
  intro n L _ hn hL φ A F K σ C_L rate Croot hCL hg hgrid hv hc hp κ _ hκ hroot _
  refine ⟨8, ?_⟩
  intro P Dlog hP r₀ r₁ hr₀ hr₁ bareMax
  obtain ⟨Kcov, hKcov, hcov⟩ := LocPinnedCovariance.proof F r₀ r₁ hr₀ hr₁
  let C := pinError n C_L + max F.upper 0 * (n : ℝ) ^ 4 / 2 + 2
  have hC : 0 < C := by dsimp [C]; positivity [pinError_pos n (by linarith : 0 ≤ C_L)]
  have hscales := eventually_pin_scales n P Dlog hP
  have ht := eventually_pin_tail n Kcov hKcov
  obtain ⟨b₁, hsc⟩ := eventually_atTop.mp hscales
  obtain ⟨b₂, htail⟩ := eventually_atTop.mp ht
  let b₀ := max 2 (max b₁ b₂)
  refine ⟨C, b₀, hC, lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro s β b Y i t w _ _ hb0 hY0 hrange hscale hlarge ht₀ hw₀ haspect _ hside hav
  obtain ⟨hsL, hsP, hsD, hsH, hi, hr⟩ := hscale
  obtain ⟨hb, hl, hsmall, hall⟩ := hsc (b i)
    (le_trans (le_max_left b₁ b₂) (le_trans (le_max_right 2 _) hlarge))
  obtain ⟨hu, hvu, hδ⟩ := hall s i hsP hsD hr
  obtain ⟨hts, hws, ha⟩ := side_box_bounds (by linarith : 0 < b i) hl hside
  let t' := towerSide L t i i
  let w' := towerSide L w i i
  have hte : t' = t := by simp [t', towerSide]
  have hwe : w' = w := by simp [w', towerSide]
  let X := rectChain (towerSide L t i) (towerSide L w i)
  have hsetup := Tools.rectChainSetup hn hL hsL hsH hi hrange
    (g := K.grid) (t := towerSide L t i) (w := towerSide L w i)
    (fun k _ => congrFun hgrid k) hg
    (fun k hk => ⟨towerSide_eq_mul L t hk, towerSide_eq_mul L w hk⟩)
  let f : Config (Site t' w') n → ℝ := X.observed K.grid b (X.gibbs β) i
  obtain ⟨hcont, hnonneg, hrot, hmass⟩ := observed_mass hn X K.grid A β b i
    hsetup.compatible hsetup.steps
  have ht' : 3 ≤ t' := by simpa only [hte] using ht₀
  have hw' : 3 ≤ w' := by simpa only [hwe] using hw₀
  have haspect' : LocAspect r₀ r₁ t' w' := by simpa only [hte, hwe] using haspect
  have hws' : (w' : ℝ) ≤ Real.sqrt (b i) := by simpa only [hwe] using hws
  have ha' : (t' : ℝ) * w' ≤ b i := by simpa only [hte, hwe] using ha
  obtain ⟨hpd, hdet, hdiag, _⟩ := hcov (κ i) (hκ i) t' w' ht' hw' haspect'
  have htail' := htail (b i)
    (le_trans (le_max_right b₁ b₂) (le_trans (le_max_right 2 _) hlarge))
    t' w' hw' hb hl hws' ha'
  have hlow (q : Config (Site t' w') n)
      (hq : ∀ x, ‖(q x : Amb n) - q 0‖ ≤ 2 * ((n : ℝ) * boxRadius (b i))) :
      Real.exp ((Y i).vol * t' * w' -
        b i * DriftTorus.kineticGram
          (foldKernel (Periods.square t' w').lift (Periods.square t' w').proj (convKer (κ i)))
          (spinGram q) - pinError n C_L * t' * w' * (b i)⁻¹ * Real.log (b i) ^ 8) ≤ f q := by
    have h := observed_short_lower (by linarith : 0 ≤ C_L) K hv hc hp κ hroot s β b Y i X
      hb0 hY0 hav hb hl hsmall hu hvu hδ 0 q hq
    change Real.exp ((Y i).vol * Fintype.card (Site t' w') -
      b i * DriftTorus.kineticGram
        (foldKernel (Periods.square t' w').lift (Periods.square t' w').proj (convKer (κ i)))
        (spinGram q) - pinError n C_L * Fintype.card (Site t' w') *
        (b i)⁻¹ * Real.log (b i) ^ 8) ≤ f q at h
    rw [site_card] at h
    convert h using 2
    ring
  have h := rectangle_lower hn (hκ i) hKcov hb hl hw' hsmall hpd hdet hdiag htail'
    f hcont hnonneg hrot hlow
  change (∫ q, f q ∂productUnif (Site t' w') n) =
    periodPartition (Periods.square (towerSide L t i 0) (towerSide L w i 0)).proj n β at hmass
  rw [hmass] at h
  change _ ≤ Real.log (periodPartition (Bg.reduceSite (towerSide L t i 0)
    (towerSide L w i 0)) n β) at h
  rw [periodPartition_reduceSite] at h
  have h' : (t : ℝ) * w * (Y i).vol + locPinnedLog n (b i) (κ i) t w -
      (pinError n C_L + F.upper * (n : ℝ) ^ 4 / 2 + 2) * t * w *
        (b i)⁻¹ * Real.log (b i) ^ 8 ≤
      Real.log (partitionFn β (towerSide L t i 0) (towerSide L w i 0) n) := by
    simpa only [hte, hwe] using h
  change (t : ℝ) * w * (Y i).vol + locPinnedLog n (b i) (κ i) t w -
      C * t * w * (b i)⁻¹ * Real.log (b i) ^ 8 ≤ _
  refine le_trans ?_ h'
  have hC' : pinError n C_L + F.upper * (n : ℝ) ^ 4 / 2 + 2 ≤ C := by
    dsimp [C]
    gcongr
    exact le_max_left _ _
  gcongr

end SigmaModel
