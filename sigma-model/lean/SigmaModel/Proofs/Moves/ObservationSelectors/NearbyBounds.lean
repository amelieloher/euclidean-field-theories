module

public import SigmaModel.Proofs.Moves.ObservationSelectors.TestMargins

/-!
# Uniform accuracy constants for the smoothed spin candidates
P2:L1726–1738.

The maximum cap radius controls chord and power tests. The smaller
scale-dependent radius makes the retraction and cap errors comparable.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesMixture SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

/-- Numerical bounds needed when selecting the retraction and smoothing scales. -/
structure AccuracyBounds where
  wmax : ℝ
  error : ℝ
  energy : ℝ
  derivative : ℝ

private theorem exists_powerMargin {P : SpinParameters} (hP : P.Valid) {d : Tests} (hT : 0 < d.T) :
    ∃ E : ℝ, 0 < E ∧ PowerMargin P d E := by
  let a := P.minimumSquare / 4
  let b := P.squareRatio * P.minimumSquare / (4 * (3 * P.squareRatio / 2 + 1))
  let c := P.slopeFloor / (12 * P.squareCurvature)
  have hΛ := hP.squareRatio_pos
  have hmin := hP.minimumSquare_pos
  have hκ := hP.squareCurvature_pos
  have hfloor := P.slopeFloor_pos hP
  let E := min a (min d.T (min b c))
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨E, lt_min (by dsimp [a]; positivity) (lt_min hT (lt_min hb hc)), ?_⟩
  refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have hEb : E ≤ b := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (3 * P.squareRatio / 2 + 1))).mp hEb
    linarith [show E * (4 * (3 * P.squareRatio / 2 + 1)) =
        4 * ((3 * P.squareRatio / 2 + 1) * E) by ring]
  · have hEc : E ≤ c := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have h := (le_div_iff₀ (by positivity : 0 < 12 * P.squareCurvature)).mp hEc
    linarith [show E * (12 * P.squareCurvature) = 12 * (P.squareCurvature * E) by ring]

/-- All fields at the chosen cap distance satisfy the perturbation estimates. -/
theorem exists_nearby_bounds {n : ℕ} (hn : 3 ≤ n) {P : SpinParameters} (hP : P.Valid)
    (d : Tests) (hd : d.Valid) {C c agr : ℝ} (hC : 0 < C) (hc : 0 < c) (ha : 0 < agr) :
    ∃ A : AccuracyBounds, 0 < A.wmax ∧ 0 < A.energy ∧ 0 < A.derivative ∧
      PowerMargin P d A.error ∧
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ (U : Config (Site R R) n → ℝ),
      IsRegularEnergy d.τ C c U →
      ∀ (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ)
        (s r Dsw : ℕ), 1 ≤ r → LocalIncrement d.τ C agr s P.k r U Δ →
      ∀ (b w : ℝ), 0 ≤ w → w ≤ A.wmax →
        A.energy * (2 * ((P.k : ℝ) + r) + 1) ^ 2 * w ≤ Real.exp (-agr * s) →
      let step := Real.exp (-agr * s / 3)
      step < d.τ / 64 →
      A.derivative * step ≤ b ^ (-1 / 2 : ℝ) / 2 →
      A.derivative * step ≤ P.slopeFloor / 12 →
      ∀ high (y : Site R R) (q v : Config (Site R R) n) (z : Sph n),
      (∀ x ∈ (P.weightData d b step r Dsw Δ high y).readSet, ‖(v x : Amb n) - q x‖ ≤ w) →
      Nearby (P := P) (d := d) (U := U) (Δ := Δ) (b := b) (step := step)
        (r := r) (Dsw := Dsw) (high := high) (y := y) (hn := hn) q v z A.error := by
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hτ₁ : d.τ < 1 := hd.2.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hrate : 0 ≤ d.rate := hd.2.2.2.2.2.2.2.2.1.le
  obtain ⟨E, hE, hM⟩ := exists_powerMargin hP hT
  obtain ⟨wP, hwP, hpow⟩ := exists_power_tolerance d hrate P.squareSide hE
    (show 0 < d.T / 10 by positivity)
  obtain ⟨K, hK, hnear⟩ := computedSpinIncrement_near hn
  obtain ⟨L, hL, hflow⟩ := flowSphere_lipschitz_uniform hn (max P.ordinaryTime P.highTime)
  obtain ⟨J, hJ, hjet⟩ := spinEnergy_chart_jets hn d hd hC hc 1
  obtain ⟨J', hJ', hjet'⟩ := spinEnergy_chart_jets hn d hd hC hc P.highScale
  let N : ℕ := (2 * P.k + 1) ^ 2
  let Jm := max J J'
  let Λm := max 1 P.highScale
  obtain ⟨B, hB, hdir⟩ := direction_accuracy hn (C := C) (agr := agr) (J := Jm) (K := Λm)
    hτ hτ₁ ha (hJ.le.trans (le_max_left _ _)) N
  let wmax := min wP (min (d.τ / (256 * L)) (d.τ / (128 * K)))
  have hwmax : 0 < wmax := lt_min hwP (lt_min
    (by positivity [zero_lt_one.trans_le hL]) (by positivity [zero_lt_one.trans_le hK]))
  have hKL : 0 < K := zero_lt_one.trans_le hK
  refine ⟨⟨wmax, E, 2 * J * K ^ 2, B⟩, hwmax, by positivity, hB, hM, ?_⟩
  intro R _ hR U hU Δ s r Dsw hr hΔ b w hw hwle hsize step hs hsl hcu high y q v z hqv
  let W := P.weightData d b step r Dsw Δ high y
  let F := fun q => P.scale high * spinEnergy d U q
  have hη := P.cutoff_bounds high y
  have hcut := P.cutoff_eq_zero hP high y
  have hA : W.supportSites ⊆ ball y P.k := Replace.Compare.ball_mono (P.radius_le hP high)
  have hcard : W.supportSites.card ≤ N :=
    (Finset.card_le_card hA).trans (MovesMixture.card_ball_le _ _)
  have hwLP : L * w ≤ d.τ / 256 := by
    have h := hwle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h' := (le_div_iff₀ (by positivity [zero_lt_one.trans_le hL] :
      0 < 256 * L)).mp h
    linarith [show w * (256 * L) = 256 * (L * w) by ring]
  have hwK : K * w ≤ d.τ / 128 := by
    have h := hwle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h' := (le_div_iff₀ (by positivity : 0 < 128 * K)).mp h
    linarith [show w * (128 * K) = 128 * (K * w) by ring]
  have hwL : w ≤ L * w := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hw
  obtain ⟨hp, hsw⟩ := hpow R n W rfl rfl q v
    (fun x hx => (hqv x hx).trans (hwle.trans (min_le_left _ _)))
  have hflow' (x : Site R R) (hx : x ∈ W.readSet) :
      ‖(fineFlow hn W.cutoff z W.time v x : Amb n) - fineFlow hn W.cutoff z W.time q x‖
        ≤ L * w := by
    rw [fineFlow_apply, fineFlow_apply]
    refine (hflow _ ?_ z (v x) (q x)).trans (mul_le_mul_of_nonneg_left (hqv x hx) (by linarith))
    have ht : 0 ≤ P.time high ∧ P.time high ≤ max P.ordinaryTime P.highTime := by
      cases high
      · exact ⟨hP.ordinaryTime_pos.le, le_max_left _ _⟩
      · exact ⟨hP.highTime_pos.le, le_max_right _ _⟩
    change |P.cutoff high y x * P.time high| ≤ _
    rw [abs_mul, abs_of_nonneg (hη x).1, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 (hη x).2).trans ht.2
  refine ⟨fun e h₁ h₂ => ?_, fun e => ?_, hp, hsw, fun hq hg hch => ?_⟩
  · exact (abs_chord_sub_le v q e).trans (by linarith [hqv e.1 h₁, hqv e.tip h₂])
  · have hh := W.ends_subset e.val e.2
    exact (abs_chord_sub_le _ _ e.val).trans
      (by linarith [hflow' e.val.1 hh.1, hflow' e.val.tip hh.2])
  have hJt := hjet R hR U hU
  simp only [one_mul] at hJt
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart d.τ)) ∧
      ∀ q ∈ chart d.τ, ∀ j, 1 ≤ j → j ≤ 3 →
        ∀ (I : Fin j → Site R R) (v : Fin j → Amb n), (∀ i, ‖v i‖ ≤ 1) →
          |jet F q I v| ≤ Jm := by
    cases high
    · simpa only [F, scale, Bool.false_eq_true, ite_false, one_mul] using
        (show _ ∧ ∀ q ∈ chart d.τ, ∀ j, 1 ≤ j → j ≤ 3 →
          ∀ (I : Fin j → Site R R) (v : Fin j → Amb n), (∀ i, ‖v i‖ ≤ 1) →
          |jet (spinEnergy d U) q I v| ≤ Jm from
          ⟨hJt.1, fun q hq j h₁ h₂ I v hv =>
            (hJt.2 q hq j h₁ h₂ I v hv).trans (le_max_left _ _)⟩)
    · have h := hjet' R hR U hU
      exact ⟨h.1, fun q hq j h₁ h₂ I v hv => (h.2 q hq j h₁ h₂ I v hv).trans (le_max_right _ _)⟩
  have hΛ : P.scale high ≤ Λm := by
    cases high
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hΛ₀ : 0 < P.scale high := P.scale_pos hP high
  have herr (t : ℝ) (ht : t ∈ Ioo (-(d.τ / 64)) (d.τ / 64)) :
      |W.energy hn v z t - (F (fineFlow hn W.cutoff z t q) - F q)| ≤
        Λm * (C * N + 1) * Real.exp (-agr * s) := by
    have h := hnear R hR d U C agr J s P.k r hτ hτ₁ hr hJ.le Δ hΔ hJt.1
      (fun q hq I v hv => hJt.2 q hq 1 le_rfl (by omega) I v hv)
      y W.supportSites hA W.cutoff hη hcut q v hq w hw hwK
      (fun x hx => hqv x (W.buffer_subset hx))
      (fun e h₁ h₂ => (show chord v e ≤ d.τ / 20 from hg e h₁ h₂).trans (by linarith))
      z t (abs_lt.mpr ht).le
    have hcard' : ((neighbourhood W.supportSites r).card : ℝ) ≤
        (2 * ((P.k : ℝ) + r) + 1) ^ 2 := by
      have hc := CompactReplacementWeights.card_nbhd_ball_le y (P.radius high) r
      exact_mod_cast hc.trans (Nat.pow_le_pow_left (by
        have := P.radius_le hP high; omega) 2)
    have hsize' : 2 * J * (neighbourhood W.supportSites r).card * K ^ 2 * w ≤
        Real.exp (-agr * s) := by
      refine le_trans ?_ hsize
      calc
        _ = (2 * J * K ^ 2) * (neighbourhood W.supportSites r).card * w := by ring
        _ ≤ _ := by gcongr
    have hvol : C * W.supportSites.card * Real.exp (-agr * s) ≤
        C * N * Real.exp (-agr * s) := by gcongr
    unfold WeightData.energy
    change |P.scale high * _ - (P.scale high * _ - P.scale high * _)| ≤ _
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos hΛ₀]
    refine (mul_le_mul_of_nonneg_left h hΛ₀.le).trans ?_
    calc
      _ ≤ P.scale high * (C * N * Real.exp (-agr * s) + Real.exp (-agr * s)) :=
        mul_le_mul_of_nonneg_left (add_le_add hvol hsize') hΛ₀.le
      _ ≤ Λm * (C * N * Real.exp (-agr * s) + Real.exp (-agr * s)) := by
        gcongr
      _ = _ := by ring
  obtain ⟨h₁, h₂⟩ := hdir R W F hF.1 hF.2 hcard hη hcut s rfl hs q v hq
    (fun e he => (hch ⟨e, he⟩).trans (by linarith)) z herr
  exact ⟨h₁.trans hsl, h₂.trans hcu⟩

end
end SigmaModel.CompactObservationSelectors.SpinParameters
