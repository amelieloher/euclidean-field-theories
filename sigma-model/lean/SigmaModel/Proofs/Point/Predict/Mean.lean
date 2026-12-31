module

public import SigmaModel.Proofs.Point.Predict.Predict
public import SigmaModel.Proofs.Point.Predict.MeanPatch
public import SigmaModel.Proofs.Point.Predict.MeanPrefix
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness
public import SigmaModel.Proofs.Mob.MeanCloseness.Geometry
public import SigmaModel.Proofs.Spin.Prediction.Predictor

/-! PointPredictionMean, L7684–L7694. Compare the cell mean and the terminal
test with the same coarse harmonic, then average and transfer. -/

public section

namespace SigmaModel.PointPredictAux

open MeasureTheory PointPatch
open scoped ENNReal NNReal

theorem short_admission {n L t j J : ℕ} [NeZero L] [NeZero t] {s : StepScales n}
    {A : ℝ} {g : ℕ → StepGrid} {φ : ℝ → ℝ}
    (hg : g = fun _ => ordinaryGrid φ L) (hj : j ≤ J) (hJ : J ≤ s.N)
    (hSide : ∀ k ≤ J, A * s.M k ≤ (L : ℝ)^(J-k)*t) :
    (rectChain (towerSide L (L^(J-j)*t) j) (towerSide L (L^(J-j)*t) j)).IsAdmitted g s A j := by
  rw [hg]
  exact MassMeanChord.tower_short_admitted φ hj hJ hSide

theorem mean_short {n l L t j J : ℕ} [NeZero L] [NeZero t]
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {G : ℕ → Lattice → Lattice → ℝ}
    {β Cp : ℝ} {Kp : ℕ} (hj : j ≤ J) (hn : 2 ≤ n) {Ag : ℕ → ℝ}
    (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (D : SpinPredictionData n l g b 0) (htest : SpinPredictionTests G B j Cp Kp D)
    (P : pointMiddle (0 : Site 0 0) (L^J) → Config (square (0 : Site 0 0) (L^J)) n → Tensor n l)
    (hP : ∀ q x, P x (fun y => q (toTorus (towerSide L t J 0) y)) =
      pointPred (rectChain (towerSide L t J) (towerSide L t J))
        D β (B j) j (Bg.centeredSite x.1) q) :
    let sides := towerSide L (L^(J-j)*t) j
    let X := rectChain sides sides
    ∀ (q : Config (X.Grp 0) n) (x : pointMiddle (0 : Site 0 0) (L^J)),
      P x (fun y => q (toTorus (sides 0) y)) =
        pointPred X D β (B j) j (Bg.centeredSite x.1) q := by
  intro sides X q x
  have hD := SpinPredictionBounds.continuous_config
    (htest j (by omega) (Bg.centeredSite x.1)).2.2.2.1
  have hp := pointPred_prefix hn hj hr D β (B j) (Bg.centeredSite x.1) hD q
  rw [hp, ← hP]
  congr 1
  funext y
  exact congrArg q (squareEmbed_toTorus (prefix_side_eq hj (Nat.zero_le j)) y).symm

theorem axes_terminal {n l L j : ℕ} {K : StepRules} {b B : ℕ → ℝ} {β Cm : ℝ}
    {X : TorusChain} (h : SpinMeanAxes (n := n) K L l 0 j β b B 8 Cm X)
    (z : Lattice) :
    SpinLpLe (X.locHistoryLaw (n := n) K.grid b β j) 8
      (fun q => spinMeanHarmonic l 0 (L^j) (spinAmplitude n l (B 0) (B j)) X z none (q 0) -
        harmonic l (q (Fin.last j) ((X.per j).proj z))) (Cm * spinNoise (b j)) := by
  let T (k : ℕ) := SpinLpLe (X.locHistoryLaw (n := n) K.grid b β k) 8
    ((fun q => spinMeanHarmonic l 0 (L^j) (spinAmplitude n l (B 0) (B k)) X z none
      (q 0)) - (fun q => harmonic l (q (Fin.last k) ((X.per k).proj z))))
    (Cm * spinNoise (b k))
  have h' := (h z none).1
  change T (0+j) at h'
  rw [Nat.zero_add] at h'
  exact h'

theorem short_mean_patch_norm {n l L t j J : ℕ} [NeZero L] [NeZero t]
    {K : StepRules} {φ : ℝ → ℝ} {b B : ℕ → ℝ} {G : ℕ → Lattice → Lattice → ℝ}
    {β M Cp Cm : ℝ} {Kp : ℕ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hg : K.grid = fun _ => ordinaryGrid φ L)
    (hBzero : B 0 = β) (hB1 : 1 ≤ B j) (hb : B j / 2 ≤ b j)
    (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm)
    (D : SpinPredictionData n l K.grid b 0) (htest : SpinPredictionTests G B j Cp Kp D)
    (Pred : pointMiddle (0 : Site 0 0) (L^J) → Config (square (0 : Site 0 0) (L^J)) n →
      Tensor n l)
    (hPred : ∀ x, Measurable (Pred x))
    (z : Site 0 0) (x : pointMiddle (0 : Site 0 0) (L^J))
    (hx : (x : Site 0 0) ∈ square ((L^j) • z) (L^j))
    (hsub : square ((L^j) • z) (L^j) ⊆ square (0 : Site 0 0) (L^J)) :
    let sides := towerSide L t j
    let X := rectChain sides sides
    let Q := sides 0
    X.IsCompatible K.grid j →
    (∀ i < j, (K.grid i).IsRegular Ag ∧ 0 < b i) →
    SpinPredictionMoments G B j β 8 M Cp X D →
    SpinMeanAxes (n := n) K L l 0 j β b B 8 Cm X →
    (∀ q, Pred x (fun y => q (toTorus Q y)) =
      pointPred X D β (B j) j (Bg.centeredSite x.1) q) →
    eLpNorm (massRead (t := Q) (w := Q) Subtype.val
      (fun q => ‖meanPatch hsub (spinAmplitude n l β (B j)) (Pred x) q‖)) 8
      (torusLaw β Q Q n) ≤ ENNReal.ofReal ((2*(Cm+Cp)+Cp^2)/(B j).sqrt) := by
  intro sides X Q hc hr hm8 haxes hPshort
  have hanc : ancestor K.grid 0 (Bg.centeredSite x.1) j = Bg.centeredSite z := by
    rw [hg]
    exact cell_ancestor (NeZero.pos L) φ z x.1 hx
  let Z := spinAmplitude n l β (B j)
  let U := spinMeanHarmonic (n := n) l 0 (L^j) Z X (Bg.centeredSite z) none
  have hu := axes_terminal haxes (Bg.centeredSite z)
  rw [hBzero] at hu
  have hu' : SpinLpLe (X.locHistoryLaw (n := n) K.grid b β j) 8
      (fun h => U (h 0) - harmonic l
        (h (Fin.last j) ((X.per j).proj (ancestor K.grid 0 (Bg.centeredSite x.1) j))))
      (Cm * spinNoise (b j)) := by
    rw [hanc]
    exact hu
  have hcmp := mean_difference hn hc hr hBzero hB1 hb hCm hCp
    D htest hm8 U (Bg.centeredSite x.1) hu'
  rw [MobMeanProof.locMarginal_zero_rect (by omega : 0 < n)] at hcmp
  have hfun : (fun q : Config (Site Q Q) n => U q -
      pointPred X D β (B j) j (Bg.centeredSite x.1) q) =
      fun q => meanPatch hsub Z (Pred x) (fun y => q (toTorus Q y)) := by
    funext q
    rw [← hPshort q]
    have heq := meanPatch_read hsub Z (Pred x) (0 : Site Q Q) q
    simp only [zero_add] at heq
    rw [heq]
    have hU := harmonic_mean_read (n := n) (l := l) (L := L) (j := j) t z Z q
    change U q = _ at hU
    rw [hU]
  rw [hfun] at hcmp
  have hmread : Measurable (fun q : Config (Site Q Q) n =>
      meanPatch hsub Z (Pred x) (fun y => q (toTorus Q y))) := by
    simpa only [zero_add] using
      read_measurable (meanPatch_measurable (by omega : 2 ≤ n) hsub Z (hPred x)) (0 : Site Q Q)
  have hnorm := eLpNorm_norm (p := (8:ℝ≥0∞)) (μ := torusLaw β Q Q n) _
    hmread.aestronglyMeasurable
  change eLpNorm (fun q : Config (Site Q Q) n =>
    ‖meanPatch hsub Z (Pred x) (fun y => q (toTorus Q y))‖) 8
    (torusLaw β Q Q n) ≤ _
  rw [hnorm]
  exact hcmp

end SigmaModel.PointPredictAux

namespace SigmaModel

open MeasureTheory PointPredictAux
open scoped ENNReal NNReal

theorem PointPredictionMean.proof_of (hwindow : CountWindow.Stmt) (hmass : TheoremA.Stmt) :
    PointPredictionMean.Stmt := by
  intro n hn φ Ag F hφ
  obtain ⟨L₀, hL₀, hmean⟩ := SpinMeanCloseness.proof n hn φ hφ F
  refine ⟨max 4 L₀, le_max_left .., ?_⟩
  intro L _ hL hdy K σ A Pcut Dlog H M₀ hA hM₀ hreg a ha l Kp p M Cp hl hp hM hCp
  have hL4 : 4 ≤ L := (le_max_left ..).trans hL
  obtain ⟨Cm, Pm, hCm, hPm, hmean⟩ := hmean L ((le_max_right ..).trans hL) hdy
    K σ A Pcut Dlog H M₀ hA l 8 hl (by norm_num)
  obtain ⟨Ct, βt, hCt, hβt, htrans⟩ := local_transfer hwindow hmass hn ha
  let C := 2*(Cm+Cp)+Cp^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Ct*C, max Pm 1, mul_pos hCt hC, by positivity, ?_⟩
  intro Pper hPper
  obtain ⟨Bm, hBm, hmean⟩ := hmean Pper ((le_max_left ..).trans hPper)
  by_cases hH : 2 ≤ H
  · obtain ⟨T, hT, hscale⟩ := comparison_scales (P := Pcut) (D := Dlog) (A := A) (Pper := Pper)
      hn hL4 hdy hH ha hM₀.le (hPm.trans_le ((le_max_left ..).trans hPper))
    let B₀ := max Bm (max T (max βt (2*M₀+4)))
    refine ⟨B₀, hBm.trans_le (le_max_left ..), ?_⟩
    intro β b B Y κ G N s hsetup j hj hBj J D Pred htest hPred hdyadic R μ _ hμ o z cell hcell x hx
    have hrem := hsetup.2.2.2.2.2.2.2.2.2.2
    have hRem (k : ℕ) (hk : k ≤ N) :
        IsRemaining n β ((L : ℝ)^k) (B k) ∧ |b k-B k| ≤ M₀ := (hrem.2.2.2 k hk).2
    have hβ := hrem.2.1
    have hBβ := (hRem j hj).1.le hn
    have hβt' : βt ≤ β := ((le_max_left βt _).trans ((le_max_right T _).trans
      ((le_max_right Bm _).trans hBj))).trans hBβ
    have hB1 : 1 ≤ B j := (hBm.trans_le ((le_max_left ..).trans hBj)).le
    have hb : B j / 2 ≤ b j := by
      have ht := (le_max_right βt (2*M₀+4)).trans ((le_max_right T _).trans
        ((le_max_right Bm _).trans hBj))
      linarith [(abs_le.mp (hRem j hj).2).1]
    have hBzero : B 0 = β := by
      apply isRemaining_unique hn (hRem 0 (Nat.zero_le N)).1
      exact ⟨by simp, (hRem 0 (Nat.zero_le N)).1.2.1,
        (hRem 0 (Nat.zero_le N)).1.2.1, by simp⟩
    obtain ⟨hjJ, hJN, hsize, hperiod⟩ := hscale β b B hβ hRem j hj
      ((le_max_left T _).trans ((le_max_right Bm _).trans hBj))
    have hregular (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
      refine ⟨by rw [hsetup.1]; exact hreg.1, ?_⟩
      have h := (hrem.2.2.2 i (hi.le.trans hj)).1.1
      have hs := LocScore.stepScale_pos hn (by omega : 2 ≤ L) (P := Pcut) (D := Dlog) hH N i
      exact lt_of_lt_of_le (by linarith : 0 < s.h i / 2) h
    have hsub := hcell.trans (middle_subset (L^J))
    let Z := spinAmplitude n l β (B j)
    let f (q : Config (square (0 : Site 0 0) (L^J)) n) := ‖meanPatch hsub Z (Pred x) q‖
    have hf := (meanPatch_measurable (by omega : 2 ≤ n) hsub Z (hPred x).1).norm
    have hfb : ∃ K : ℝ, ∀ q, ‖f q‖ ≤ K := by
      obtain ⟨K, hK⟩ := meanPatch_bounded hsub Z (hPred x).2
      exact ⟨K, fun q => by simpa [f] using hK q⟩
    have hcomp (R' : ℕ) (hR' : 3 ≤ R') (haR' : a * rBeta n β ≤ R') :
        4 * L^J ≤ R' ∧ ∃ (Q : ℕ) (_ : NeZero Q), 3 ≤ Q ∧ IsDyadic Q ∧
          (R' : ℝ) / Real.sqrt 2 ≤ Q ∧ (Q : ℝ) ≤ Real.sqrt 2 * R' ∧
          eLpNorm (massRead (t := Q) (w := Q) Subtype.val f) 8
            (torusLaw β Q Q n) ≤ ENNReal.ofReal (C / (B j).sqrt) := by
      obtain ⟨t, ht, hQ, hQdy, hlo, hhi, hfit, hside⟩ := hperiod R' hR' haR'
      have : NeZero t := ⟨ht.ne'⟩
      let Q := towerSide L t J 0
      let t' := L^(J-j)*t
      have : NeZero t' := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) ht.ne'⟩
      let Q' := towerSide L t' j 0
      let X := rectChain (towerSide L t' j) (towerSide L t' j)
      have hQQ : Q = Q' := prefix_side_eq (L := L) (t := t) hjJ.le (Nat.zero_le j)
      have hmar := margin_of_square (by omega : 2 ≤ L) hB1 hjJ hJN hsize
        (show L^J ∣ Q from ⟨t, by simp [Q, towerSide]⟩)
      have hAd : (rectChain (towerSide L t J) (towerSide L t J)).IsAdmitted K.grid s A J := by
        rw [hsetup.1]
        exact rectChain_isAdmitted φ L t t J s A hJN (fun k hk => ⟨hside k hk, hside k hk⟩)
      have hAd' : X.IsAdmitted K.grid s A j := short_admission hsetup.1 hjJ.le hJN hside
      have hmargin : LocMargin L N j Q' Q' (B j) Pper := by
        rw [← hQQ]
        exact ⟨J, hmar⟩
      obtain ⟨hmom, hEq⟩ := hdyadic t hQ hAd
      have hmom' := (PointPredictionPrefix.proof n l L t j J hjJ.le K.grid b B G β M Cp
          (max p 8).toNNReal D).mp hmom
      have hm8 := moments_lower (p := 8) (Real.ofNat_le_toNNReal.mpr (le_max_right p 8))
        (probability_marginals (β := β) hn hAd'.compatible hregular) hmom'
      have hmean' := hmean N β b B Y κ G hsetup 0 j (by simpa using hj)
        (by simpa using (le_max_left Bm _).trans hBj) t' t'
        (by simpa only [Nat.zero_add] using hAd') (by simpa only [Nat.zero_add] using hmargin)
      have haxes : SpinMeanAxes (n := n) K L l 0 j β b B 8 Cm X := by
        simpa only [Nat.zero_add] using hmean'.1
      have hPshort := mean_short hjJ.le (by omega) hregular D htest Pred hEq
      have hread : eLpNorm (massRead (t := Q') (w := Q') Subtype.val f) 8
          (torusLaw β Q' Q' n) ≤ ENNReal.ofReal (C / (B j).sqrt) :=
        short_mean_patch_norm (t := t') hn hsetup.1 hBzero hB1 hb hCp.le hCm.le
          D htest Pred (fun v => (hPred v).1) z x hx hsub hAd'.compatible hregular
          hm8 haxes (fun q => hPshort q x)
      change 4 * (L^J + 2) ≤ R' at hfit
      refine ⟨by omega, Q, inferInstance, hQ, hQdy, hlo, hhi, ?_⟩
      have transfer_eq (u v : ℕ) [NeZero u] [NeZero v] (he : u = v) :
          eLpNorm (massRead (t := v) (w := v) Subtype.val f) 8
            (torusLaw β v v n) ≤ ENNReal.ofReal (C / (B j).sqrt) →
          eLpNorm (massRead (t := u) (w := u) Subtype.val f) 8
            (torusLaw β u u n) ≤ ENNReal.ofReal (C / (B j).sqrt) := by
        subst v
        exact id
      exact transfer_eq Q Q' hQQ hread
    have hdiv : 0 ≤ C / (B j).sqrt := by positivity
    have he : ENNReal.ofReal (4 * (2 : ℝ)) = 8 := by norm_num
    have hcomp' (R' : ℕ) (hR' : 3 ≤ R') (haR' : a * rBeta n β ≤ R') :
        4 * L^J ≤ R' ∧ ∃ (Q : ℕ) (_ : NeZero Q), 3 ≤ Q ∧ IsDyadic Q ∧
          (R' : ℝ) / Real.sqrt 2 ≤ Q ∧ (Q : ℝ) ≤ Real.sqrt 2 * R' ∧
          eLpNorm (massRead (t := Q) (w := Q) Subtype.val f) (ENNReal.ofReal (4*2))
            (torusLaw β Q Q n) ≤ ENNReal.ofReal (C / (B j).sqrt) := by
      rw [he]
      exact hcomp R' hR' haR'
    have hres := htrans β hβt' 0 (L^J) f hf hfb 2 (C / (B j).sqrt) (by norm_num)
      hdiv hcomp' R μ hμ o
    have hreadm := read_measurable
      (meanPatch_measurable (by omega : 2 ≤ n) hsub Z (hPred x).1) o
    have hh := eLpNorm_norm (p := (2:ℝ≥0∞)) (μ := μ) _ hreadm.aestronglyMeasurable
    rw [ENNReal.ofReal_ofNat] at hres
    change eLpNorm (fun q => ‖meanPatch hsub Z (Pred x) (fun y => q (o + toTorus R y))‖)
      2 μ ≤ _ at hres
    rw [hh] at hres
    simpa only [meanPatch_read, Z, mul_div_assoc] using hres
  · refine ⟨2, by norm_num, ?_⟩
    intro β b B Y κ G N s hsetup
    exact (hH hsetup.2.2.2.2.2.2.2.2.2.1).elim

end SigmaModel
