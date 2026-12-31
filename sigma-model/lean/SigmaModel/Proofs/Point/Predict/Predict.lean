module

public import SigmaModel.Proofs.Point.Predict.Scales
public import SigmaModel.Proofs.Point.Predict.Transfer
public import SigmaModel.Proofs.Point.Predict.DualPatch
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Loc.Score.Scales

/-! PointPredict, L7618–L7626 and L7656–L7661.
Apply the dyadic prediction at moment 4p before transferring the local dual. -/

public section

namespace SigmaModel.PointPredictAux

open MeasureTheory
open scoped NNReal ENNReal

theorem moments_lower {n l j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {G : ℕ → Lattice → Lattice → ℝ} {β M C : ℝ} {X : TorusChain}
    {D : SpinPredictionData n l g b 0} {p q : ℝ≥0} (hpq : p ≤ q)
    (hprob : ∀ i ≤ j, IsProbabilityMeasure (X.locMarginal (n := n) g b β i))
    (h : SpinPredictionMoments G B j β q M C X D) :
    SpinPredictionMoments G B j β p M C X D := by
  have lower {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → E} {c : ℝ}
      (hf : SpinLpLe μ q f c) : SpinLpLe μ p f c :=
    ⟨hf.1, (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpq)).trans hf.2⟩
  intro m hm x
  have hi : 0 + m ≤ j := by omega
  let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (0+m)) := hprob _ hi
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h m hm x
  refine ⟨lower h₁, lower h₂, fun o ho => ⟨lower (h₃ o ho).1, lower (h₃ o ho).2⟩, ?_,
    lower h₅⟩
  intro hlt
  let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (0+m+1)) := hprob _ (by omega)
  exact lower (h₄ hlt)

theorem probability_marginals {n J : ℕ} {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hc : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k) :
    ∀ i ≤ J, IsProbabilityMeasure (X.locMarginal (n := n) g b β i) := by
  intro i hi
  exact (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).2
    (⟨i, by omega⟩ : Fin (J+1)) |>.2.2.1

end SigmaModel.PointPredictAux

namespace SigmaModel

open MeasureTheory PointPredictAux
open scoped NNReal ENNReal

theorem PointPredict.proof_of (hdyadic : PointPredictDyadic.Stmt)
    (hwindow : CountWindow.Stmt) (hmass : TheoremA.Stmt) : PointPredict.Stmt := by
  intro n hn φ Ag F hφ
  obtain ⟨L₀, hL₀, hdy⟩ := hdyadic n hn φ Ag F hφ
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL hLd K σ A Pcut Dlog H M₀ hA hM₀ hreg a ha l p M hl hp hM
  have hL4 := hL₀.trans hL
  obtain ⟨C, Cp, P₀, Kp, hC, hCp, hP₀, hd⟩ :=
    hdy L hL hLd K σ A Pcut Dlog H M₀ hA hM₀ hreg l (4*p) M hl (by linarith) hM
  obtain ⟨Ct, βt, hCt, hβt, htrans⟩ := local_transfer hwindow hmass hn ha
  refine ⟨Ct*C, Cp, P₀, Kp, mul_pos hCt hC, hCp, hP₀, ?_⟩
  intro Pper hPper
  obtain ⟨Bd, hBd, hd⟩ := hd Pper hPper
  by_cases hH : 2 ≤ H
  · obtain ⟨T, hT, hscale⟩ := comparison_scales (P := Pcut) (D := Dlog) (A := A)
      hn hL4 hLd hH ha hM₀.le (hP₀.trans_le hPper)
    let B₀ := max Bd (max T βt)
    refine ⟨B₀, hBd.trans_le (le_max_left ..), ?_⟩
    intro β b B Y κ G N s hsetup hsc j hj hBj J
    have hrem := hsetup.2.2.2.2.2.2.2.2.2.2
    have hRem (k : ℕ) (hk : k ≤ N) :
        IsRemaining n β ((L : ℝ)^k) (B k) ∧ |b k-B k| ≤ M₀ := (hrem.2.2.2 k hk).2
    have hβ := hrem.2.1
    have hBβ := (hRem j hj).1.le hn
    have hβt' : βt ≤ β := ((le_max_right T βt).trans
      ((le_max_right Bd _).trans hBj)).trans hBβ
    have hB1 : 1 ≤ B j := (hBd.trans_le ((le_max_left ..).trans hBj)).le
    obtain ⟨hjJ, hJN, hsize, hperiod⟩ := hscale β b B hβ hRem j hj
      ((le_max_left T βt).trans ((le_max_right Bd _).trans hBj))
    obtain ⟨D, Pred, htests, hPred, hdyadic⟩ :=
      hd β b B Y κ G hsetup hsc j hj ((le_max_left ..).trans hBj)
    refine ⟨D, Pred, htests, hPred, ?_, ?_⟩
    · intro t _ sides R X hR hAd
      have hmar := margin_of_square (by omega : 2 ≤ L) hB1 hjJ hJN hsize
        (show L ^ J ∣ R from ⟨t, by simp [R, sides, towerSide]⟩)
      obtain ⟨hm, heq, _⟩ := hdyadic t hR hmar hAd
      have hregular (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
        refine ⟨by rw [hsetup.1]; exact hreg.1, ?_⟩
        have h := (hrem.2.2.2 i (hi.le.trans hj)).1.1
        have hs := LocScore.stepScale_pos hn (by omega : 2 ≤ L) (P := Pcut) (D := Dlog) hH N i
        exact lt_of_lt_of_le (by linarith : 0 < s.h i / 2) h
      have hprob := probability_marginals (β := β) hn (hAd.mono hjJ.le).compatible hregular
      exact ⟨moments_lower (by
        apply Real.toNNReal_mono
        exact max_le_max (by linarith) le_rfl) hprob hm, heq⟩
    · intro R μ _ hμ o s₀ hs₀ c
      let Z := spinAmplitude n l β (B j)
      obtain ⟨f, hf, hfb, hread⟩ := dual_patch hn β s₀ Z (by linarith) hs₀ Pred hPred c
      let W := (L : ℝ)^j / (s₀ * (B j).sqrt) *
        min (∑ x, |c x|) ((L : ℝ)^j * Real.sqrt (∑ x, (c x)^2)) +
        (B j)^(-M) * ∑ x, |c x|
      have hW : 0 ≤ W := by dsimp [W]; positivity
      have hcomp (R' : ℕ) (hR' : 3 ≤ R') (haR' : a * rBeta n β ≤ R') :
          4 * (L ^ J + 2) ≤ R' ∧ ∃ (Q : ℕ) (_ : NeZero Q), 3 ≤ Q ∧ IsDyadic Q ∧
            (R' : ℝ) / Real.sqrt 2 ≤ Q ∧ (Q : ℝ) ≤ Real.sqrt 2 * R' ∧
            eLpNorm (massRead (t := Q) (w := Q) Subtype.val f) (ENNReal.ofReal (4*p))
              (torusLaw β Q Q n) ≤ ENNReal.ofReal (C * W) := by
        obtain ⟨t, ht, hQ, hQdy, hlo, hhi, hfit, hside⟩ := hperiod R' hR' haR'
        have : NeZero t := ⟨ht.ne'⟩
        let Q := towerSide L t J 0
        refine ⟨hfit, Q, inferInstance, hQ, hQdy, hlo, hhi, ?_⟩
        have hmar := margin_of_square (by omega : 2 ≤ L) hB1 hjJ hJN hsize
          (show L ^ J ∣ Q from ⟨t, by simp [Q, towerSide]⟩)
        have hAd : (rectChain (towerSide L t J) (towerSide L t J)).IsAdmitted K.grid s A J := by
          rw [hsetup.1]
          exact rectChain_isAdmitted φ L t t J s A hJN (fun k hk => ⟨hside k hk, hside k hk⟩)
        have hb := (hdyadic t hQ hmar hAd).2.2 s₀ hs₀ c
        have hQR : L^J+2 ≤ Q := by
          have hh := (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mp hlo
          have hsqrt : Real.sqrt (2:ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
          have hq : (2 : ℝ) * (L ^ J + 2) ≤ Q := by
            have hh' := hh.trans (by simpa [mul_comm] using
              mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg Q))
            have hf' : (4 : ℝ) * (L ^ J + 2) ≤ R' := by exact_mod_cast hfit
            linarith
          exact_mod_cast (show (L : ℝ)^J + 2 ≤ Q by linarith)
        have he := dual_patch_norm (μ := torusLaw β Q Q n)
          (measurable_massRead Subtype.val hf)
          (fun q => by simpa only [zero_add, massRead, toTorus] using
            (hread Q (Or.inr hQR) 0 q).1)
          (fun q => by simpa only [zero_add, massRead, toTorus] using
            (hread Q (Or.inr hQR) 0 q).2) (by linarith : 0 < 4*p)
        rw [← he]
        change eLpNorm (pointDual β s₀ (square 0 (L^J)) (dualSource Z Pred c 0))
          (ENNReal.ofReal (4*p)) (torusLaw β Q Q n) ≤ ENNReal.ofReal (C*W)
        change eLpNorm (pointDual β s₀ (square 0 (L^J)) (dualSource Z Pred c 0))
          (ENNReal.ofReal (4*p)) (torusLaw β Q Q n) ≤ _ at hb
        simpa only [W, Nat.cast_pow] using hb
      have hresult := htrans β hβt' (-1,-1) (L ^ J + 2) f hf hfb p (C*W)
        (by linarith) (mul_nonneg hC.le hW) hcomp R μ hμ o
      have hRfit : R = 0 ∨ L^J+2 ≤ R := by
        cases hμ with
        | torus R hR haR => exact Or.inr (by have := (hcomp R hR haR).1; omega)
        | plane => exact Or.inl rfl
      have he := dual_patch_norm (μ := μ) (read_measurable hf o)
        (fun q => (hread R hRfit o q).1) (fun q => (hread R hRfit o q).2)
        (by linarith : 0 < p)
      rw [← he] at hresult
      change eLpNorm (pointDual β s₀ (square o (L^J)) (dualSource Z Pred c o))
        (ENNReal.ofReal p) μ ≤ _
      simpa only [Z, W, Nat.cast_pow, mul_assoc] using hresult
  · refine ⟨2, by norm_num, ?_⟩
    intro β b B Y κ G N s hsetup
    exact (hH hsetup.2.2.2.2.2.2.2.2.2.1).elim

end SigmaModel
