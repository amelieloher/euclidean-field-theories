module

public import SigmaModel.Proofs.Mob.RadialReduction.UniformPrediction
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceFamily
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales

/-! L5194–L5227. The local charts and divergence bounds from the regular reference setup. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- The numerical conditions needed to read one local predictor on the reference interval. -/
structure PredictionScales (N : ℕ) (b B : ℕ → ℝ) (u : ℕ)
    (M₀ bout Bd Kb Cs br₀ : ℝ) : Prop where
  level : u+1 ≤ N
  large : 2*M₀+4 ≤ B u
  close : |b u-B u| ≤ M₀
  B_pos : 1 < B u
  b_pos : 0 < b u
  div_threshold : Bd ≤ B (u+1)
  output_threshold : bout ≤ b u
  output_threshold' : bout ≤ b (u+1)
  spacing : |b (u+1)-b u| ≤ Kb
  score : Cs ≤ b u
  ref_threshold : br₀ ≤ B u

/-- Specialize the deterministic predictor and the radius-uniform divergence theorem
to the action from the common reference family. -/
theorem prediction_from_setup {n L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {K : StepRules} {P D H : ℝ} {N : ℕ}
    {Ag : ℕ → ℝ} {F : FormClass} {cg cs Cst A : ℝ} {σ : ℕ → ℕ → ℝ}
    {β M₀ : ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {κ : ℕ → Lattice → ℝ} {C₀ : ℕ → Lattice → Lattice → ℝ}
    {O : ℕ → StepOps Lattice Lattice} {ε : ℕ → EdgeCoef}
    (hs : RegularSetup φ K (⟨L,H,P,D,N⟩ : StepScales n) Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε)
    (hM₀ : 0 ≤ M₀)
    {q : ℝ≥0} {acc A' A₀ Cs Cm Cd Pper br₀ Bmom bout Bd Kb : ℝ} {K' dr d amax : ℕ}
    (R : ∀ i, (spinActionPatch (1+Real.log (B i)) 0 → Amb n) → ℝ)
    (T : SpinPredictionData n 1 K.grid b 0)
    (hfamily : MobReferenceFamily L K (⟨L,H,P,D,N⟩ : StepScales n) A β b B κ C₀ O cg q
      (acc+3) A' A₀ Cs Cm K' dr Pper br₀ Bmom R T)
    {levels : Finset ℕ} {periods : Set TuplePeriod}
    (hsc : ∀ u ∈ levels, PredictionScales N b B u M₀ bout Bd Kb Cs br₀)
    (hperiod : ∀ t ∈ periods, ∃ (t₀ w₀ : ℕ) (ht : NeZero t₀) (hw : NeZero w₀),
      letI := ht
      letI := hw
      t.X = rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k) ∧
      (∀ u ∈ levels, u+1 ≤ t.k) ∧
      ∀ u ≤ t.k, t.X.IsAdmitted (fun _ => ordinaryGrid φ L) (⟨L,H,P,D,N⟩ : StepScales n) A u ∧
        LocMargin L N u (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0) (B u) Pper)
    (hout : ∀ (l a : ℕ), 1 ≤ l → l ≤ d → 1 ≤ a → a ≤ amax →
      ∀ (b b' : ℝ), bout ≤ b → bout ≤ b' → |b'-b| ≤ Kb →
      ∀ (D : SpinAuxiliary L (spinRadius a b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ Ag F cs Cst b σ A A₀ dr D O a →
      ∀ (o : Lattice) (m : ℝ) (f : LocalTest (spinWindow o (spinRadius a b)) n l 1 m),
      ∃ P : LocalPrediction n l L (spinRadius a b) (spinOutputRadius a b')
          (ordinaryGrid φ L) o b, P.1 = D ∧ LocalPrediction.Valid P b' m f)
    (hdiv : ∀ (a : ℕ), 1 ≤ a → a ≤ amax → ∀ u : ℕ, u+1 ≤ N →
      Bd ≤ B (u+1) → 1 < B u → 0 < b u →
      ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
        let X := rectChain t w
        X.IsAdmitted K.grid (⟨L,H,P,D,N⟩ : StepScales n) A (u+1) →
        LocMargin L N (u+1) (t 0) (w 0) (B (u+1)) Pper →
        ∀ o : Lattice, ∀ (O : StepOps Lattice Lattice) (ε ε' : EdgeCoef),
        O.IsRegularStep (K.grid u) Ag F cg cs Cst (κ u) (C₀ u) ε ε' →
        let θ := 1+Real.log (B u)
        ∀ (R : (spinActionPatch θ 0 → Amb n) → ℝ), ContDiff ℝ (⊤ : ℕ∞) R →
        (∀ (v : LocWord (spinActionPatch θ 0) n) (q : Config (spinActionPatch θ 0) n),
          v.IsUnit → v.length ≤ 6 → spinNoise (b u)^v.length *
          |rotWord v R (ambientConfig q)| ≤ A₀*spinNoise (b u)^6*θ^dr) →
        SpinScoreLe K X β b u
          (fun x q => spinActionMain K u θ (b u) (κ u) x q + spinActionTranslate R x q)
          q ((b u)^(-acc-4)) →
        RadiusFieldTransferAt X K.grid b β (i := u) (spinWindow o (spinRadius a (b u)))
          (spinWindow ((K.grid u).index o) (spinOutputRadius a (b (u+1)))) o
          (spinLevelLaw L K u O (κ u) (b u) θ cg R a) q Cd acc) :
    UniformPrediction n L φ b β q Cd acc d amax levels periods := by
  let chart (u a : ℕ) := spinLevelLaw L K u (O u) (κ u) (b u)
    (1+Real.log (B u)) cg (R u) a
  apply uniform_prediction_of_chart chart
  · intro u hu rank a hrank hrank' ha haa o m f
    let h := hsc u hu
    obtain ⟨hR,hrot,hjet,_⟩ := hfamily.1 u (Nat.le_of_succ_le h.level) h.ref_threshold
    have hchart := reference_chart (congrFun hs.grid u) (hs.coeff u) (hs.step u) hM₀
      h.large h.close (R u) hR hrot hjet (a := (a:ℝ))
    exact hout rank a hrank hrank' ha haa (b u) (b (u+1))
      h.output_threshold h.output_threshold' h.spacing (chart u a) (O u) hchart o m f
  · intro u hu a ha haa t ht y
    let h := hsc u hu
    obtain ⟨t₀,w₀,hT,hW,hX,huk,hprefix⟩ := hperiod t ht
    let _ := hT
    let _ := hW
    have hu₁ := huk u hu
    obtain ⟨had₀,hm₀⟩ := hprefix u (Nat.le_trans (Nat.le_succ u) hu₁)
    obtain ⟨had₁,hm₁⟩ := hprefix (u+1) hu₁
    have had₀' : (rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k)).IsAdmitted
        K.grid (⟨L,H,P,D,N⟩ : StepScales n) A u := by rw [hs.grid,← hX]; exact had₀
    have had₁' : (rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k)).IsAdmitted
        K.grid (⟨L,H,P,D,N⟩ : StepScales n) A (u+1) := by rw [hs.grid,← hX]; exact had₁
    obtain ⟨hR,hrot,hjet,hscore⟩ := hfamily.1 u (Nat.le_of_succ_le h.level) h.ref_threshold
    have hscore₀ := hscore (towerSide L t₀ t.k) (towerSide L w₀ t.k) had₀' hm₀
    have hscore₁ : SpinScoreLe K (rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k)) β b u
        (fun x q => spinActionMain K u (1+Real.log (B u)) (b u) (κ u) x q +
          spinActionTranslate (R u) x q) q ((b u)^(-acc-4)) := by
      intro w hw hunit
      have hh := hscore₀ w hw hunit
      refine ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hb₁ := (SpinPredictionBounds.log_comparison hM₀ h.large h.close).1.le
      exact (SpinPredictionBounds.score_absorb h.b_pos (M := acc+3) h.score).trans
        (Real.rpow_le_rpow_of_exponent_le hb₁ (by linarith only []))
    have hD := hdiv a ha haa u h.level h.div_threshold h.B_pos h.b_pos
      (towerSide L t₀ t.k) (towerSide L w₀ t.k) had₁' hm₁ y (O u) (ε u) (ε (u+1))
      (hs.step u) (R u) hR hjet hscore₁
    rw [hs.grid,← hX] at hD
    exact hD

end SigmaModel.MobRadialReduction
