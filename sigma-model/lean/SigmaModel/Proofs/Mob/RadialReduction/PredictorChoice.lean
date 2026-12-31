module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupTransfer
public import SigmaModel.Proofs.Spin.Output.Closed.SpinOutputRegular
public import SigmaModel.Proofs.Spin.Auxiliary.Windows
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# Choosing local predictors
L5196–L5218. A canonical output is determined by the local
chart; the small-noise and lifted-window conditions are uniform over centres.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

open Classical in
/-- Choose the predictor on its reduced output square for all admissible local charts.
The threshold can be fixed before the strengths or centres are supplied. -/
theorem choose_local_prediction :
    ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (c C : ℝ), 0 < c → 0 < C →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
    ∀ (l : ℕ) (a K : ℝ), 1 ≤ l → 1 ≤ a → 0 < K →
    ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b'-b| ≤ K →
    ∀ (D : SpinAuxiliary L (spinRadius a b) n) (O : StepOps Lattice Lattice),
    SpinStepChart φ Ag F c C b σpoly C_L A₀ d D O a →
    let g := ordinaryGrid φ L
    ∀ (o : Lattice) (B : ℝ) (f : LocalTest (spinWindow o (spinRadius a b)) n l 1 B),
    ∃ P : LocalPrediction n l L (spinRadius a b) (spinOutputRadius a b') g o b,
      P.1 = D ∧ LocalPrediction.Valid P b' B f := by
  intro n hn φ hφ Ag F c C hc hC
  obtain ⟨L₁,hL₁,hOut⟩ := output_test SpinOutputRegular.proof n hn φ hφ Ag F c C hc hC
  obtain ⟨L₂,hL₂,hGeo⟩ := SpinAuxWindows.proof φ hφ
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L _ hL σpoly C_L A₀ d hCL hA₀ l a K hl ha hK
  obtain ⟨b₁,hb₁,hOut⟩ := hOut L ((le_max_left _ _).trans hL) σpoly C_L A₀ d
    hCL hA₀ l a K hl ha hK
  obtain ⟨b₂,hb₂,hGeo⟩ := hGeo L ((le_max_right _ _).trans hL) a K ha hK
  obtain ⟨b₃,hb₃,hsmall⟩ := SpinContraction.noise_mul_log_pow_small 20
    (ε := (1/4:ℝ)) (by norm_num)
  refine ⟨max (max b₁ b₂) b₃,hb₃.trans_le (le_max_right _ _),?_⟩
  intro b b' hb hb' hdiff D O hchart g o B f
  have hb₁' : b₁ ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb'₁ : b₁ ≤ b' := (le_max_left _ _).trans ((le_max_left _ _).trans hb')
  have hb₂' : b₂ ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb'₂ : b₂ ≤ b' := (le_max_right _ _).trans ((le_max_left _ _).trans hb')
  have hbpos : 1 < b := hb₁.trans_le hb₁'
  have hσ : 0 < D.σ := by linarith [hchart.2.2.1,Real.log_nonneg hbpos.le]
  let Y : spinWindow (g.index o) (spinOutputRadius a b') :=
    ⟨g.index o,spinWindow_centre _ _⟩
  obtain ⟨out,hout⟩ := hOut b b' hb₁' hb'₁ hdiff D O hchart o Y rfl B f
  have hgeometry := (hGeo b b' hb₂' hb'₂ hdiff o).1
  refine ⟨⟨D,Y,out⟩,rfl,hgeometry,?_,hσ,?_,hout⟩
  · rw [hchart.1]
    exact (SpinPredictionBounds.noise_pos (zero_lt_one.trans hbpos)).le
  · have hs := hsmall b D.σ ((le_max_right _ _).trans hb) hσ.le hchart.2.2.2.1
    rw [hchart.1]
    linarith only [hs,show spinNoise b * (2*D.σ^20) =
      2 * (spinNoise b * D.σ^20) by ring]

/-- The action of the degree-one family realizes every enlarged local chart. -/
theorem reference_chart {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {K : StepRules}
    {Ag : ℕ → ℝ} {F : FormClass} {cg c C A b B M₀ A₀ a : ℝ}
    {σpoly : ℕ → ℕ → ℝ} {i d : ℕ}
    {O : StepOps Lattice Lattice} {κ : Lattice → ℝ} {G : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (hg : K.grid i = ordinaryGrid φ L)
    (hcoef : CoefBound (K.poly i) σpoly A)
    (hstep : O.IsRegularStep (K.grid i) Ag F cg c C κ G ε ε')
    (hM₀ : 0 ≤ M₀) (hB : 2*M₀+4 ≤ B) (hb : |b-B| ≤ M₀)
    (R : (spinActionPatch (1+Real.log B) 0 → Amb n) → ℝ) (hR : ContDiff ℝ (⊤ : ℕ∞) R)
    (hrot : ∀ (q : Config (spinActionPatch (1+Real.log B) 0) n)
      (g : Amb n ≃ₗᵢ[ℝ] Amb n), R (ambientConfig (rotConfig g q)) = R (ambientConfig q))
    (hjet : ∀ (v : LocWord (spinActionPatch (1+Real.log B) 0) n)
      (q : Config (spinActionPatch (1+Real.log B) 0) n), v.IsUnit → v.length ≤ 6 →
      spinNoise b^v.length * |rotWord v R (ambientConfig q)| ≤
        A₀ * spinNoise b^6 * (1+Real.log B)^d) :
    SpinStepChart φ Ag F c C b σpoly A A₀ d
      (spinLevelLaw L K i O κ b (1+Real.log B) cg R a) O a := by
  have hl := SpinPredictionBounds.log_comparison hM₀ hB hb
  refine ⟨rfl,rfl,hl.2.2.2.2.1,hl.2.2.2.2.2.1,K,i,κ,G,ε,ε',hg,hcoef,?_⟩
  exact spinLevelLaw_realization L K i O κ G ε ε' b (1+Real.log B) Ag F cg c C A₀ d
    R a hstep hR hrot hjet

end SigmaModel.MobRadialReduction
