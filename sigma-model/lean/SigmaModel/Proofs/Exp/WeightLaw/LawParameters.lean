module

public import SigmaModel.Proofs.Exp.WeightLaw.TestUniform

/-! Fixed-region assembly of the uniform law comparison, L7073–7092. -/

public section

namespace SigmaModel.WeightLaw

open Classical DensityTransferBound ExpRegion

/-- The fixed regular-step parameters used in the quantifiers of WeightContinuityEstimate. -/
structure LawParameters where
  n : ℕ
  Cl : StepClass
  L : ℕ
  σ : ℕ → ℕ → ℝ
  U : ℝ
  W : ℝ
  Kc : ℝ
  P : ℝ
  H : ℝ
  k : ℕ

@[expose] def LawParameters.Regular (p : LawParameters) (X : StepData) : Prop :=
  X.IsRegular p.Cl p.n p.L p.σ p.U p.W p.Kc p.P p.H p.k

/-- The estimates supplied by the uniform threshold choices. -/
structure LawInputs (p : LawParameters) (K Kl Km Kp r₀ : ℝ) (m : ℕ) : Prop where
  n : 3 ≤ p.n
  classValid : p.Cl.IsValid
  W : 1 ≤ p.W
  cutoff : 1 ≤ p.Kc
  kind : 1 ≤ Kl
  marked : 1 ≤ Km
  precision : 1 ≤ Kp
  scales : ∀ X, p.Regular X → LawScales X r₀
  small : ∀ X, p.Regular X → Kl*X.big^m*X.eps ≤ 1
  window : ∀ X, p.Regular X → ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G'), T.IsCoarse X.g T' →
    IsWindowPrecision ((X.cutO.fold T T').gram T.step X.S.c₀) T.dist Kp⁻¹ Kp Kp⁻¹ X.range
  kinds : ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 p.n G G'), p.Regular X.toStepData → ∀ δ κ,
    X.IsRegular 8 K δ κ true → X.HasKinds 0 1 m Kl 8 δ
  marks : ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 p.n G G'), p.Regular X.toStepData → ∀ δ κ,
    X.IsRegular 8 K δ κ true → MarkedEstimate X Km

/-- The two geometric scales needed in the common mean calculation are fixed by regularity. -/
theorem same_geometry_of_regular (p : LawParameters) {𝕜 : Type} [RCLike 𝕜]
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 p.n G G') (X₀ : StepOn ℝ p.n G G')
    (hX : p.Regular X.toStepData) (hX₀ : p.Regular X₀.toStepData)
    (hg : X.g = X₀.g) (hT : X.T = X₀.T) (hT' : X.T' = X₀.T') :
    SameGeometry X X₀ :=
  ⟨hg,hT,hT',hX.scaleM.1.trans hX₀.scaleM.1.symm,hX.scaleU.1.trans hX₀.scaleU.1.symm,
    hX.scaleK.trans hX₀.scaleK.symm⟩

/-- At fixed strength bounds the Gaussian scale has a positive lower bound. -/
theorem inner_scales_of_regular (p : LawParameters) {𝕜 : Type} [RCLike 𝕜]
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 p.n G G') (hX : p.Regular X.toStepData)
    {r₀ : ℝ} (hS : LawScales X.toStepData r₀) (hKc : 1 ≤ p.Kc)
    (hco : X.T.IsCoarse X.g X.T') (bmax : ℝ) (_hbmax : 1 ≤ bmax) (hb : X.b ≤ bmax) :
    InnerScales X (√bmax)⁻¹ 1 := by
  obtain ⟨ε,κ,C,hS₀,hO,_⟩ := hX.kernels
  have hKc' : 1 ≤ X.Kc := hX.scaleK.symm ▸ hKc
  refine ⟨⟨p.Cl.A,hO.grid⟩,hco,hS.output,hS.rot,
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hKc')) hS.read.threshold.le,
    hS.small,?_,?_⟩
  · unfold StepData.eps
    exact inv_anti₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hS.normal.strength))
      (Real.sqrt_le_sqrt hb)
  · unfold StepData.eps
    simpa using inv_anti₀ zero_lt_one (Real.one_le_sqrt.mpr hS.normal.strength)

end SigmaModel.WeightLaw
