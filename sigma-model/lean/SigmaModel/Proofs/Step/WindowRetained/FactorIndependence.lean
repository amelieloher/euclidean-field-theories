module

public import SigmaModel.Proofs.Step.WindowRetained.GaussianReads
public import SigmaModel.Proofs.Step.WindowRetained.ReadCovariance
public import SigmaModel.Proofs.Step.WindowRetained.NoiseRead
public import SigmaModel.Proofs.Step.WindowRetained.CumulantSum

/-! Exact disappearance of disjoint retained covariances in a common region,
LowWindowRetainedBound, L2012–L2018. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset Bg.Polymer Bg
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The original masked factor is measurable whenever its singleton sampled integrand is. -/
theorem measurable_ordinary_factor (B : Finset G') (V : Config G' n)
    (k : TermKind) (o : G') (R : Finset G') (j : Fin 3)
    (h : Measurable (fun p : Config (X.fixed B
        (StepOn.patternOf ({StepLabel.term k o R j} : Finset (StepLabel G G')))) n ×
        (X.free B (StepOn.patternOf {StepLabel.term k o R j}) × Fin n → ℝ) =>
      X.integrand B {StepLabel.term k o R j} V (fun _ => none)
        (X.sample B (StepOn.patternOf {StepLabel.term k o R j}) V p.1 p.2))) :
    Measurable (fun z : X.free B ∅ × Fin n → ℝ =>
      X.factor (X.calmState B V z) (.term k o R j)) := by
  have hm : StepOn.patternOf ({StepLabel.term k o R j} : Finset (StepLabel G G')) = ∅ := by
    simp [StepOn.patternOf, StepLabel.marks]
  change Measurable (fun p : Config (X.fixed B ∅) n ×
      (X.free B ∅ × Fin n → ℝ) => X.integrand B {StepLabel.term k o R j} V
      (fun _ => none) (X.sample B ∅ V p.1 p.2)) at h
  have he (z : X.free B ∅ × Fin n → ℝ) :
      X.integrand B {StepLabel.term k o R j} V (fun _ => none)
        (X.sample B ∅ V (fun y => X.parent V y) z) =
      X.factor (X.calmState B V z) (.term k o R j) := by
    unfold StepOn.integrand
    simp only [hm]
    rw [MarkedJets.marked_empty X _ _ _ rfl]
    simp [StepOn.calmState]
  let F (z : X.free B ∅ × Fin n → ℝ) :
      Config (X.fixed B ∅) n × (X.free B ∅ × Fin n → ℝ) :=
    (fun y => X.parent V y, z)
  have hf : Measurable F := measurable_const.prodMk measurable_id
  have h' := h.comp hf
  change Measurable (fun z => X.integrand B {StepLabel.term k o R j} V
    (fun _ => none) (X.sample B ∅ V (fun y => X.parent V y) z)) at h'
  simpa only [he] using h'

variable {X}
variable (hScales : ExpRegion.ReadScales X.toStepData)
  (hc : X.T.IsCoarse X.g X.T') {r : ℕ} {δ κ : ℝ}
  (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (hK : X.K.IsRegular X.T X.M X.u 32 κ)
  (B : Finset G') (V : Config G' n)

include hScales hc hF hK in
/-- Two ordinary factors with disjoint supports have independent Gaussian reads even
when the law is taken in a region larger than their supports. -/
theorem ordinary_factor_independence (hPSD : (X.matC B ∅).PosSemidef)
    (k l : TermKind) (o p : G') (R S : Finset G') (i j : Fin 3)
    (ha : X.supp (.term k o R i) ⊆ B) (hb : X.supp (.term l p S j) ⊆ B)
    (hd : Disjoint (X.supp (.term k o R i)) (X.supp (.term l p S j)))
    (hMa : Measurable (fun z : X.free B ∅ × Fin n → ℝ =>
      X.factor (X.calmState B V z) (.term k o R i)))
    (hMb : Measurable (fun z : X.free B ∅ × Fin n → ℝ =>
      X.factor (X.calmState B V z) (.term l p S j))) :
    factorJoint X B V (.term k o R i) (.term l p S j) =
      factorMean X B V (.term k o R i) * factorMean X B V (.term l p S j) := by
  classical
  let a : StepLabel G G' := .term k o R i
  let b : StepLabel G G' := .term l p S j
  let I := X.free B ∅ × Fin n
  let P := Matrix.kronecker (X.matC B ∅) (1 : Matrix (Fin n) (Fin n) ℝ)
  let A : Finset I := univ.filter fun x =>
    x.1.val ∈ X.sites (ExpRegion.readBlocks X {a})
  let C : Finset I := univ.filter fun x =>
    x.1.val ∈ X.sites (ExpRegion.readBlocks X {b})
  have hP : P.PosSemidef := hPSD.kronecker Matrix.PosSemidef.one
  have hcross (x : I) (hx : x ∈ A) (y : I) (hy : y ∈ C) : P x y = 0 := by
    change X.covK B ∅ x.1.val y.1.val * (1 : Matrix (Fin n) (Fin n) ℝ) x.2 y.2 = 0
    have hdisj : Disjoint (supportUnion X.supp {a}) (supportUnion X.supp {b}) := by
      simpa [a, b, supportUnion] using hd
    rw [separated_read_covariance X hScales.grid hc hScales.side hdisj B ∅
      (mem_filter.mp hx).2 (mem_filter.mp hy).2, zero_mul]
  change (∫ z, X.factor (X.calmState B V z) a * X.factor (X.calmState B V z) b
      ∂gaussianCoords 0 P) = _
  apply gaussian_read_factorization P hP A C hcross _ _ hMa hMb
  · intro x y hxy
    exact ordinary_factor_noise_read X hScales hc hF hK B V k o R i ha x y
      (fun z hz s => hxy (z,s) (mem_filter.mpr ⟨mem_univ _, hz⟩))
  · intro x y hxy
    exact ordinary_factor_noise_read X hScales hc hF hK B V l p S j hb x y
      (fun z hz s => hxy (z,s) (mem_filter.mpr ⟨mem_univ _, hz⟩))

end SigmaModel.WindowRetained
