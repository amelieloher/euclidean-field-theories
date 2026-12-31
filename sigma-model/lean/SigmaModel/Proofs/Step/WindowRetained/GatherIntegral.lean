module

public import SigmaModel.Proofs.Step.WindowRetained.CumulantGather
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceSum

/-! Regroup the retained low logarithm into one singleton mean, one covariance of
summed order-two factors, and the diagonal cutoff correction, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The summed first-power field and its anchored order-two subfield. -/
@[expose] noncomputable def anchoredFactor (A : Finset (StepLabel G G')) (Y : G')
    (s : StepState n G G') : 𝕜 :=
  ∑ a ∈ A, (X.anchor a Y : 𝕜) * X.factor s a

@[expose] noncomputable def totalFactor (A : Finset (StepLabel G G'))
    (s : StepState n G G') : 𝕜 :=
  ∑ a ∈ A, X.factor s a

@[expose] noncomputable def repetitionCorrection (A : Finset (StepLabel G G')) (Y : G')
    (s : StepState n G G') : 𝕜 :=
  ∑ a ∈ A, (X.anchor a Y : 𝕜) *
    (2 * X.factor s (repeatedLabel a) - X.factor s a ^ 2)

/-- The common-region identity when each retained singleton and product is integrable.
Separation of disjoint supports allows replacing connectedJoint by the full joint integral. -/
theorem gathered_integral (Y : G') (B : Finset G') (V : Config G' n)
    (h : CommonRegion X (X.T'.ball X.M' Y) B V)
    (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ X.T'.ball X.M' Y)
    (hi : ∀ a ∈ L, Integrable (fun z => X.factor (X.calmState B V z) a)
      (X.noise n B ∅))
    (hip : ∀ a ∈ L, a.order = 2 → ∀ b ∈ L, b.order = 2 →
      Integrable (fun z => X.factor (X.calmState B V z) a *
        X.factor (X.calmState B V z) b) (X.noise n B ∅))
    (hsep : ∀ a ∈ L, a.order = 2 → ∀ b ∈ L, b.order = 2 →
      Disjoint (X.supp a) (X.supp b) →
      factorJoint X B V a b = factorMean X B V a * factorMean X B V b) :
    let P := X.T'.ball X.M' Y;
    let E := X.T'.bondsIn P;
    let F := L.filter IsOrdinaryFirst;
    let A := L.filter (fun a => a.order = 2);
    let μ := X.noise n B ∅;
    -((X.lowOut - X.smoothSingles).gather X.T' X.M' Y P E V) =
      (∫ z, anchoredFactor X F Y (X.calmState B V z) ∂μ) +
      (2 : 𝕜)⁻¹ * integralCovariance μ
        (fun z => anchoredFactor X A Y (X.calmState B V z))
        (fun z => totalFactor X A (X.calmState B V z)) +
      (2 : 𝕜)⁻¹ * ∫ z, repetitionCorrection X A Y (X.calmState B V z) ∂μ := by
  classical
  dsimp only
  let F := L.filter IsOrdinaryFirst
  let A := L.filter (fun a => a.order = 2)
  let μ := X.noise n B ∅
  let w (a : StepLabel G G') : 𝕜 := X.anchor a Y
  let W (a : StepLabel G G') (z : X.free B ∅ × Fin n → ℝ) :=
    X.factor (X.calmState B V z) a
  have hc (a b : StepLabel G G') (ha : a ∈ A) (hb : b ∈ A) :
      connectedJoint X B V a b = factorJoint X B V a b := by
    unfold connectedJoint
    split
    · rename_i hd
      exact (hsep a (mem_filter.mp ha).1 (mem_filter.mp ha).2
        b (mem_filter.mp hb).1 (mem_filter.mp hb).2 hd).symm
    · rfl
  have hrep (a : StepLabel G G') (ha : a ∈ A) : repeatedLabel a ∈ L := by
    rw [hL, repeated_label_order (mem_filter.mp ha).2, repeated_label_supp]
    exact ⟨by omega, (hL a |>.mp (mem_filter.mp ha).1).2⟩
  have hm : (∑ a ∈ F, w a * factorMean X B V a) =
      ∫ z, anchoredFactor X F Y (X.calmState B V z) ∂μ := by
    exact (integral_weighted_sum μ F w W (fun a ha => hi a (mem_filter.mp ha).1)).symm
  have hp : (∑ p ∈ A ×ˢ A, w p.1 *
        (connectedJoint X B V p.1 p.2 - factorMean X B V p.1 * factorMean X B V p.2)) =
      integralCovariance μ
        (fun z => anchoredFactor X A Y (X.calmState B V z))
        (fun z => totalFactor X A (X.calmState B V z)) := by
    have hcov := integral_covariance_sum μ A A w (fun _ => 1) W
      (fun a ha => hi a (mem_filter.mp ha).1) (fun a ha => hi a (mem_filter.mp ha).1)
      (fun a ha b hb => hip a (mem_filter.mp ha).1 (mem_filter.mp ha).2
        b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
    simp only [one_mul, mul_one] at hcov
    rw [show totalFactor X A = fun s => ∑ a ∈ A, 1 * X.factor s a from by
      funext s; simp [totalFactor]]
    change _ = integralCovariance μ (fun z => ∑ a ∈ A, w a * W a z)
      (fun z => ∑ a ∈ A, 1 * W a z)
    simp only [one_mul]
    rw [hcov]
    apply sum_congr rfl
    intro p hp
    rw [hc p.1 p.2 (mem_product.mp hp).1 (mem_product.mp hp).2]
    unfold factorJoint factorMean integralCovariance W μ
    rfl
  have hd : (∑ a ∈ A, w a *
      (2 * factorMean X B V (repeatedLabel a) - connectedJoint X B V a a)) =
      ∫ z, repetitionCorrection X A Y (X.calmState B V z) ∂μ := by
    let D (a : StepLabel G G') (z : X.free B ∅ × Fin n → ℝ) :=
      2 * W (repeatedLabel a) z - W a z ^ 2
    have hD (a : StepLabel G G') (ha : a ∈ A) : Integrable (D a) μ := by
      apply ((hi _ (hrep a ha)).const_mul 2).sub
      simpa only [pow_two] using hip a (mem_filter.mp ha).1 (mem_filter.mp ha).2
        a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    change _ = ∫ z, ∑ a ∈ A, w a * D a z ∂μ
    rw [integral_weighted_sum μ A w D hD]
    apply sum_congr rfl
    intro a ha
    congr 1
    rw [hc a a ha ha]
    unfold D factorMean factorJoint
    rw [integral_sub ((hi _ (hrep a ha)).const_mul 2) (by
      simpa only [pow_two] using hip a (mem_filter.mp ha).1 (mem_filter.mp ha).2
        a (mem_filter.mp ha).1 (mem_filter.mp ha).2), integral_const_mul]
    simp only [pow_two, W]
  rw [gather_cumulants X Y B V h L hL, hm, hp, hd]

end SigmaModel.WindowRetained
