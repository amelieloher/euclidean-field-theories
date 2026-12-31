module

public import SigmaModel.Proofs.Pin.RotationSource.Extract

/-! `PinRotationSourceAffine`, L4400–L4405, L4413–L4428 and L4495–L4502.
The common-frame polynomial jets of the uncut lift yield the single source
and both terms of the bracket, with accuracy-uniform leading coefficients. -/

public section

open scoped Matrix

namespace SigmaModel

open PinRotationSource LiftSource

noncomputable section

namespace PinRotationSource

/-- The size of the scalar coordinate array on the auxiliary square. -/
theorem arg_card {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (hs : 1 ≤ Real.log D.strength) :
    (Fintype.card (Arg D) : ℝ) ≤
      (8 * (L : ℝ)^2 * n) * Real.log D.strength^80 := by
  have h₁ := LiftFlatScore.sites_card_bound L hs
  have h₂ := LiftFlatScore.blocks_card_bound L hs
  change (Fintype.card
    ((Fine D × Fin n) ⊕ (Coarse D × Fin n)) : ℝ) ≤ _
  have he₁ : Fintype.card (Fine D × Fin n) = Fintype.card (Fine D) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have he₂ : Fintype.card (Coarse D × Fin n) = Fintype.card (Coarse D) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.card_sum, he₁, he₂, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  have hh := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hh]

def numericalConstant (n L : ℕ) (B M K : ℝ) : ℝ :=
  3 + B + K + SourceData.localBound n M + Fintype.card (Bg.RotPlane n) +
    8*(L : ℝ)^2*n

theorem numerical_bound {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {e : Sph n} {a B E M : ℝ} (H : SourceData D e a B E M)
    (K : ℝ) (hK : 0 ≤ K) (r : ℕ) (hE : E = K * Real.log D.strength ^ r) :
    H.T ≤ numericalConstant n L B M K * Real.log D.strength ^ max r 80 := by
  let s := Real.log D.strength
  let k := max r 80
  have hs := H.box.ready.hs
  have hp : 1 ≤ s^k := one_le_pow₀ hs
  have hB := H.bound
  have hM := H.localB_one
  have hC : (Fintype.card (Arg D) : ℝ) ≤ (8*(L:ℝ)^2*n)*s^k :=
    (arg_card D hs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (le_max_right _ _)) (by positivity))
  have hE' : E ≤ K*s^k := by
    rw [hE]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_left _ _)) hK
  have hR : H.R ≤ s^k := pow_le_pow_right₀ hs ((by decide : 55 ≤ 80).trans (le_max_right _ _))
  unfold SourceData.T numericalConstant
  change _ ≤ (3+B+K+H.localB+Fintype.card (Bg.RotPlane n)+8*(L:ℝ)^2*n)*s^k
  have h := le_mul_of_one_le_right
    (show 0 ≤ 2+B+H.localB+(Fintype.card (Bg.RotPlane n):ℝ) by positivity) hp
  linarith only [hC,hE',hR,h]

/-- All remainders have one common logarithmic budget. -/
theorem source_error {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {e : Sph n} {a B E M : ℝ} (H : SourceData D e a B E M)
    (hn : 3 ≤ n) {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass}
    {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V))
    (S : PinSource (Coarse D) n) (x : FineLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    |pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S x -
      (sourceModel H S x).eval H.g (args D p)| ≤
      (24+pairErrorBound n L a B M)*H.T^15*H.g^2 := by
  have hT := H.T_bounds.1
  have hP := planeBound_one n
  have hErr : 0 ≤ pairErrorBound n L a B M := by unfold pairErrorBound; positivity
  cases S with
  | inl α =>
    refine (single_error H α x p hp).trans ?_
    have hh := pow_le_pow_right₀ hT (by decide : 7 ≤ 15)
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 24*H.g^2 by positivity),
      mul_nonneg hErr (mul_nonneg (pow_nonneg (by linarith : 0 ≤ H.T) 15) (sq_nonneg H.g))]
  | inr αβ =>
    obtain ⟨α,β⟩ := αβ
    obtain ⟨Tα⟩ := kernel_trace H.box hn hc hcC hl hupper hspec e p hp x α
    obtain ⟨Tβ⟩ := kernel_trace H.box hn hc hcC hl hupper hspec e p hp x β
    exact (pair_error H hl.1 hl.2.1 α β x p hp Tα Tβ).trans
      (by nlinarith only [show 0 ≤ H.T^15*H.g^2 by positivity])

end PinRotationSource

/-- The uncut rotation source has a first-order affine expansion with
exponential diameter decay of its leading constant and input coefficients. -/
theorem PinRotationSourceAffine.proof : PinRotationSourceAffine.Stmt := by
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨a,B,ha,hB,hmodel⟩ := kernel_models n L hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨M,hM⟩ := multiplier_bound n
  obtain ⟨bG,hbG,hG⟩ := box_threshold n
  have hM₁ := hM.one
  have hP := planeBound_one n
  have hF : 0 ≤ fieldBound n L a B M := by unfold fieldBound SourceData.localBound; positivity
  have hE : 0 ≤ pairErrorBound n L a B M := by unfold pairErrorBound; positivity
  refine ⟨sourceBound n L a B M,a/32,?_,by positivity,?_⟩
  · unfold sourceBound pairBound SourceData.localBound
    positivity
  intro J Cjet
  obtain ⟨K,b₀,r,hK,hb₀,hmod⟩ := hmodel J Cjet
  let C₀ := numericalConstant n L B M K
  have hC₀ : 0 < C₀ := by dsimp [C₀]; unfold numericalConstant SourceData.localBound; positivity
  refine ⟨(24+pairErrorBound n L a B M)*C₀^15, max b₀ bG, 15*(max r 80),
    by positivity, hb₀.trans_le (le_max_left _ _), ?_⟩
  intro D hb hJ hupper hl hspec X I e S
  have G := hG L D ((le_max_right _ _).trans hb)
  obtain ⟨KM⟩ := hmod D ((le_max_left _ _).trans hb) hJ hupper hl hspec e
  let H : SourceData D e a B (K*Real.log D.strength^r) M :=
    ⟨KM,G,ha,hB,by positivity [G.ready.hs],hM⟩
  let W := sourceModel H S
  refine ⟨fun x => (W x).constTerm, fun x => (W x).linear.coeff 0,
    fun x j => (W x).linear.coeff (Finsupp.single (Sum.inl j) 1),
    fun x j => (W x).linear.coeff (Finsupp.single (Sum.inr j) 1),
    (source_coefficients H hl.1 hl.2.1 S).1, (source_coefficients H hl.1 hl.2.1 S).2, ?_, ?_⟩
  · intro α hα
    subst S
    funext x
    exact single_constant H α x
  · intro p hp
    change ‖pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S -
      ((fun x => (W x).constTerm) + spinNoise D.strength •
        ((fun x => (W x).linear.coeff 0) +
         (fun x j => (W x).linear.coeff (Finsupp.single (Sum.inl j) 1)) *ᵥ p.2 +
         (fun x j => (W x).linear.coeff (Finsupp.single (Sum.inr j) 1)) *ᵥ p.1))‖ ≤ _
    rw [← affine_components W H.g p]
    refine (pi_norm_le_iff_of_nonneg (by positivity [G.ready.hs])).mpr fun x => ?_
    change |pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S x -
      (W x).eval H.g (args D p)| ≤ _
    refine (source_error H hn hc hcC hl hupper hspec S x p hp).trans ?_
    have hT := numerical_bound H K hK.le r rfl
    have hT' := pow_le_pow_left₀ (by linarith [H.T_bounds.1]) hT 15
    calc
      _ ≤ (24+pairErrorBound n L a B M)*(C₀*Real.log D.strength^(max r 80))^15*H.g^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by linarith)) (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, ← pow_mul]
        rw [Nat.mul_comm]
        ring

end

end SigmaModel
