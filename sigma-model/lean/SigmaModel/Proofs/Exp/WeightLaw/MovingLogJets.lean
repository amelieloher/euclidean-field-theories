module

public import SigmaModel.Proofs.Exp.WeightLaw.AugmentedJets
public import SigmaModel.Proofs.Exp.WeightLaw.DisplacementJets
public import SigmaModel.Proofs.Exp.WeightLaw.SpectralPointJets
public import SigmaModel.Proofs.Exp.WeightLaw.LogJetBudget
public import SigmaModel.Proofs.Exp.WeightLaw.GaussianTail

/-! # Uniform moving-chart log density comparison (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound Matrix Bg
open scoped Matrix
local notation "PointJet" => LiftFlatScore.JetAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- At a common reference point, uniform bounds on the rotations, affine means and
covariances give uniform Gaussian tails and polynomial logarithmic jet differences. -/
theorem moving_log_jets (r : ℕ) (γ B J M g₀ g₁ : ℝ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧ ∀ (T : ι → Sph n) (S : Finset ι)
      (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : E → ι → Amb n)
      (g : ℝ) (C C' : Matrix ι ι ℝ) (x : E) (t : ℝ),
      g₀ ≤ g → g ≤ g₁ → 0 ≤ t →
      (C-γ • 1).PosSemidef → (C'-γ • 1).PosSemidef →
      (∀ i j, |C i j| ≤ B) → (∀ i j, |C' i j| ≤ B) →
      (∀ i j, |C i j-C' i j| ≤ t) →
      (∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n)) →
      (∀ i, PointJet r
        (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x J) →
      (∀ i, PointJet r (fun z => m z i) x M) →
      (∀ i, PointJet r (fun z => m' z i) x M) →
      (∀ i, PointJet r (fun z => m z i-m' z i) x t) →
      ∀ v ∈ transportDomain T S,
        let f := fun z => movingExponent T S (R z) (m z) g C v + chartLogWeight T S R v z
        let f' := fun z => movingExponent T S (R z) (m' z) g C' v + chartLogWeight T S R v z
        ContDiffAt ℝ r f x ∧ ContDiffAt ℝ r f' x ∧
        f x ≤ K-a*‖v‖^2 ∧ f' x ≤ K-a*‖v‖^2 ∧
        jetNorm r (fun z => f z-f x) x ≤ K*(1+‖v‖^2) ∧
        jetNorm r (fun z => f' z-f' x) x ≤ K*(1+‖v‖^2) ∧
        jetNorm r (fun z => f z-f' z) x ≤ K*t*(1+‖v‖^2) := by
  let d := (Fintype.card (AmbientIndex ι n) : ℝ)
  let A := (2 ^ (6*r)*J^2+2)*B*(1+d)^4
  let D := 2*((2 ^ (6*r)*J^2+2)*(1+d)^4)
  have hA : 1 ≤ A := by
    dsimp [A,d]
    have h₁ : 1 ≤ (1+(Fintype.card (AmbientIndex ι n) : ℝ))^4 :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h₂ : 1 ≤ (2:ℝ)^(6*r)*J^2+2 := by
      linarith [show 0 ≤ (2:ℝ)^(6*r)*J^2 by positivity]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ hB) h₁
  have hD : 0 ≤ D := by dsimp [D,d]; positivity
  obtain ⟨H,hH,hSpectral⟩ := spectral_entry_jets (ι := AmbientIndex ι n) r γ A hγ
    (zero_le_one.trans hA)
  let H' := H*(1+D)
  let U := g₀⁻¹*(1+(2:ℝ)^r*(2*J)+(2:ℝ)^r*J*M)
  obtain ⟨L,hL,hChart⟩ := heldLogJacobian_jet n r J hJ
  let Q := (Fintype.card ι : ℝ)*L
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hH' : 0 ≤ H' := by dsimp [H']; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨K₀,hK₀,hLog⟩ := log_jet_budget (E := E) (ι := AmbientIndex ι n) r H' U Q
    hH' hU hQ
  let V := (A*(1+d))⁻¹
  let a := V*g₁⁻¹^2/4
  let K₁ := H/2+max M Q+(V*g₀⁻¹^2/2)*(max M Q)^2
  let K := max K₀ K₁
  have hV : 0 < V := by dsimp [V,d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨K,a,hK₀.trans_le (le_max_left _ _),ha,?_⟩
  intro T S R m m' g C C' x t hg0 hg1 ht hC hC' hB1 hB2 hDiff hR₀ hR hm hm' hmd v hv f f'
  let G := fun z => extendedCov T (R z) C
  let G' := fun z => extendedCov T (R z) C'
  let w := standardizedField T S R m g v
  let w' := standardizedField T S R m' g v
  have hG (i j : AmbientIndex ι n) : PointJet r (fun z => G z i j) x A :=
    augmentedCovariance_jet r T
      (fun z k => (R z k).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      C x J B hJ hB hB1 hR i j
  have hG' (i j : AmbientIndex ι n) : PointJet r (fun z => G' z i j) x A :=
    augmentedCovariance_jet r T
      (fun z k => (R z k).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      C' x J B hJ hB hB2 hR i j
  have hd := augmentedCovariance_difference r T R C C' x J t hJ ht hDiff hR
  obtain ⟨hi,hl,hl',hld⟩ := hSpectral G G' x (D*t) (mul_nonneg hD ht)
    (extendedCov_lower T (R x) C γ hγ₁ hC) (extendedCov_lower T (R x) C' γ hγ₁ hC')
    hG hG' hd
  have hg := hg₀.trans_le hg0
  have hinvg : g⁻¹ ≤ g₀⁻¹ := inv_anti₀ hg₀ hg0
  have hu : g⁻¹*(1+(2:ℝ)^r*(2*J)+(2:ℝ)^r*J*M) ≤ U :=
    mul_le_mul_of_nonneg_right hinvg (by positivity)
  have hu' : g⁻¹*((2:ℝ)^r*J*t) ≤ U*t := by
    dsimp [U]
    have h := mul_le_mul_of_nonneg_right hinvg (show 0 ≤ (2:ℝ)^r*J*t by positivity)
    nlinarith [mul_nonneg (mul_nonneg (inv_nonneg.mpr hg₀.le) ht)
      (show 0 ≤ 1+(2:ℝ)^r*J+(2:ℝ)^r*J*M by positivity)]
  have hw := standardizedField_jets r T S R m m' g hg v x J M t hJ hM hR hR₀ hm hm' hmd hv
  have hq : PointJet r (chartLogWeight T S R v) x Q :=
    (hChart T S R x v hR₀ (fun i hi => (hv i hi).le.trans (by norm_num)) hR).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) hL.le)
  have hHH : H ≤ H' := by dsimp [H']; nlinarith [mul_nonneg hH.le hD]
  have hHH' : H*(D*t) ≤ H'*t := by dsimp [H']; nlinarith [mul_nonneg hH.le ht]
  obtain ⟨hf,hf',hJf,hJf',hJd⟩ := hLog G G' w w' (chartLogWeight T S R v) x ‖v‖ t
    (norm_nonneg _) ht (hl.mono hHH) (hl'.mono hHH) (hld.mono hHH')
    (fun i j => (hi i j).1.mono hHH) (fun i j => (hi i j).2.1.mono hHH)
    (fun i j => (hi i j).2.2.mono hHH')
    (fun i => (hw i).1.mono (mul_le_mul_of_nonneg_right hu (by positivity)))
    (fun i => (hw i).2.1.mono (mul_le_mul_of_nonneg_right hu (by positivity)))
    (fun i => (hw i).2.2.mono hu') hq
  have htail (C : Matrix ι ι ℝ) (m : E → ι → Amb n)
      (hP : (C-γ • 1).PosSemidef)
      (hG : ∀ i j : AmbientIndex ι n, PointJet r
        (fun z => extendedCov T (R z) C i j) x A)
      (hl : PointJet r (fun z => Real.log (extendedCov T (R z) C).det) x H)
      (hm : ∀ i, PointJet r (fun z => m z i) x M) :
      movingExponent T S (R x) (m x) g C v + chartLogWeight T S R v x ≤ K-a*‖v‖^2 := by
    have hval : ‖m x‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr fun i => by
      simpa only [norm_iteratedFDeriv_zero] using (hm i).norm_le 0 (Nat.zero_le r)
    have hbnd := moving_log_tail_reference T S R m C x v g g₀ g₁ A H M Q hg₀ hg0 hg1 hA hM
      (extendedCov_posDef T (R x) C γ hγ hγ₁ hP) hR₀ hv
      (fun i j => by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        using (hG i j).norm_le 0 (Nat.zero_le r)) hval
      (by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        using hl.norm_le 0 (Nat.zero_le r))
      (by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        using hq.norm_le 0 (Nat.zero_le r))
    exact hbnd.trans (sub_le_sub_right (le_max_right K₀ K₁) _)
  exact ⟨hf,hf',htail C m hC hG hl hm,htail C' m' hC' hG' hl' hm',
    hJf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hJf'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hJd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
      (by positivity))⟩

end SigmaModel.WeightLaw



