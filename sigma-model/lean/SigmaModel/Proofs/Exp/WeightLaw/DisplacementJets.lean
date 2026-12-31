module

public import SigmaModel.Proofs.Exp.TransferBound.BaseMeasure
public import SigmaModel.Proofs.Exp.TransferBound.MovingBudget

/-! # Standardized Gaussian displacement differences with a common chart (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound LiftFlatScore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] in
/-- Moving rotations affect the held coordinates only through a bounded correction to the
identity reference coordinates. -/
theorem transport_correction_jet (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) (x : E)
    (J : ℝ) (hJ : 0 ≤ J)
    (hR : ∀ i, JetAt r (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      x J) (hR₀ : ∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hv : v ∈ transportDomain T S) (i : ι) :
    JetAt r (fun z => transportField T S (R z) v i-v i) x ((2:ℝ)^r*(2*J)) := by
  have he : transportField T S (R x) v = v := by
    rw [show R x = fun _ => LinearIsometryEquiv.refl ℝ (Amb n) from funext hR₀]
    exact transportField_refl T S v hv
  have h₀ : ‖(R x i).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ J := by
    simpa only [norm_iteratedFDeriv_zero] using (hR i).norm_le 0 (Nat.zero_le r)
  have hR' := (hR i).sub (JetAt.const r
    (R x i).symm.toContinuousLinearEquiv.toContinuousLinearMap x)
  have h := hR'.mono (show J+‖(R x i).symm.toContinuousLinearEquiv.toContinuousLinearMap‖
      ≤ 2*J by linarith)
  by_cases hi : i ∈ S
  · have hh := held_centered_jet (T i) (fun z => R z i) (v i) h
    apply hh.congr
    exact Filter.Eventually.of_forall fun z => by
      have hh' := congrFun he i
      simp only [transportField, hi, ite_true] at hh' ⊢
      rw [hh']
  · simp only [transportField,hi,ite_false,sub_self]
    exact (JetAt.const r (0 : Amb n) x).mono (by rw [norm_zero]; positivity)

/-- Uniform standardized coordinate jet bounds and their difference upon changing only the
ambient affine mean. -/
theorem standardizedField_jets (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : E → ι → Amb n)
    (g : ℝ) (hg : 0 < g) (v : ι → Amb n) (x : E)
    (J B t : ℝ) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hR : ∀ i, JetAt r (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      x J) (hR₀ : ∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hm : ∀ i, JetAt r (fun z => m z i) x B)
    (hm' : ∀ i, JetAt r (fun z => m' z i) x B)
    (hmd : ∀ i, JetAt r (fun z => m z i-m' z i) x t)
    (hv : v ∈ transportDomain T S) :
    let L := g⁻¹ * (1+(2:ℝ)^r*(2*J)+(2:ℝ)^r*J*B)
    ∀ i, JetAt r (fun z => standardizedField T S R m g v z i) x (L*(1+‖v‖)) ∧
      JetAt r (fun z => standardizedField T S R m' g v z i) x (L*(1+‖v‖)) ∧
      JetAt r (fun z => standardizedField T S R m g v z i -
        standardizedField T S R m' g v z i) x (g⁻¹*((2:ℝ)^r*J*t)) := by
  intro L i
  have hT := transport_correction_jet r T S R v x J hJ hR hR₀ hv i.1
  have hT' : JetAt r (fun z => transportField T S (R z) v i.1) x
      ((2:ℝ)^r*(2*J)+‖v‖) := by
    have h := (hT.add (JetAt.const r (v i.1) x)).mono
      (add_le_add_right (norm_le_pi_norm v i.1) _)
    apply h.congr
    exact Filter.Eventually.of_forall fun z => by abel
  have hsingle (a : E → ι → Amb n) (ha : ∀ k, JetAt r (fun z => a z k) x B) :
      JetAt r (fun z => standardizedField T S R a g v z i) x (L*(1+‖v‖)) := by
    have hf := end_apply_jet (hR i.1) (ha i.1)
    have h := ambient_coordinate_jet ((hT'.sub hf).smul g⁻¹) i.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hg.le)] at h
    refine h.mono ?_
    dsimp [L]
    have hPos : 0 ≤ (2:ℝ)^r*(2*J)+(2:ℝ)^r*J*B := by positivity
    calc
      _ ≤ g⁻¹ * ((1+(2:ℝ)^r*(2*J)+(2:ℝ)^r*J*B)*(1+‖v‖)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
        nlinarith [mul_nonneg hPos (norm_nonneg v)]
      _ = _ := by ring
  refine ⟨hsingle m hm, hsingle m' hm', ?_⟩
  have h := end_apply_jet (hR i.1) (hmd i.1)
  have hh := ambient_coordinate_jet (h.smul (-g⁻¹)) i.2
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hg.le)] at hh
  apply hh.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [standardizedField, flatten, frameMean, map_sub, neg_smul, smul_sub]
    change ((g⁻¹ • transportField T S (R z) v i.1 - g⁻¹ • (R z i.1).symm (m z i.1)) -
      (g⁻¹ • transportField T S (R z) v i.1 - g⁻¹ • (R z i.1).symm (m' z i.1)) : Amb n).ofLp
        i.2 = _
    apply congrArg (fun w : Amb n => w.ofLp i.2)
    change _ = -(g⁻¹ • (R z i.1).symm (m z i.1)) -
      -(g⁻¹ • (R z i.1).symm (m' z i.1))
    abel

end SigmaModel.WeightLaw
