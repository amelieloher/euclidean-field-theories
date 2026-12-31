module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalWickData
public import SigmaModel.Proofs.Step.WindowRetained.CommonValues
public import SigmaModel.Proofs.Step.WindowRetained.WickSum
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceLinear
public import SigmaModel.Proofs.Step.WindowRetained.TestedIntegrands

/-! Weighted window coefficients and their finite covariance sums,
LowWindowRetainedBound, L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory CommonRead LowExpansionAux

variable {n : ℕ} (X₀ : StepData) (Y : Lattice) (B W : Finset Lattice)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "μ" => StepOn.noise X n B ∅
local notation "I" => X₀.shortIn n
local notation "J" => StepOn.windowLegs X W
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)

@[expose] noncomputable def weightedCoefficient (o : Lattice) (j : ℕ)
    (V : Config Lattice n) (z : Ω) : ℝ :=
  X₀.eps^j * (((I).term j o).inWindow J).eval (X₀.legs Y V ((X).noiseField B z))

theorem window_value_sum (o : Lattice) (j : ℕ) (V : Config Lattice n) (z : Ω) :
    windowFormalValue Y B z o J j V = ∑ i ∈ range j, weightedCoefficient X₀ Y B W o i V z :=
  rfl

/-- Integrability of all retained coefficient pairs at a common external configuration. -/
structure WindowIntegrability : Prop where
  coefficient : ∀ V o j, j ≤ 5 → Integrable (weightedCoefficient X₀ Y B W o j V) μ
  product : ∀ V o p j k, j ≤ 5 → k ≤ 5 → Integrable
    (fun z => weightedCoefficient X₀ Y B W o j V z * weightedCoefficient X₀ Y B W p k V z) μ

theorem weighted_integrability (hP : FormalWindowPolynomial.Stmt)
    (hsub : (X).free W ∅ ⊆ (X).free B ∅)
    (hcomplete : ∀ x ∈ (X).free W ∅, planeBall x (3*(X).range+3) ⊆ (X).free B ∅)
    (hPSD : ((X).matC B ∅).PosSemidef) (hW : RegionalWickData n X₀) :
    WindowIntegrability (n := n) X₀ Y B W := by
  constructor
  · intro V o j hj
    exact ((gaussian_window_coefficients X₀ hP W B Y V hsub hcomplete hPSD
      (hW B).1 (hW B).2).1 o j hj).const_mul _
  · intro V o p j k hj hk
    have H := ((gaussian_window_coefficients X₀ hP W B Y V hsub hcomplete hPSD
      (hW B).1 (hW B).2).2.1 o p j k hj hk).const_mul (X₀.eps^j*X₀.eps^k)
    convert H using 1
    funext z
    unfold weightedCoefficient
    ring

theorem weighted_coefficient_tested (h : WindowIntegrability (n := n) X₀ Y B W)
    (o : Lattice) (j : ℕ) (hj : j ≤ 5) :
    TestedIntegrand X B P (weightedCoefficient X₀ Y B W o j) := by
  refine ⟨?_,fun V _ => h.coefficient V o j hj⟩
  intro z V U he
  unfold weightedCoefficient
  exact congrArg (fun t : ℝ => X₀.eps^j*t)
    (noisy_depends X₀ Y ((X).noiseField B z) (((I).term j o).inWindow J) he)

theorem window_value_tested (h : WindowIntegrability (n := n) X₀ Y B W)
    (o : Lattice) (j : ℕ) (hj : j ≤ 6) :
    TestedIntegrand X B P (fun V z => windowFormalValue Y B z o J j V) := by
  refine ⟨fun z => window_value_depends X₀ Y o B z J j,?_⟩
  intro V _
  simp_rw [window_value_sum]
  exact integrable_finsetSum _ fun i hi => h.coefficient V o i (by
    have := mem_range.mp hi
    omega)

theorem window_value_product (h : WindowIntegrability (n := n) X₀ Y B W)
    (V : Config Lattice n) (o p : Lattice) (j k : ℕ) (hj : j ≤ 6) (hk : k ≤ 6) :
    Integrable (fun z => windowFormalValue Y B z o J j V *
      windowFormalValue Y B z p J k V) μ := by
  simp_rw [window_value_sum,sum_mul,mul_sum]
  exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun l hl =>
    h.product V o p i l (by have := mem_range.mp hi; omega) (by have := mem_range.mp hl; omega)

end SigmaModel.WindowRetained
