module

public import SigmaModel.Proofs.Step.WindowRetained.FullEnvelope
public import SigmaModel.Proofs.Step.WindowRetained.RegionalVolume
public import SigmaModel.Proofs.Step.WindowRetained.PlaneGaussianInputs
public import SigmaModel.Proofs.Step.WindowRetained.IntegratedCovariance

/-! Gaussian moments and exceptional tails of the common polynomial scale,
LowWindowRetainedBound, L2028–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory

@[expose] def noiseVolumeConstant (n : ℕ) (K : ℝ) :=
  1+(n:ℝ)*1125*(20*K+1)^2

@[expose] def calmConstant (n : ℕ) (K : ℝ) := 8*((n:ℝ)+1)*K

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "B" => paddedRegion (X) Y
local notation "μ" => StepOn.noise X n B ∅
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)

@[expose] noncomputable def regionalScale (U _K : ℝ) (z : Ω) :=
  U*X₀.big^64*X₀.b*(1+‖z‖)

/-- The full moments and the exceptional-event integral of the common scale. -/
structure RegionalNoiseBounds (U K M N : ℝ) : Prop where
  mean_int : Integrable (fun z => regionalScale (n := n) X₀ Y U K z^600000) μ
  pair_int : Integrable (fun z => (regionalScale (n := n) X₀ Y U K z^600000)^2) μ
  mean : (∫ z, regionalScale (n := n) X₀ Y U K z^600000 ∂μ) ≤
    M*X₀.big^40800000*X₀.b^600000
  pair : (∫ z, (regionalScale (n := n) X₀ Y U K z^600000)^2 ∂μ) ≤
    N*X₀.big^81600000*X₀.b^1200000
  exceptional : ExceptionalJetBudget X B (calmConstant n K)
    (fun z => regionalScale (n := n) X₀ Y U K z^1200010)

theorem noise_volume_one (n : ℕ) (K : ℝ) : 1 ≤ noiseVolumeConstant n K := by
  unfold noiseVolumeConstant
  exact le_add_of_nonneg_right (by positivity)

theorem regional_scale_power (U K : ℝ) (q : ℕ) (z : Ω) :
    regionalScale X₀ Y U K z^q = U^q*X₀.big^(64*q)*X₀.b^q*(1+‖z‖)^q := by
  unfold regionalScale
  simp only [mul_pow,pow_mul]

structure RegionalNoiseInput (K : ℝ) : Prop where
  psd : (Matrix.kronecker ((X).matC B ∅) (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
  diag : ∀ i : (X).free B ∅ × Fin n,
    Matrix.kronecker ((X).matC B ∅) (1 : Matrix (Fin n) (Fin n) ℝ) i i ≤ K
  card : 1+(Fintype.card ((X).free B ∅ × Fin n):ℝ) ≤ noiseVolumeConstant n K*X₀.big^4

theorem regional_noise_input {K J₀ : ℝ} {s : ℕ} (hK : 1 ≤ K) (hJ : 1 ≤ J₀)
    (hX : X₀.IsLarge s J₀) (hb : RetainedBasic n X₀ K) (hG : PlaneGaussianInputs n X₀ K) :
    RegionalNoiseInput (n := n) X₀ Y K := by
  refine ⟨(hG.psd B).kronecker Matrix.PosSemidef.one,?_,
    regional_noise_card X₀ hK hJ hX hb Y⟩
  intro i
  change (X).covK B ∅ i.1 i.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 i.2 ≤ K
  rw [Matrix.one_apply_eq,mul_one]
  exact (le_abs_self _).trans (hG.entry B _ _)

end SigmaModel.WindowRetained
