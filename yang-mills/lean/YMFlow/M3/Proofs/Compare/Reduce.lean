module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Haar.RL1
public import YMFlow.Lib.Ward.PH1

/-!
# l.compare: the order of the constants (C before `X` and `H`, B:6)

One set of joint data is valid for at most one unit vector `X` (the families of l.kernels determine `X`:
`YMFlow.Lib.Ward.adMat_eq_of_fund`), and `𝒱_R(ϑ)` and `CalVAbsConv` do not depend on the Haar chart (`calV_chart`,
`calVAbsConv_chart`). So a constant chosen for one valid `X` and one chart serves every valid `X` and every chart
(`reduce`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Haar

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {χ : ℝ → ℝ} {J : JointData N}

/-- The conclusion of l.compare for one `X`, one chart `H` and one constant `C`. -/
@[expose] def CmpAt (K : Construction N ε) (Fd : M2.PertFlow K q) (χ : ℝ → ℝ) (J : JointData N) (X : Lie N)
    (H : HaarChart N) (C : ℝ) : Prop :=
  ∀ R : ℝ, 2 ≤ R →
    (∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 1 → J.CalVAbsConv K (Fd.Winf 0) X (Fd.Winf 1) H χ R ϑ) ∧
    |J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 2 - J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 2| ≤
      C * R⁻¹ * (1 + Real.log R) ^ C

private theorem cmpAt_chart {X : Lie N} {C : ℝ} (H H' : HaarChart N) (h : CmpAt K Fd χ J X H C) :
    CmpAt K Fd χ J X H' C := by
  intro R hR
  obtain ⟨h1, h2⟩ := h R hR
  refine ⟨fun ϑ h0 h1' => (calVAbsConv_chart K (Fd.Winf 0) X (Fd.Winf 1) J H H' χ R ϑ).1 (h1 ϑ h0 h1'), ?_⟩
  rwa [← calV_chart K (Fd.Winf 0) X (Fd.Winf 1) J H H' χ R 1 2,
    ← calV_chart K (Fd.Winf 0) X (Fd.Winf 1) J H H' χ R 0 2]

/-- **The constant comes before `X` and `H`.** A constant for each valid `X` and each chart gives one constant for
all of them. -/
theorem reduce (h : ∀ X : Lie N, ‖X‖ = 1 → J.Valid K (Fd.Winf 0) X → ∀ H : HaarChart N, ∃ C : ℝ,
      CmpAt K Fd χ J X H C) :
    ∃ C : ℝ, ∀ X : Lie N, ‖X‖ = 1 → J.Valid K (Fd.Winf 0) X → ∀ H : HaarChart N, CmpAt K Fd χ J X H C := by
  by_cases hex : ∃ X : Lie N, ‖X‖ = 1 ∧ J.Valid K (Fd.Winf 0) X ∧ Nonempty (HaarChart N)
  · obtain ⟨X₀, hX₀, hV₀, ⟨H₀⟩⟩ := hex
    obtain ⟨C, hC⟩ := h X₀ hX₀ hV₀ H₀
    refine ⟨C, fun X _ hV H => ?_⟩
    obtain rfl : X₀ = X := YMFlow.Lib.Ward.adMat_eq_of_fund hV₀.1 hV.1
    exact cmpAt_chart H₀ H hC
  · refine ⟨0, fun X hX hV H => (hex ⟨X, hX, hV, ⟨H⟩⟩).elim⟩

end YMFlow.M3.Proofs.Compare
