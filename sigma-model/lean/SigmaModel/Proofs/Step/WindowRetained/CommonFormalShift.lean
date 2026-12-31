module

public import SigmaModel.Proofs.Step.WindowRetained.CommonValues
public import SigmaModel.Proofs.Step.WindowRetained.FormalShift
public import SigmaModel.Proofs.Step.WindowRetained.FiniteEval
public import SigmaModel.Proofs.Step.LowExpansion.ScaleTail
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientJets

/-! Removing the two negative-order numerator coefficients gives the finite
retained exponent expansion, LowWindowRetainedBound, L2036–L2038. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux StepEvaluation

variable {n : ℕ} {X₀ : StepData} (Y : Lattice) (B : Finset Lattice)
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (o : Lattice)

@[expose] noncomputable def fullFormalValue (N : ℕ) (V : Config Lattice n) : ℝ :=
  ∑ j ∈ Finset.range N, X₀.eps^j *
    ((X₀.shortIn n).term j o).eval (readLegs X₀ Y V (B := B) Z)

theorem common_formal_shift (N : ℕ) (V : Config Lattice n) (hg : X₀.eps ≠ 0) :
    commonFormalValue Y B Z o (N+2) V =
      commonFormalValue Y B Z o 2 V + fullFormalValue Y B Z o N V := by
  rw [commonFormalValue,formal_shift _ _ _ _ hg N]
  unfold commonFormalValue fullFormalValue
  simp [Finset.sum_range_succ]

/-- The two omitted numerator coefficients are exponentially small for the short
kernels, even after dividing by the two powers of the noise scale. -/
theorem common_formal_head (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K J : ℝ) (s : ℕ), 1 ≤ K → X₀.IsLarge s J →
      9 ≤ s → 1000*K ≤ J → 4*(3:ℝ)^8 ≤ J → ExponentCoefficientBounds n X₀ K →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ),
      Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (commonFormalValue Y B Z o 2) (18 * (C*X₀.big^9)^12000 * X₀.eps^6) := by
  obtain ⟨C,hC,hjet⟩ := coefficient_smoothLe n
  refine ⟨C,hC,?_⟩
  intro X₀ K J s hK hX hs hJ hJ' hcoef Y o B Z hZ
  have hX' : X₀.IsLarge 9 J := Tools.isLarge_mono hX hs (by linarith) le_rfl
  let N := 9*(C*X₀.big^9)^12000*X₀.eps^6
  let f := fun (j : ℕ) V => X₀.eps^((j:ℤ)-2) *
    (PowerSeries.coeff j ((X₀.shortIn n).exponentAt o)).eval (readLegs X₀ Y V (B := B) Z)
  have hterm (j : ℕ) (hj : j ∈ Finset.range 2) :
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (f j) N := by
    have hh := hjet X₀ J hX' hJ' Y B Z K hK hZ
      (PowerSeries.coeff j ((X₀.shortIn n).exponentAt o)) 3000
      (K*Real.exp (-K⁻¹*X₀.M)) (exponent_degree _ _ _)
      (hcoef.small o j (by have := Finset.mem_range.mp hj; omega))
    apply smoothLe_mono_real (smoothLe_mul_const hh (X₀.eps^((j:ℤ)-2)))
    rw [abs_of_nonneg (zpow_nonneg hX.normal.eps_pos.le _)]
    have hb := scaled_coefficient_tail X₀ hX hK hJ (by omega) j
    dsimp [N]
    calc
      _ = 9*(X₀.eps^((j:ℤ)-2)*(K*Real.exp (-K⁻¹*X₀.M)))*(C*X₀.big^9)^12000 := by ring
      _ ≤ 9*X₀.eps^6*(C*X₀.big^9)^12000 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)
      _ = _ := by ring
  have h := smoothLe_sum_real (Finset.range 2) f (fun _ => N) hterm
  apply smoothLe_mono_real h
  simp [N]
  ring_nf
  rfl

end SigmaModel.WindowRetained.CommonRead
