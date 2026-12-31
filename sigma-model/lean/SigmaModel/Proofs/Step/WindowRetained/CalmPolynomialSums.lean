module

public import SigmaModel.Proofs.Step.WindowRetained.CalmFormalJets
public import SigmaModel.Proofs.Step.WindowRetained.CommonValues
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! Summation of the leading and fourth-order coefficient jets at a common pole,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux

theorem calm_polynomial_sums (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K J : ℝ) (s : ℕ), 1 ≤ K → X₀.IsLarge s J →
      9 ≤ s → 1000*K ≤ J → 4*(3:ℝ)^8 ≤ J → ExponentCoefficientBounds n X₀ K →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ),
      Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
      ∀ L : Finset (Leg Lattice Lattice),
      let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
      let A := 9*K*(C*X₀.big^9)^12000
      Periods.plane.SmoothLe 8 X₀.u' Y E (windowFormalValue Y B Z o L 4) (4*A*X₀.eps^2) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E
        (fun V => windowFormalValue Y B Z o L 6 V-windowFormalValue Y B Z o L 4 V)
        (2*A*X₀.eps^4) := by
  obtain ⟨C,hC,h⟩ := calm_coefficient_jets n
  refine ⟨C,hC,?_⟩
  intro X₀ K J s hK hX hs hJ hJ' hcoef Y o B Z hZ L E A
  have he := hX.normal.eps_pos
  have he₁ := (eps_properties X₀ hX.normal.strength).2.1
  let f (j : ℕ) (V : Config Lattice n) :=
    X₀.eps^j * (((X₀.shortIn n).term j o).inWindow L).eval (readLegs X₀ Y V (B := B) Z)
  have hh (j : ℕ) (hj : j < 4) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (f j) (A*X₀.eps^2) := by
    apply smoothLe_mono_real (h X₀ K J s hK hX hs hJ hJ' hcoef Y o B Z hZ
      j (by omega) L).2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs
    · exact pow_le_pow_of_le_one he.le he₁ (by decide)
    · exact pow_le_pow_of_le_one he.le he₁ (by omega)
  have h₄ := smoothLe_sum_real (Finset.range 4) f (fun _ => A*X₀.eps^2)
    (fun j hj => hh j (Finset.mem_range.mp hj))
  have h₅ (j : ℕ) (h₄ : 4 ≤ j) (h₅ : j ≤ 5) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (f j) (A*X₀.eps^4) := by
    apply smoothLe_mono_real (h X₀ K J s hK hX hs hJ hJ' hcoef Y o B Z hZ j h₅ L).2
    rw [ite_eq_right (by omega : ¬ j < 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he₁ h₄) (by positivity)
  have h₆ := (h₅ 4 le_rfl (by decide)).add (h₅ 5 (by decide) le_rfl)
  constructor
  · apply smoothLe_mono_real h₄
    simp [A]
    ring_nf
    rfl
  · have hf : (fun V => windowFormalValue Y B Z o L 6 V-windowFormalValue Y B Z o L 4 V) =
        f 4 + f 5 := by
      funext V
      simp only [windowFormalValue,show (6:ℕ)=5+1 by decide,Finset.sum_range_succ,
        show (5:ℕ)=4+1 by decide,Pi.add_apply,f]
      ring
    rw [hf]
    apply smoothLe_mono_real h₆
    ring_nf
    rfl

end SigmaModel.WindowRetained.CommonRead

