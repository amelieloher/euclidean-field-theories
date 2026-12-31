module

public import SigmaModel.Proofs.Step.WindowRetained.FiniteEval
public import SigmaModel.Proofs.Step.WindowRetained.FormalBounds
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientJets
public import SigmaModel.Proofs.Step.LowExpansion.ScaleTail

/-! Absolute coefficient bounds at a common pole, including the omitted legs
of any inner origin, LowWindowRetainedBound, L2036–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical LowExpansionAux StepEvaluation WindowTail

/-- The unwindowed and windowed coefficients have the same polynomial calm bound. -/
theorem calm_coefficient_jets (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X₀ : StepData) (K J : ℝ) (s : ℕ),
      1 ≤ K → X₀.IsLarge s J → 9 ≤ s → 1000*K ≤ J → 4*(3:ℝ)^8 ≤ J →
      ExponentCoefficientBounds n X₀ K →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ),
      Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
      ∀ j ≤ 5, ∀ L : Finset (Leg Lattice Lattice),
        let F := (X₀.shortIn n).term j o
        let G := F.inWindow L
        let R := 9*K*(C*X₀.big^9)^12000 * (if j < 2 then X₀.eps^6 else X₀.eps^j)
        Periods.plane.SmoothLe 8 X₀.u' Y
          (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
          (fun V => X₀.eps^j * F.eval (X₀.legs Y V
            ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).noiseField B Z))) R ∧
        Periods.plane.SmoothLe 8 X₀.u' Y
          (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
          (fun V => X₀.eps^j * G.eval (X₀.legs Y V
            ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).noiseField B Z))) R := by
  obtain ⟨C,hC,hjet⟩ := coefficient_smoothLe n
  refine ⟨C,hC,?_⟩
  intro X₀ K J s hK hX hs hJ hJ' hcoef Y o B Z hZ j hj L F G R
  let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
  let φ := fun V : Config Lattice n =>
    X₀.legs Y V ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).noiseField B Z)
  have hX' : X₀.IsLarge 9 J := Tools.isLarge_mono hX hs (by linarith) le_rfl
  have hdeg : LetterDegree 3000 F := exponent_degree _ _ _
  let N := if j < 2 then K*Real.exp (-K⁻¹*X₀.M) else K
  have hnorm : F.NormLe (fun _ => 1) N := by
    by_cases hsmall : j < 2
    · simpa [F,N,FormalInput.term,hsmall] using hcoef.small o (j+2) (by omega)
    · simpa [F,N,FormalInput.term,hsmall] using hcoef.norm o (j+2) (by omega)
  have he := hX.normal.eps_pos
  have hscalar : X₀.eps^j * N ≤ K*(if j < 2 then X₀.eps^6 else X₀.eps^j) := by
    by_cases hsmall : j < 2
    · rw [ite_eq_left hsmall]
      have hh := scaled_coefficient_tail X₀ hX hK hJ (by omega) (j+2)
      have heq : (((j+2:ℕ):ℤ)-2) = (j:ℤ) := by omega
      rw [heq,zpow_natCast] at hh
      exact (show X₀.eps^j * N ≤ X₀.eps^6 by simpa [N,hsmall] using hh).trans
        (le_mul_of_one_le_left (by positivity) hK)
    · simp [N,hsmall,mul_comm]
  have hterm (H : Gram Lattice Lattice) (hd : LetterDegree 3000 H)
      (hN : H.NormLe (fun _ => 1) N) :
      Periods.plane.SmoothLe 8 X₀.u' Y E
        (fun V => X₀.eps^j * H.eval (φ V)) R := by
    have hh := hjet X₀ J hX' hJ' Y B Z K hK hZ H 3000 N hd hN
    apply smoothLe_mono_real (smoothLe_mul_const hh (X₀.eps^j))
    rw [abs_of_nonneg (pow_nonneg he.le _)]
    dsimp [R]
    calc
      _ = 9*(X₀.eps^j*N)*(C*X₀.big^9)^12000 := by ring
      _ ≤ 9*(K*(if j < 2 then X₀.eps^6 else X₀.eps^j))*
        (C*X₀.big^9)^12000 := by gcongr
      _ = _ := by ring
  exact ⟨hterm F hdeg hnorm,hterm G (degree_inWindow hdeg L) (norm_inWindow hnorm L)⟩

end SigmaModel.WindowRetained
