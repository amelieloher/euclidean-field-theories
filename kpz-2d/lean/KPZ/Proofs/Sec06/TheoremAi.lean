module

public import KPZ.Statements.Sec06.Measurements
public import KPZ.Statements.Sec06.TheoremAi
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.Sec06.Step
import KPZ.Proofs.Sec06.TheoremAi.WeakRadius

/-!
Theorem A(i), deduced from the disk problem and the step proposition.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The paper's deduction of Theorem A(i) (Section 6.7) from Proposition 5.4,
Proposition 6.13 and Proposition 6.14, with the interval form of Remark 6.15. -/
public theorem theoremAi_of (h : WeakRadiusMeasurements.Stmt) : TheoremAi.Stmt := by
  intro η a ha
  obtain ⟨uw, θ, Cw, c₀, c₁, huw, hθ, hCw, hw⟩ := h η
  obtain ⟨us, Cs, hus, hCs, hs⟩ :=
    sumInverseCouplingStepErrorsAtRadii sumInverseCouplingStepErrors ha hθ hCw (c₀ := c₀) (c₁ := c₁)
  refine ⟨min uw us, θ, max Cw Cs, lt_min huw hus, hθ, hCw.trans (le_max_left _ _), ?_⟩
  intro uStar hu hu₀
  obtain ⟨v₀, hv₀, hd⟩ := weakRadiusDomainOfDisk diskProblem η uStar hu
  refine ⟨v₀, hv₀, ?_⟩
  intro Ω _ P _ v ε L hv hv' hε hεL
  obtain ⟨hExit, hdomain⟩ := hd v hv hv' ε hε
  refine ⟨hExit, ?_, ?_⟩
  · intro R hεR hR μ hμ ξ hξ
    obtain ⟨hl, hlt, _⟩ := periodAtRadius hε hεR (le_min_iff.mp hR).2
    obtain ⟨hW, _⟩ := hdomain R hεR (le_min_iff.mp hR).1
    have hw' : WeakCoupling η uw (ε/R) v :=
      {hW with coupling_le := hW.coupling_le.trans (hu₀.trans (min_le_left _ _))}
    obtain ⟨hg, hN, hV, _⟩ := hw Ω P _ ξ hξ hl hlt (ε/R) v hw' μ hμ
    exact ⟨hg, hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW.coupling_pos.le),
      hV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  intro i j hij R hR μ hμ ξ hξ g
  let u := fun k => referenceCoupling η (ε / R k) v
  have hεR (k : ℕ) : ε ≤ R k := by
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ ha.le)
  have hdom (k : ℕ) (hk : k ≤ j) :
      ε ≤ R k ∧ R k ≤ min (exitRadius η v uStar ε) L :=
    ⟨hεR k, (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hk) hε.le).trans hR⟩
  have huj : u j ≤ us :=
    (hdomain _ (hεR j) (le_min_iff.mp hR).1).1.coupling_le.trans (hu₀.trans (min_le_right _ _))
  have hg (k : ℕ) (hk : k ∈ Finset.Icc i j) :
      0 < u k ∧ 0 < g k ∧ (u k)⁻¹ = (cutoffCoupling η v)⁻¹ -
        k * Real.log a / (2 * Real.pi) ∧
      |(2 * Real.pi * g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k| ≤
        Cw * (u k ^ 2 + (ε / R k) ^ θ + (R k / L) ^ θ) := by
    obtain ⟨hεk, hkR⟩ := hdom k (Finset.mem_Icc.mp hk).2
    obtain ⟨hl, hlt, hreal⟩ := periodAtRadius hε hεk (le_min_iff.mp hkR).2
    obtain ⟨hW, hinv⟩ := hdomain _ hεk (le_min_iff.mp hkR).1
    have hw' : WeakCoupling η uw (ε/R k) v :=
      {hW with coupling_le := hW.coupling_le.trans (hu₀.trans (min_le_left _ _))}
    obtain ⟨hpos, _, _, herr⟩ := hw Ω P _ (ξ k) (hξ k hk) hl hlt _ v hw' (μ k) (hμ k hk)
    refine ⟨hW.coupling_pos, hpos, inverseReferenceAtGeometricRadius hε hinv, ?_⟩
    rw [hreal, periodRatioRpow (hε.trans_le hεk) (hε.trans_le hεL)] at herr
    exact herr
  have hsum := hs ε L (cutoffCoupling η v)⁻¹ hε hεL g u i j hij huj (le_min_iff.mp hR).2 hg
  have hbr : 0 ≤ g j + (ε / R i) ^ θ + (R j / L) ^ θ := by
    have hj : 0 < g j := (hg j (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩)).2.1
    have hi := hε.trans_le (hεR i)
    have hJ := hε.trans_le (hεR j)
    have hL := hε.trans_le hεL
    positivity
  exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hbr)

end KPZ
