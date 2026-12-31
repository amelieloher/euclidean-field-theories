module

public import KPZ.Statements.Sec07.TheoremB
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.Sec06.Step
import KPZ.Proofs.Sec06.TheoremAi.WeakRadius

/-!
Theorem B.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The paper's deduction of Theorem B (the proof of Theorem B). The upper bound
on v can be further decreased to the one supplied by Theorem A at the common u⋆. -/
public theorem theoremB_of (h1 : DirectionalSkewLeadingCoefficient.Stmt)
    (h2 : WeakDirectionalMeasurements.Stmt) : TheoremB.Stmt := by
  intro η ψ
  obtain ⟨τ, c, C, s, hτ, hτ₁, hc, hcC, hskew, _⟩ := h1 η ψ
  have hτ' := hskew τ ⟨hτ, le_rfl⟩
  refine ⟨τ, c, C, (fun d l => s d l τ), hτ, hτ₁, hc, hcC, hτ', ?_⟩
  intro a uA θA CA ha huA hθA hCA
  obtain ⟨um, θm, Cm, c₀, c₁, hum, hθm, hCm, hm⟩ :=
    h2 η ψ τ c C (fun d l => s d l τ) hτ hτ₁ hc hcC hτ'
  obtain ⟨us, Cs, hus, hCs, hs⟩ :=
    sumInverseCouplingStepErrorsAtRadii sumInverseCouplingStepErrors ha hθm hCm (c₀ := c₀) (c₁ := c₁)
  let C₀ := max CA (max Cm Cs)
  have hCm₀ : Cm ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCs₀ : Cs ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min uA (min um us), min θA θm, C₀, lt_min huA (lt_min hum hus),
    min_le_left _ _, lt_min hθA hθm, min_le_left _ _, le_max_left _ _, ?_⟩
  intro uStar hu hu₀
  have hum' : uStar ≤ um := hu₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨v₀, hv₀, hd⟩ := weakRadiusDomainOfDisk diskProblem η uStar hu
  refine ⟨v₀, hv₀, ?_⟩
  intro Ω _ P _ v ε L hv hv' hε hεL
  obtain ⟨_, hdomain⟩ := hd v hv hv' ε hε
  refine ⟨?_, ?_⟩
  · intro R hεR hR μ hμ ξ hξ
    obtain ⟨hl, hlt, _⟩ := periodAtRadius hε hεR (le_min_iff.mp hR).2
    obtain ⟨hW, _⟩ := hdomain _ hεR (le_min_iff.mp hR).1
    have hWm : WeakCoupling η um (ε/R) v :=
      {hW with coupling_le := hW.coupling_le.trans hum'}
    obtain ⟨_, hN, hp⟩ := hm Ω P _ ξ hξ hl hlt _ v hWm μ hμ
    refine ⟨hN, fun N hN' => ?_⟩
    obtain ⟨hpos, hQ, hNL, _⟩ := hp N hN'
    exact ⟨hpos, hQ.trans (mul_le_mul_of_nonneg_right hCm₀ (sq_nonneg _)),
      hNL.trans (mul_le_mul_of_nonneg_right hCm₀ hW.coupling_pos.le)⟩
  · intro i j hij R hR μ hμ ξ hξ N hN g
    let u := fun k => referenceCoupling η (ε / R k) v
    have hεR (k : ℕ) : ε ≤ R k := le_mul_of_one_le_right hε.le (one_le_pow₀ ha.le)
    have hdom (k : ℕ) (hk : k ≤ j) :
        ε ≤ R k ∧ R k ≤ min (exitRadius η v uStar ε) L :=
      ⟨hεR k, (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hk) hε.le).trans hR⟩
    have huj : u j ≤ us := (hdomain _ (hεR j) (le_min_iff.mp hR).1).1.coupling_le.trans
      (hu₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hg (k : ℕ) (hk : k ∈ Finset.Icc i j) :
        0 < u k ∧ 0 < g k ∧ (u k)⁻¹ = (cutoffCoupling η v)⁻¹ -
          k * Real.log a / (2 * Real.pi) ∧
        |(2 * Real.pi * g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k| ≤
          Cm * (u k ^ 2 + (ε / R k) ^ θm + (R k / L) ^ θm) := by
      obtain ⟨hεk, hkR⟩ := hdom k (Finset.mem_Icc.mp hk).2
      obtain ⟨hl, hlt, hreal⟩ := periodAtRadius hε hεk (le_min_iff.mp hkR).2
      obtain ⟨hW, hinv⟩ := hdomain _ hεk (le_min_iff.mp hkR).1
      have hWm : WeakCoupling η um (ε/R k) v :=
        {hW with coupling_le := hW.coupling_le.trans hum'}
      have hrate := (hm Ω P _ (ξ k) (hξ k hk) hl hlt _ v hWm (μ k) (hμ k hk)).2.2
      obtain ⟨hpos, _, _, herr⟩ := hrate (N k) (hN k hk)
      refine ⟨hW.coupling_pos, hpos, inverseReferenceAtGeometricRadius hε hinv, ?_⟩
      rw [hreal, periodRatioRpow (hε.trans_le hεk) (hε.trans_le hεL)] at herr
      exact herr
    have hsum := hs ε L (cutoffCoupling η v)⁻¹ hε hεL g u i j hij huj (le_min_iff.mp hR).2 hg
    have hgpos : 0 < g j := (hg j (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩)).2.1
    have hi := hε.trans_le (hεR i)
    have hJ := hε.trans_le (hεR j)
    have hL := hε.trans_le hεL
    have hbr : 0 ≤ g j + (ε / R i) ^ θm + (R j / L) ^ θm := by positivity
    apply hsum.trans ((mul_le_mul_of_nonneg_right hCs₀ hbr).trans _)
    apply mul_le_mul_of_nonneg_left _ (hCs.le.trans hCs₀)
    have hb₁ := Real.rpow_le_rpow_of_exponent_ge (div_pos hε hi)
      ((div_le_one hi).mpr (hεR i)) (min_le_right θA θm)
    have hb₂ := Real.rpow_le_rpow_of_exponent_ge (div_pos hJ hL)
      ((div_le_one hL).mpr (le_min_iff.mp hR).2) (min_le_right θA θm)
    exact add_le_add (add_le_add_right hb₁ (g j)) hb₂

end KPZ
