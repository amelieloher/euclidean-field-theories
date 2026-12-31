module

public import YMFlow.M2.Proofs.XiCov.Cov
public import YMFlow.M2.Proofs.XiCov.Num

/-!
# t.xi.cov, helper: the assembly of Steps 1 and 2

`Step2Facts K R` collects the conclusions of Step 2 (05:241-249) at a level `M` of a flow whose torus is
large (`2R < L/ℓ_M`): (e.condcov) and the function `H` of `F̄_0`, `F̄_R`. `assemble` composes them with
Step 1 (`step1`) and the numerics into the statement; Step 2 itself is proved from l.realise, Joint and
Hinv (the main file).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.XiCov

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The conclusions of Step 2 at the level `M` of a flow with `2R < L/ℓ_M`. -/
@[expose] def Step2Facts (K : Construction N ε) (R : ℕ) : Prop :=
  ∀ (M : ℕ) (F : Flow K) (hM : F.Def M), 2 * R < (F.side M : ℕ) →
    ProbabilityTheory.covariance (CondExp.Fbar F M hM 0) (CondExp.Fbar F M hM R)
        (wilsonLaw (F.side 0) (F.βs 0)) = covM F M hM (plaqFn 0) (plaqFn R) ∧
      ProbabilityTheory.variance (CondExp.Fbar F M hM 0) (wilsonLaw (F.side 0) (F.βs 0)) ≤
        covM F M hM (plaqFn 0) (plaqFn 0) ∧
      ∃ H : (↥(CondExp.Y0 (M2.xiHeight K R M)) → SU N) → ℝ, Measurable H ∧
        (∀ u, 0 ≤ H u ∧ H u ≤ 2) ∧ InfVol.GaugeInvY (CondExp.Y0 (M2.xiHeight K R M)) H ∧
        (∀ U, CondExp.Fbar F M hM 0 U =
          H (InfVol.restr (CondExp.Y0 (M2.xiHeight K R M)) (periodic (F.side 0) U))) ∧
        ∀ U, CondExp.Fbar F M hM R U =
          H (InfVol.restr (CondExp.Y0 (M2.xiHeight K R M))
            (translate (Pi.single 3 (4 * (M2.xiHeight K R M : ℤ))) (periodic (F.side 0) U)))

/-- **The assembly**: Step 1, the choice of `R` and `L₃ = ℓ_M(2R+1)`, and Step 2 for every `R` with
`4 ∣ R` and `6R₀ + 24 ≤ R`. -/
theorem assemble {K : Construction N ε} (hCE : M2.CovExp.Stmt N ε K) (hMC : M2.MaxwellCone.Stmt N ε K)
    (hH : ∀ m k, ((Kseq K.params m).transInv k).IsHermitian)
    (h2 : ∀ R : ℕ, 4 ∣ R → 6 * K.R₀ + 24 ≤ R → Step2Facts K R) : M2.XiCov.Stmt N ε K := by
  intro θ hθ Cx hCx
  obtain ⟨Rs, -, h1⟩ := step1 hCE hMC hH hθ hCx
  obtain ⟨R, hR4, hRd, hRs, hR0⟩ := exists_R Rs K.R₀
  obtain ⟨c, hc0, hc1, β₁, hβ₁⟩ := h1 R hRs
  refine ⟨R, hR4, hRd, c, hc0, hc1, β₁, fun βss hss δ j βbar hX => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hβ₁ βss hss δ j βbar hX
  refine ⟨a, ha, fun β hβ M hlev => ⟨K.b ^ M * (2 * R + 1), fun F hF hL => ?_⟩⟩
  obtain ⟨hM, hcov, hfl⟩ := ha' β hβ M hlev F hF
  obtain ⟨hc, hv, hH⟩ := h2 R hRd hR0 M F hM (two_R_lt_side hM hL)
  rw [hF.2.1] at hc hv
  exact ⟨hM, hcov, hfl, hc, hv, hH⟩

end YMFlow.M2.Proofs.XiCov
