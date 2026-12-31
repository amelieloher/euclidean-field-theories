module

public import YMFlow.M2.Proofs.FVariance.Facts
public import YMFlow.M2.Proofs.FVariance.Least
public import YMFlow.Lib.Haar.PK1
public import YMFlow.Lib.OneStep.XM1

/-!
# x.fvariance: the assembly (05:136-143)

At one level `m ≤ M` of an exit flow: `IsHSLaw μ_m` and the regularity of `τ_{0,m}` (p.composed,
`ObservedAll`); `cov_m[F,F] = var_m F` for `F = ρ(U(p))`; (e.fvariance) from (e.covexp) at `q = 0` with
`v̄_{m,0} = σ_m²` (x.covexp, x.sigma); positivity of the variance and (e.responsevalue) from
l.torusmoment (`j = 1`) above the floor; the least energy and its fields from l.hs (`least_fields`).

The smoothness of `ρ(U(p))` on the torus is the library's `YMFlow.Lib.Haar.isSmooth_plaqRho`; `β_M ≤ β_m`
for `m ≤ M` is the library's `YMFlow.Lib.OneStep.beta_le_of_le`.
`KmDomain` (the first conjunct of the statement, outside `∀ θ`) is an argument here; the main file takes
it from l.km (`KmAll.Stmt.1`).
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.FVariance

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The least energy at one level** (05:136-138): for a law of the subsection with `0 < var_m F`,
`cgm_{*,m} = 1/var_m F`, the solution `H_m⁻¹∂F` exists, and the least energy fields are the solutions
divided by `var_m F`, up to null sets. -/
private theorem level (hB : M2.HSBound.Stmt N) (Fl : Flow K) (m : ℕ)
    (hm : Fl.Def m) (hμ : IsHSLaw (Fl.law m hm)) [IsProbabilityMeasure (Fl.law m hm)]
    (h1 : Integrable (torusObs (Fl.side m) plaqRhoZ) (Fl.law m hm))
    (h2 : Integrable (fun U => torusObs (Fl.side m) plaqRhoZ U * torusObs (Fl.side m) plaqRhoZ U)
      (Fl.law m hm))
    (hv : 0 < covM Fl m hm plaqRhoZ plaqRhoZ) :
    Fl.cgmStar m hm = ENNReal.ofReal (covM Fl m hm plaqRhoZ plaqRhoZ)⁻¹ ∧
      (∃ Xs, IsHSInverse (Fl.law m hm) (gradField (L := Fl.side m) plaqRho) Xs) ∧
      (∀ Xs, IsHSInverse (Fl.law m hm) (gradField (L := Fl.side m) plaqRho) Xs →
        IsLeastEnergyField (Fl.law m hm) plaqRho
            (fun U => (covM Fl m hm plaqRhoZ plaqRhoZ)⁻¹ • Xs U) ∧
          ∀ X, IsLeastEnergyField (Fl.law m hm) plaqRho X →
            X =ᵐ[Fl.law m hm] fun U => (covM Fl m hm plaqRhoZ plaqRhoZ)⁻¹ • Xs U) := by
  have hf : torusObs (Fl.side m) (plaqRhoZ (N := N)) = plaqRho := funext (plaqRhoZ_periodic _)
  rw [hf] at h1 h2
  have hcov : covM Fl m hm plaqRhoZ plaqRhoZ =
      ∫ U, (plaqRho U - ∫ V, plaqRho V ∂(Fl.law m hm)) ^ 2 ∂(Fl.law m hm) := by
    rw [var_eq h1 h2]
    show expM Fl m hm (fun U => plaqRhoZ U * plaqRhoZ U) - expM Fl m hm plaqRhoZ * expM Fl m hm plaqRhoZ = _
    simp only [expM, plaqRhoZ_periodic]
  have hmem : MemLp (plaqRho : Field (Torus (Fl.side m)) (SU N) → ℝ) 2 (Fl.law m hm) :=
    (memLp_two_iff_integrable_sq h1.1).2 (by simpa only [sq] using h2)
  obtain ⟨hLE, ⟨Xf, hXf⟩, hall⟩ := least_fields hB hμ hmem (YMFlow.Lib.Haar.isSmooth_plaqRho _) hcov hv
  refine ⟨hLE, ⟨Xf, hXf⟩, fun Xs hXs => ?_⟩
  obtain ⟨⟨hFd, hg, hE⟩, hun⟩ := hall Xs hXs
  exact ⟨⟨hμ, hmem, hFd, hg, hE⟩, fun X hX => hun X hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2⟩

/-- **x.fvariance from `KmDomain`** (05:136-143): every clause of the statement after its first
conjunct, from the five hypotheses of the node. -/
theorem of_kmDomain (hB : M2.HSBound.Stmt N) (hCov : M2.CovExp.Stmt N ε K) (hSig : M2.Sigma.Stmt N ε K)
    (hTM : M2.TorusMoment.Stmt N ε K) (hComp : M2.Composed.Stmt N ε K) (hKm : K.KmDomain) :
    M2.FVariance.Stmt N ε K := by
  refine ⟨hKm, fun θ hθ Cx hCx => ?_⟩
  obtain ⟨-, hex, -⟩ := hCov θ hθ
  obtain ⟨v0, hv0⟩ := hex 0 plaqRhoZ plaqRhoZ plaqSupport plaqSupport dependsOn_plaq isCk_plaq
    gauge_plaq dependsOn_plaq isCk_plaq gauge_plaq
  obtain ⟨v2, hv2⟩ := hex 2 plaqRhoZ plaqRhoZ plaqSupport plaqSupport dependsOn_plaq isCk_plaq
    gauge_plaq dependsOn_plaq isCk_plaq gauge_plaq
  obtain ⟨q, c', Cj, a, W, hq, hF⟩ := hθ.1
  obtain ⟨Fd, -⟩ := PertFlow.nonempty_of hF
  obtain ⟨⟨v₀, V₀, hv₀, hvb⟩, hσ, -, -⟩ := hSig θ hθ q Fd hq v2 hv2
  obtain ⟨C₁, hC₁⟩ := hv0.2.2.2 Cx hCx
  obtain ⟨cT, CT, -, -, -, -, hj, -⟩ := hTM
  obtain ⟨C₂, hC₂, hC₂b⟩ := hj 1
  have hv02 : ∀ m, v0 m 0 = v2 m 0 := fun m => by rw [hv2.2.1 m, hv0.2.1 m]
  refine ⟨|C₁| + 4 * |C₁| / v₀ + 3 * C₂, 1 + 2 * C₂ + 2 * |C₁| / v₀,
    fun βss hβss δ j βbar hX β hβ M hM Fl hFl m hmM => ?_⟩
  obtain ⟨hm, ⟨hprob, hi1, -, hi2⟩, hbd⟩ := hC₁ βss δ j βbar hX β hβ M hM Fl hFl m hmM
  obtain ⟨hMdef, -⟩ := hC₁ βss δ j βbar hX β hβ M hM Fl hFl M le_rfl
  obtain ⟨-, -, -, hss, -⟩ := hX.2.2 β hβ M hM Fl hFl
  have hβm : 1 + 2 * C₂ + 2 * |C₁| / v₀ ≤ Fl.βs m :=
    hβss.trans (hss.trans (YMFlow.Lib.OneStep.beta_le_of_le Fl hmM hMdef))
  have hdef : ∀ k, k ≤ m → Fl.Def k := fun k hk => ⟨hk.trans hm.1, fun i hi => hm.2 i (by omega)⟩
  obtain ⟨hμ, htr⟩ := hComp.2.2 Fl m hdef m le_rfl
  have hs_eq : K.sigma m ^ 2 = v0 m 0 := by
    rw [hσ m, Real.sq_sqrt (hv₀.le.trans (hvb m).1), hv02 m]
  have hcovb : |Fl.βs m ^ 2 * covM Fl m hm plaqRhoZ plaqRhoZ - v0 m 0| ≤ C₁ * (Fl.βs m)⁻¹ := by
    simpa only [zero_add, Finset.sum_range_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
      zpow_neg_one] using hbd
  have ha : |Fl.abar m hm - Fl.βs m| ≤ C₂ * (Fl.βs m)⁻¹ := by
    simpa only [Nat.cast_one, Real.rpow_neg_one] using (hC₂b Fl m hm).2
  obtain ⟨hvpos, hfv, hrv⟩ :=
    estimates hv₀ ((hvb m).1.trans_eq (hv02 m).symm) hC₂ hβm hcovb ha
  obtain ⟨hcg, hex', hall⟩ := level hB Fl m hm hμ hi1 hi2 hvpos
  refine ⟨hm, hμ, htr, hprob, hvpos, hcg, hex', hall, ?_, ?_⟩
  · rw [hs_eq]
    exact hfv
  · rw [hs_eq, hcg, ENNReal.toReal_ofReal (inv_nonneg.2 hvpos.le)]
    exact hrv

end YMFlow.M2.Proofs.FVariance
