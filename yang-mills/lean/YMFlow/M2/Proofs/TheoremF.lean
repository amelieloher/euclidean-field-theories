module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.OneStep.XM1
public import YMFlow.Lib.Misc.XM1
public import YMFlow.M2.Proofs.TheoremF.Core
public import YMFlow.M2.Proofs.TheoremF.Glue

/-!
# Theorem t.expansion (01:211-218), proof 05:192-209

Above the floors of x.gy, x.fvariance and x.normalising (and `β_m ≥ 2|C|/v₀`, `β_m ≥ 1`), every
normalising pair is the pair of the formulas (x.normalising), which converges (x.sigma). At each event
(`β`, the exit level, an exit flow, `m ≤ M`): l.hs gives `E⟨∂F, H⁻¹∂F'⟩ = cov_m[F,F']`; x.covexp gives
the expansions of `β_m² var_m` (plaquette) and `β_m² cov_m[F,F']` to order `q`; x.fvariance gives
`cgm_{*,m} = 1/var_m` and `β_m² var_m ≥ v₀/2`; x.gy gives `β_m/2 ≤ g_m⁻¹ ≤ 2β_m`. The estimate `core`
(TheoremF/Core) turns these into the expansion in `g_m`, with the constant coefficient `v̄_{m,0}`
(`quadCov`, x.covexp). p.composed gives `ObservedUpTo`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M2.Proofs.TheoremF

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The events: `β ≥ β̄`, the exit level `M`, an exit flow and a level `m ≤ M`. -/
private def Ev (K : Construction N ε) (θ δ : ℝ) (j : ℕ) (βbar : ℝ) : Type :=
  {p : ℝ × ℕ × Flow K × ℕ // βbar ≤ p.1 ∧ K.IsExitLevelTh θ δ p.1 p.2.1 ∧
    p.2.2.1.IsExitFlowTh θ j p.1 p.2.1 ∧ p.2.2.2 ≤ p.2.1}

/-- The levels up to the exit level are defined, and `β_** ≤ β_M`. -/
private theorem exit_def {θ Cx βss δ βbar β : ℝ} {j M : ℕ} {Fl : Flow K}
    (hX : K.ExitAtTh θ Cx βss δ j βbar) (hss : 0 ≤ βss) (hβ : βbar ≤ β)
    (hM : K.IsExitLevelTh θ δ β M) (hFl : Fl.IsExitFlowTh θ j β M) :
    (∀ m, m ≤ M → Fl.Def m) ∧ βss ≤ Fl.βs M := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hX.2.2 β hβ M hM Fl hFl
  refine ⟨fun m hm => h2 m ?_, h1⟩
  have : (m : ℝ) ≤ M := by exact_mod_cast hm
  have : 0 ≤ Fl.βs M / Cx := div_nonneg (hss.trans h1) hX.2.1.le
  linarith

private theorem zpow_neg_nat (b : ℝ) (i : ℕ) : b ^ (-(i : ℤ)) = b⁻¹ ^ i := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private theorem bound_conv {b : ℝ} {q : ℕ} {f : ℝ} {c : ℕ → ℝ} {C : ℝ}
    (h : |f - ∑ i ∈ Finset.range (q + 1), c i * b ^ (-(i : ℤ))| ≤ C * b ^ (-((q : ℤ) + 1))) :
    |f - ∑ i ∈ Finset.range (q + 1), c i * b⁻¹ ^ i| ≤ C * b⁻¹ ^ (q + 1) := by
  simpa only [zpow_neg_nat, YMFlow.Lib.Misc.zpow_neg_succ] using h

private theorem gm_zpow (a : ℝ) : (1 / a) ^ (-2 : ℤ) = a ^ 2 := by
  rw [one_div, inv_zpow', neg_neg]
  norm_cast

/-- **Theorem t.expansion.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.HSBound.Stmt N) → (_root_.YMFlow.M2.CovExp.Stmt N ε K) →
    (_root_.YMFlow.M2.Sigma.Stmt N ε K) → (_root_.YMFlow.M2.GY.Stmt N ε K) →
    (_root_.YMFlow.M2.FVariance.Stmt N ε K) → (_root_.YMFlow.M2.Normalising.Stmt N ε K) →
    (_root_.YMFlow.M2.Composed.Stmt N ε K) → _root_.YMFlow.M2.TheoremF.Stmt N ε K := by
  intro N ε K hHS hCov hSig hGY hFV hNorm hComp θ hθ Cx hCx
  -- a flow of order `q₀ ≥ 2` and the coefficients of the plaquette to order two
  obtain ⟨q₀, c₀, Cj₀, a₀, W₀, hq₀, hP₀⟩ := hθ.1
  obtain ⟨Fd, -⟩ := M2.PertFlow.nonempty_of hP₀
  have hdep : DependsOn (plaqRhoZ (N := N)) (M2.plaqSupport : Set (Link ℤ)) :=
    YMFlow.Lib.OneStep.dependsOn_wilsonCoverTerm (plaqJ 0)
  have hck : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (plaqRhoZ (N := N)) M2.plaqSupport :=
    YMFlow.Lib.OneStep.isCk_wil (plaqJ 0)
  have hgi : GaugeInv (plaqRhoZ (N := N)) := YMFlow.Lib.OneStep.gauge_wilsonCoverTerm (plaqJ 0)
  have hCovF := (hCov θ hθ).2.1
  obtain ⟨vbar, hv⟩ := hCovF 2 plaqRhoZ plaqRhoZ M2.plaqSupport M2.plaqSupport hdep hck hgi hdep hck hgi
  obtain ⟨⟨v₀, V₀, hv₀, hvb⟩, hsig, hconv, -⟩ := hSig θ hθ q₀ Fd hq₀ vbar hv
  obtain ⟨CG, β₁G, hG⟩ := hGY θ hθ q₀ Fd hq₀ vbar hv Cx hCx
  obtain ⟨CF, β₁F, hF⟩ := hFV.2 θ hθ Cx hCx
  obtain ⟨β₁N, hN⟩ := hNorm θ hθ q₀ Fd hq₀ vbar hv Cx hCx
  refine ⟨max (max β₁G β₁F) (max β₁N (max 1 (2 * |CF| / v₀))),
    fun βss hβss δ j βbar hX cs cs' hnorm => ?_⟩
  simp only [max_le_iff] at hβss
  obtain ⟨⟨hssG, hssF⟩, hssN, hss1, hssC⟩ := hβss
  obtain ⟨rfl, rfl⟩ := hN βss hssN δ j βbar hX cs cs' hnorm
  refine ⟨hX.1, hnorm, fun q F F' X X' hdF hkF hgF hdF' hkF' hgF' => ?_⟩
  -- the coefficients of x.covexp
  obtain ⟨vb, hvbF⟩ := hCovF q F F' X X' hdF hkF hgF hdF' hkF' hgF'
  obtain ⟨u, hu⟩ := hCovF q plaqRhoZ plaqRhoZ M2.plaqSupport M2.plaqSupport hdep hck hgi hdep hck hgi
  obtain ⟨vb', hvb'⟩ := hCovF 0 F' F' X' X' hdF' hkF' hgF' hdF' hkF' hgF'
  obtain ⟨Cv, hCv⟩ := hvbF.2.2.2 Cx hCx
  obtain ⟨Cu, hCu⟩ := hu.2.2.2 Cx hCx
  obtain ⟨C', hC'⟩ := hvb'.2.2.2 Cx hCx
  have hss0 : (0 : ℝ) ≤ βss := by linarith
  have hσsq : ∀ n, K.sigma n ^ 2 = vbar n 0 := fun n => by
    rw [hsig n, Real.sq_sqrt (hv₀.le.trans (hvb n).1)]
  have hσ : ∀ n, Real.sqrt v₀ ≤ K.sigma n := fun n => by
    rw [hsig n]; exact Real.sqrt_le_sqrt (hvb n).1
  have hσpos : ∀ n, 0 < K.sigma n := fun n => lt_of_lt_of_le (Real.sqrt_pos.2 hv₀) (hσ n)
  -- the facts at an event
  have hev : ∀ (β : ℝ) (M : ℕ) (Fl : Flow K) (hβ : βbar ≤ β) (hM : K.IsExitLevelTh θ δ β M)
      (hFl : Fl.IsExitFlowTh θ j β M) (m : ℕ) (hm : m ≤ M),
      let hdm := (exit_def hX hss0 hβ hM hFl).1 m hm
      1 ≤ Fl.βs m ∧ v₀ / 2 ≤ Fl.βs m ^ 2 * covM Fl m hdm plaqRhoZ plaqRhoZ ∧
      |Fl.βs m ^ 2 * covM Fl m hdm plaqRhoZ plaqRhoZ -
          ∑ i ∈ Finset.range (q + 1), u m i * (Fl.βs m)⁻¹ ^ i| ≤ Cu * (Fl.βs m)⁻¹ ^ (q + 1) ∧
      |Fl.βs m ^ 2 * covM Fl m hdm F F' -
          ∑ i ∈ Finset.range (q + 1), vb m i * (Fl.βs m)⁻¹ ^ i| ≤ Cv * (Fl.βs m)⁻¹ ^ (q + 1) ∧
      Fl.gInv (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) m hdm *
          (Fl.βs m)⁻¹ =
        K.sigma m * (Real.sqrt (Fl.βs m ^ 2 * covM Fl m hdm plaqRhoZ plaqRhoZ))⁻¹ +
          normalisingC N K.b Fd.a vbar m * (Fl.βs m)⁻¹ ^ 1 +
          normalisingC'Th N K.b θ Fd.a vbar m * (Fl.βs m)⁻¹ ^ 2 *
            Real.sqrt (Fl.βs m ^ 2 * covM Fl m hdm plaqRhoZ plaqRhoZ) * (K.sigma m)⁻¹ ∧
      (Fl.βs m / 2 ≤ Fl.gInv (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) m hdm ∧
        Fl.gInv (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) m hdm ≤
          2 * Fl.βs m) := by
    intro β M Fl hβ hM hFl m hm
    obtain ⟨hdef, hβM⟩ := exit_def hX hss0 hβ hM hFl
    have hβm : βss ≤ Fl.βs m := hβM.trans (YMFlow.Lib.OneStep.beta_anti Fl hdef hm)
    have hb1 : 1 ≤ Fl.βs m := hss1.trans hβm
    have hbpos : 0 < Fl.βs m := lt_of_lt_of_le one_pos hb1
    obtain ⟨_, -, -, -, hvar, hcg, -, -, hFv, -⟩ := hF βss hssF δ j βbar hX β hβ M hM Fl hFl m hm
    obtain ⟨_, -, -, hg1, hg2⟩ := hG βss hssG δ j βbar hX β hβ M hM Fl hFl m hm
    obtain ⟨_, -, hbu⟩ := hCu βss δ j βbar hX β hβ M hM Fl hFl m hm
    obtain ⟨_, -, hbv⟩ := hCv βss δ j βbar hX β hβ M hM Fl hFl m hm
    refine ⟨hb1, ?_, bound_conv hbu, bound_conv hbv, ?_, hg1, hg2⟩
    · -- `β_m² var_m ≥ σ_m² - C/β_m ≥ v₀/2`
      have h1 := (abs_le.1 hFv).1
      have h2 : CF / Fl.βs m ≤ v₀ / 2 := by
        rw [div_le_iff₀ hbpos]
        have h3 : 2 * |CF| / v₀ ≤ Fl.βs m := hssC.trans hβm
        rw [div_le_iff₀ hv₀] at h3
        nlinarith [le_abs_self CF]
      have h4 := (hvb m).1
      rw [hσsq m] at h1
      linarith
    · exact w_eq (hσpos m) hbpos hvar hcg
  -- the estimate at the events
  obtain ⟨v, hvl, hv0, C, hC0, hC⟩ := core (E := Ev K θ δ j βbar) (fun e => e.1.2.2.2) q
    (fun e => e.1.2.2.1.βs e.1.2.2.2)
    (fun e => e.1.2.2.1.βs e.1.2.2.2 ^ 2 *
      covM e.1.2.2.1 e.1.2.2.2 ((exit_def hX hss0 e.2.1 e.2.2.1 e.2.2.2.1).1 _ e.2.2.2.2)
        plaqRhoZ plaqRhoZ)
    (fun e => covM e.1.2.2.1 e.1.2.2.2 ((exit_def hX hss0 e.2.1 e.2.2.1 e.2.2.2.1).1 _ e.2.2.2.2)
      F F')
    (fun e => e.1.2.2.1.gInv (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar)
      e.1.2.2.2 ((exit_def hX hss0 e.2.1 e.2.2.1 e.2.2.2.1).1 _ e.2.2.2.2))
    K.sigma (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) u vb v₀ Cu Cv hv₀
    (fun e => (hev _ _ _ e.2.1 e.2.2.1 e.2.2.2.1 _ e.2.2.2.2).1)
    (fun e => (hev _ _ _ e.2.1 e.2.2.1 e.2.2.2.1 _ e.2.2.2.2).2.1) hσ hconv.2.1 hconv.2.2.1
    hconv.2.2.2 (fun n => by rw [hu.2.1 n, ← hv.2.1 n, hσsq n]) hu.2.2.1 hvbF.2.2.1
    (fun e => (hev _ _ _ e.2.1 e.2.2.1 e.2.2.2.1 _ e.2.2.2.2).2.2.1)
    (fun e => (hev _ _ _ e.2.1 e.2.2.1 e.2.2.2.1 _ e.2.2.2.2).2.2.2.1)
    (fun e => (hev _ _ _ e.2.1 e.2.2.1 e.2.2.2.1 _ e.2.2.2.2).2.2.2.2.1)
    (fun e => (hev _ _ _ e.2.1 e.2.2.1 e.2.2.2.1 _ e.2.2.2.2).2.2.2.2.2)
  refine ⟨v, hvl, fun n => (hv0 n).trans (hvbF.2.1 n), C, hC0,
    fun β hβ M hM Fl hFl => ⟨(exit_def hX hss0 hβ hM hFl).1, hComp.2.2 Fl M _, ?_, ?_⟩⟩
  · -- the domain of the coupling
    intro m hm
    obtain ⟨_, ⟨-, hs, hc1, hc2⟩, -, hg1, -⟩ := hG βss hssG δ j βbar hX β hβ M hM Fl hFl m hm
    have hb : 0 < Fl.βs m := lt_of_lt_of_le one_pos (hev β M Fl hβ hM hFl m hm).1
    exact ⟨hs, hc1, hc2, lt_of_lt_of_le (by linarith) hg1⟩
  · intro m hm
    obtain ⟨_, hlaw, -⟩ := hG βss hssG δ j βbar hX β hβ M hM Fl hFl m hm
    obtain ⟨_, ⟨hprob, hi1, hi2, hi3⟩, -⟩ := hCv βss δ j βbar hX β hβ M hM Fl hFl m hm
    obtain ⟨_, ⟨-, -, -, hi4⟩, -⟩ := hC' βss δ j βbar hX β hβ M hM Fl hFl m hm
    have hmg := meanGradPair_eq hHS _ hlaw.1 hdF hkF hdF' hkF' hi1 hi2 hi3 hi4
    refine ⟨hmg.1, fun Xs hXs => ?_⟩
    have hb := hC ⟨(β, M, Fl, m), hβ, hM, hFl, hm⟩
    rw [Flow.gm, gm_zpow, hmg.2 Xs hXs]
    exact hb

end YMFlow.M2.Proofs.TheoremF
