module

public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Testing.Tuning
import Phi44.Proofs.S12.Testing.ForceBound
import Phi44.Proofs.S12.Testing.GeneratorBound
import Phi44.Proofs.S12.Testing.Response
import Phi44.Proofs.S12.Testing.Resolvent
import Phi44.Proofs.S12.Testing.Identities
import Phi44.Proofs.S12.Testing.SectorCovariance
import Phi44.Proofs.S12.Testing.WaveGenerator
import Phi44.Proofs.S8b.Exports.ScoreIntegrability
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! Lemma 12.8, the tested equation, paper lines 4321–4356. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

open S12Testing

private theorem level_coordinate_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (i : TorusSite N) (h : ∫⁻ φ, ‖φ i‖ₑ ^ 2 ∂μ ≠ ⊤) :
    MemLp (fun φ => φ i) 2 μ := by
  have hm : AEStronglyMeasurable (fun φ : TorusField N => φ i) μ :=
    (continuous_apply i).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h

private theorem spin_coordinate_memLp {N : ℕ} [NeZero N] {mass g : ℝ} (hg : 0 < g)
    (hD : HasGibbsDensity (gibbsEnergy N mass g)) (i : TorusSite N) :
    MemLp (fun φ : TorusField N => (φ i : ℂ)) 2 (torusGibbs N mass g) := by
  have h : MemLp (fun φ : TorusField N => φ i) 2 (torusGibbs N mass g) := by
    simpa only [pow_one] using S12Exist.torusPower_memLp mass g hg hD i 1
  exact h.ofReal

private theorem response_test_data (hId : ResponseIdentities.Stmt) (hD : FlowDomain.Stmt)
    (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let μ := torusGibbs (C.side 0) mass g
    let μj := gibbsLaw (C.H j)
    ∀ (k : TorusSite (C.side 0)) {A : ℝ → ℝ}
      {Z : ℝ → TorusField (C.side 0) → ℂ}
      {G : ℝ → TorusField (C.side 0) → TorusSite (C.side 0) → ℂ},
      let X := wave k
      let q : TorusSite (C.side j) := foldMomentum k
      let LX := generator (gibbsEnergy (C.side 0) mass g) X
      let W := fun r => nonlinearResponse μ X (Z r)
      let α := fun r => responseCoeff μ X (Z r)
      let GW := fun r => nonlinearResponseGrad μ X (Z r) (G r) (waveCoeff k)
      let n := ((((sqNorm μ X).toReal)⁻¹ : ℝ) : ℂ)
      IsResponseFamily μ X (waveCoeff k) A Z G →
      IsWeakGenerator μ X (fun _ => waveCoeff k) LX →
      MemLp (wave q) 2 μj →
      (∀ i ≤ M, IsLatticeSymmetric (flowEnergy b Q M mass g i)) →
      (∀ F V, IsWeakGrad μ F V →
        IsWeakGrad μj (C.spinsTo j hj F) (classicalGrad (C.spinsTo j hj F))) →
      ∀ r, 0 < r →
      IsWeakGenerator μ (W r) (GW r)
        (((((r ^ 2)⁻¹ : ℝ) : ℂ)) • W r - (n • X + (α r : ℂ) • LX)) ∧
        IsWeakGrad μj (C.spinsTo j hj (W r)) (classicalGrad (C.spinsTo j hj (W r))) ∧
        C.spinsTo j hj (W r) ∈ sectorPerp μj q := by
  intro C μ μj k A Z G X q LX W α GW n hResp hX hY hSym hRev r hr
  have hSpinDom := (hD b Q M mass g hg).1
  have hIdent := hId _ mass g hg k A Z G hResp r hr
  have hW : IsWeakGenerator μ (W r) (GW r)
      (((((r ^ 2)⁻¹ : ℝ) : ℂ)) • W r - (n • X + (α r : ℂ) • LX)) := by
    apply nonlinearResponse_generator k hX
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using hIdent.2.2.2.2.2
  have hSp (x : TorusSite (levelSide Q b M 0)) :
      MemLp (fun φ : TorusField (levelSide Q b M 0) => (φ x : ℂ)) 2
        (torusGibbs (levelSide Q b M 0) mass g) :=
    spin_coordinate_memLp hg hSpinDom x
  have hzero : l2Inner μj (wave q) (C.spinsTo j hj (W r)) = 0 :=
    spinsTo_orthogonal_wave hD hCons (mass := mass) (g := g) hg j hj q
      hY hW.1.1 hSp hIdent.2.1
  have hWsector : InSector μj q (C.spinsTo j hj (W r)) :=
    spinsTo_inSector hD hCons hDom hg k (W r) hW.1.1
      (nonlinearResponse_inSector hSpinDom k hr hX.1.1 (hResp r hr)) hSym j hj
  have hBack := hRev _ _ hW.1
  exact ⟨hW, hBack, hY, hBack.1, hWsector, hzero⟩

/-- Lemma 12.8 with the response, chain and flow hypotheses. -/
public theorem testedEquation_of (h1 : Phi44.ResponseIdentities.Stmt) (h2 : Phi44.LiftGradient.Weak.Stmt)
    (h3 : Phi44.ConditionalChainRule.Stmt) (h4 : Phi44.FlowExports.Stmt)
    (_h5 : Phi44.GaussianReference.Stmt) (h6 : Phi44.ResponseFamily.ExistsUnique.Stmt)
    (_h7 : Phi44.ForwardDomination.Stmt) (h8 : Phi44.ChainConsistency.Stmt)
    (h9 : Phi44.ChainDomination.Stmt) (h10 : Phi44.TunedMass.Stmt) (h11 : Phi44.FlowDomain.Stmt)
    (h12 : Phi44.TransferMatrix.ExistsUnique.Stmt) (h13 : Phi44.SpinPotential.Regular.Stmt) :
    Phi44.TestedEquation.Stmt := by
  have hTune := tunedStepRegular mixtureCoercivity h10
  obtain ⟨_, _, hExp⟩ := h4
  obtain ⟨ρ, hExp⟩ := hExp.exists
  unfold TestedEquation.Stmt TunedSetup.Eventually
  unfold ConditionalChainRule.Stmt TunedSetup.Eventually at h3
  unfold TunedSetup.Eventually at hTune
  filter_upwards [h3, hTune] with kap hChain hTune
  filter_upwards [hChain, hTune, hExp, eventually_ge_atTop (3 : ℕ)] with b hChain hTune hExp hb
  intro bpos ho
  let : NeZero b := ⟨bpos.ne'⟩
  have hθ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hChain bpos ho, hTune bpos ho, hExp ho, hθ] with θ hChain hTune hExp hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hChain Q Qpos hratio, hTune Q Qpos hratio, hExp Q hratio] with Cbar hChain hTune hExp
  filter_upwards [hChain, hTune, hExp] with K' hChain hTune hExp
  obtain ⟨C, hC, hExp⟩ := hExp
  refine ⟨4 + Real.sqrt 2 + 2 * (5 * C) * Real.sqrt (52224 + C), by positivity, ?_⟩
  have hg1 : ∀ᶠ g : ℝ in 𝓝[>] 0, g ≤ 1 / 2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hChain, hTune, hExp, self_mem_nhdsWithin, hg1] with g hChain hTune hExp hg hg1
  have hg' : 0 < g := hg
  intro T M hM k A Z G hResp j hj a ha R hR hgσ Ch μ μj ell σ Y LY B normX W α gradW z hz hz1 f v hf
  let s := Stop.last b θ M hM hb ho hratio.1
  let mass := T.lam M
  let H := flowEnergy b Q M mass g j
  let q : TorusSite (levelSide Q b M j) := foldMomentum k
  let X := wave k
  let LX := generator (gibbsEnergy (levelSide Q b M 0) mass g) X
  obtain ⟨hmass, hRegular, hStep⟩ := hTune T M hM
  have hReg (i : ℕ) (hi : i ≤ M) : IsRegularEnergy (flowEnergy b Q M mass g i) :=
    (hRegular i hi).1
  obtain ⟨J, hJ⟩ := linkFamily_of_step_hessian h12 h13 Ch hg' hmass
    (fun i hi => (hStep i hi).1) (fun i hi => (hStep i hi).2)
  obtain ⟨r, hCoords⟩ := T.isFlowCoords M hM
  have hOut := hExp M s mass (T.isTunedMass M hM) _ r _ hCoords j hj
  have hLevelDom := (h11 b Q M mass g hg').2.2.1 j hj
  have hSpinDom := (h11 b Q M mass g hg').1
  let : IsProbabilityMeasure μj := hLevelDom.isProbabilityMeasure
  let : IsProbabilityMeasure μ := hSpinDom.isProbabilityMeasure
  obtain ⟨hYLp, hYpos, hForce, hInv, hWick⟩ := hOut.2.2.2.1 q
  obtain ⟨hXLp, hXpos, _, _⟩ := h6 _ mass g hg' k
  have hYreal : 0 < (sqNorm μj Y).toReal := ENNReal.toReal_pos hYpos.ne'
    (by rw [exports_sqNorm_eq_lpNorm_sq hYLp]; exact ENNReal.ofReal_ne_top)
  have hXgen : IsWeakGenerator μ X (fun _ => waveCoeff k) LX :=
    wave_weakGenerator (S12Exist.smoothEnergy mass g) hSpinDom k hXLp
      (S12Exist.score_memLp mass g hg' hSpinDom)
  have hsitej (x : TorusSite (levelSide Q b M j)) : MemLp (fun φ => φ x) 2 μj := by
    refine level_coordinate_memLp x ?_
    have h := (hOut.2.2.1 2 le_rfl).1 j hj x
    simp only [ENNReal.rpow_ofNat] at h
    intro ht
    have ht' := congrArg (fun v : ℝ≥0∞ => v ^ (1 / 2 : ℝ)) ht
    have hh : (⊤ : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * Real.sqrt 2) := ht' ▸ h
    rw [ENNReal.top_rpow_of_pos (by norm_num)] at hh
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
  have hYgen : IsWeakGenerator μj Y (fun _ => waveCoeff q) LY :=
    wave_weakGenerator (hReg j hj).1 hLevelDom q hYLp
      (exports_regular_energy_integrability (hReg j hj) hsitej).1
  have hSmall : T.coup M j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hRegular j hj).2.1.le, (hRegular j hj).2.2.trans (by linarith only [hg1])⟩
  have hν := (hCoords j hj mass rfl).2.1
  have hτ : s.sched j ∈ Set.Ioc 0 1 :=
    ⟨(hCoords j hj mass rfl).1.1.1, (hCoords j hj mass rfl).1.1.2.trans hθ⟩
  have hEven : Even (levelSide Q b M j) := hratio.2.2.1.mul_right _
  have hI := wave_inverse_norm (μ := μj) hb ho hEven j hν hτ hSmall hC.le q
    (by simpa only [Complex.ofReal_inv] using hInv)
  let Wick := wickCube b j (levelSide Q b M j) (T.nu M j) (s.sched j) q
  have hWickM : Continuous Wick := by
    unfold Wick wickCube Matrix.mulVec dotProduct
    fun_prop
  have hPF := projected_force_norm hC.le hν hSmall hYLp hYgen.2.1 hWickM.aestronglyMeasurable
    hForce hWick
  have hσ : 0 < σ := by dsimp [σ, ell]; positivity
  have hs : 0 < a * σ := mul_pos (by linarith only [ha]) hσ
  have hExist := sector_resolvent_generator (hReg j hj).1.continuous hLevelDom (hReg j hj).2.2.1.1
    hs (wave_inSector q) hYreal hz hf hYgen.1
  obtain ⟨c, hc⟩ := hExist
  refine ⟨⟨_, hc⟩, fun h hh => ?_, ?_⟩
  · exact tested_generator_bound ha hσ hSmall.1 hgσ (by positivity) (Real.sqrt_nonneg _)
      hYgen hYreal hI hPF hz hz1 hf ⟨c, hc⟩ hh
  have hRev (F V) (hFV : IsWeakGrad μ F V) :
      IsWeakGrad μj (Ch.spinsTo j hj F) (classicalGrad (Ch.spinsTo j hj F)) := by
    have hh := hChain T M hM J hJ 0 j (by omega) F V hFV
    exact backward_weakGrad (mass := mass) (g := g) j hj hh.2.1 hh.2.2
  have hData := response_test_data h1 h11 h8 h9 (mass := mass) (g := g) hg' j hj k
    hResp hXgen hYLp (fun i hi => (hReg i hi).2.2.1) hRev
  have hG (r : ℝ) (hr : 0 < r) := (hResp r hr).2.1.2.1
  obtain ⟨hEq, hEqR⟩ := tested_pairings h11 h8 h2 (mass := mass) (g := g) hg' ho j hj k
    (f := f) (z := z) (v := v) (W := W) (G := G) (GW := gradW) (α := α)
    (a := a) (R := R) (n := normX⁻¹) hR hf hXgen hYgen (fun r hr => (hData r hr).1)
    hG (fun _ _ _ => rfl) (fun r hr => (hData r hr).2.1) (hData R hR).2.2
  refine ⟨?_, ?_⟩
  · refine hEq.trans ?_
    apply congrArg ((a : ℂ) * ·)
    apply congrArg (l2Inner μj f)
    funext φ
    change (α R : ℂ) * B * LY φ + (ell : ℂ) * (((normX⁻¹ : ℝ) : ℂ)) * Ch.spinsTo j hj X φ =
      (α R : ℂ) * B * LY φ + (ell : ℂ) * Ch.spinsTo j hj X φ / (normX : ℂ)
    have hNormX : (normX : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos hXpos.ne' (by rw [exports_sqNorm_eq_lpNorm_sq hXLp]; exact ENNReal.ofReal_ne_top)).ne'
    rw [Complex.ofReal_inv]
    field_simp [hNormX]
  · exact hEqR

end Phi44.Proofs
