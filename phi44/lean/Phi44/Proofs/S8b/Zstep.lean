module

public import Phi44.Statements.S8b.BareMassStep
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S8b.Zstep.FlowTransport
import Phi44.Proofs.S8b.Zstep.ReferenceData
import Phi44.Proofs.S8b.Zstep.ReferenceEnvelopes
import Phi44.Proofs.S8b.Zstep.FlowDerivative
import Phi44.Proofs.S8b.Zstep.MassKernelMove
import Phi44.Proofs.S8b.Zstep.WindowBounds
import Phi44.Proofs.S8b.Zstep.WindowFit
import Phi44.Proofs.S8b.Zstep.JetAlgebra
import Phi44.Proofs.S8b.Zstep.EndpointDerivative
import Phi44.Proofs.S8b.Zstep.Remainder
import Mathlib.Tactic.ClearExcept
import Phi44.Proofs.S8b.Zstep.LocalStep
import Phi44.Proofs.S8b.Zstep.Majorants
import Phi44.Proofs.S8b.Zstep.MassSplit
import Phi44.Proofs.S8b.Zstep.WickMass
import Phi44.Proofs.S8b.Zstep.TailBounds
import Phi44.Proofs.S8b.Zstep.ContractTwo
import Phi44.Proofs.S8b.Zstep.FineSymmetry
import Phi44.Proofs.S8b.Zstep.LinkConstant
import Phi44.Proofs.S8b.Zstep.AverageBounds
import Phi44.Proofs.S8b.Zstep.CouplingComparison
import Phi44.Proofs.S8b.Zstep.CumulantInputs
import Phi44.Proofs.S8b.Zstep.CumulantApplication
import Phi44.Proofs.S8b.Zstep.Interpolation

/-! # The step differentiated in the bare mass (paper lines 2181–2248) -/

open Filter MeasureTheory
open scoped Topology ContDiff Interval Matrix

namespace Phi44.Proofs

public theorem bareMassStep_of (h1 : FittedEquation.Stmt) (h2 : OneStep.partA.Stmt)
    (h3 : InterpolatedStep.Stmt) (h4 : PerturbationCumulants.Stmt) (h5 : JContraction.partI.Stmt)
    (h6 : JContraction.partII.Stmt) (h7 : GaussianStepTerms.Stmt) (_h8 : ReferenceSymbols.Stmt)
    (h9 : ReferenceTotals.partRef.Stmt) (h10 : ReferenceTotals.partEnergy.Stmt)
    (_h11 : EnergyExpansion.Stmt) (h12 : FlowDomain.Stmt) (h13 : FlowBareDerivative.Stmt)
    (h14 : FlowGaussianAverages.Stmt) (_h15 : TiltedMean.hasDerivWithinAt_family.Stmt)
    (h16 : OneStep.partB.Stmt) : BareMassStep.Stmt := by
  have hFit := zstep_fitted_families_of h1 h2 h9 h14
  have hAbsRef := zstep_reference_data
  have hTot := zstep_reference_totals h9
  obtain ⟨cMove, hcMove, CMove, hCMove, hMoveT⟩ := zstep_massKernel_move hAbsRef
  obtain ⟨cRef, hcRef, CRef, hCRef, hRef⟩ := hAbsRef
  unfold BareMassStep.Stmt
  unfold OneStep.partA.Stmt OneStep.partB.Stmt InterpolatedStep.Stmt PerturbationCumulants.Stmt at *
  filter_upwards [h2, h3, h4, h16, hFit] with ρ h2 h3 h4 h16 hFit
  filter_upwards [h2, h3, h4, h16, hFit] with κ h2 h3 h4 h16 hFit
  filter_upwards [h2, h3, h4, h16, hFit] with δ h2 h3 h4 h16 hFit
  filter_upwards [h2, h3, h4, h16, hFit] with Λ h2 h3 h4 h16 hFit
  unfold JContraction.partI.Stmt JContraction.partII.Stmt
    ReferenceTotals.partEnergy.Stmt at *
  filter_upwards [h2, h3, h4, h5, h6, h10, h16, hFit, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < min cRef cMove / 2 by positivity))]
    with ρ' h2 h3 h4 h5 h6 h10 h16 hFit hρ' hrate
  have hρ' : 0 < ρ' := hρ'
  have hrate : ρ' < min cRef cMove / 2 := hrate
  obtain ⟨Cj, hCj, h5⟩ := h5 ρ' ⟨hρ', le_rfl⟩
  obtain ⟨Cj₂, hCj₂, h6⟩ := h6
  obtain ⟨CEnergy, hCEnergy, h10⟩ := h10
  let B₀ := 8 * (Cj 3 + Cj₂ + 1)
  have heB : ∀ᶠ b : ℕ in atTop, B₀ ≤ (b : ℝ) := by
    obtain ⟨b, hb⟩ := exists_nat_ge B₀
    exact Filter.eventually_atTop.mpr ⟨b, fun n hn => hb.trans (Nat.cast_le.mpr hn)⟩
  filter_upwards [h2, h3, h4, h5, h6, h16, hFit, eventually_ge_atTop (3 : ℕ), heB]
    with b h2 h3 h4 h5 h6 h16 hFit hb hB
  intro _ ho
  have hFit := hFit ho
  obtain ⟨C₀, hC₀, h2⟩ := h2 ho
  have h3 := h3 ho
  have h4 := h4 ho
  have h5 := h5 ho
  obtain ⟨Cj', hCj', h6⟩ := h6 ho
  have h16 := h16 ho
  filter_upwards [h2, h3, h4, h16, hFit, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with θ h2 h3 h4 h16 hFit hθ
  filter_upwards [h2, h3, h4, h16, hFit] with Λ' h2 h3 h4 h16 hFit
  filter_upwards [h2, h3, h4, h16, hFit] with ς h2 h3 h4 h16 hFit
  intro Q _ hQ
  obtain ⟨CHigh, hCHigh, h2⟩ := h2 Q hQ
  have h3 := h3 Q hQ
  obtain ⟨CCum, hCCum, h4⟩ := h4 Q hQ
  have h16 := h16 Q hQ
  have hFit := hFit Q hQ
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  intro A hA
  obtain ⟨CAStep, hCAStep, h2⟩ := h2 K hK A hA
  obtain ⟨CACum, hCACum, h4⟩ := h4 A hA
  have h16 := h16 K hK A hA
  have hFit := hFit K hK A hA
  clear * - ρ κ δ Λ ρ' b θ Λ' ς Q K A hb ho hθ hQ hK hA hρ' hrate hB B₀
    h2 h3 h4 h5 h6 h7 h10 h12 h13 h14 h16 hFit hTot hRef hMoveT CRef hCRef cRef
    cMove CMove hCMove C₀ hC₀ CAStep hCAStep CHigh hCHigh Cj Cj₂ hCj hCj₂ CEnergy hCEnergy
    CCum hCCum CACum hCACum
  let W := (2 * (1 - Real.exp (-(ρ' / 2)))⁻¹) ^ 4
  let W₂ := (2 * (1 - Real.exp (-ρ'))⁻¹) ^ 4
  let Bβ := 27 * (CCum ^ 3 * (2 * Real.exp (CRef / 2) * W₂) * W ^ 2)
  have hBβ : 0 ≤ Bβ := by dsimp [Bβ, W, W₂]; positivity
  let CFine := ς ^ 2 * K ^ 2 + 2 * W * K ^ 3
  have hCFine : 0 ≤ CFine := by dsimp [CFine, W]; positivity
  let WT := CRef * W
  let CS := zstepRemainderFactor ρ' CRef A CCum CACum (Cj 3) CMove WT
  let C₂ := 2 * CS
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hWT : 0 ≤ WT := by dsimp only [WT, W]; positivity
  have hCS : 0 < CS := zstep_remainder_factor_pos hCRef.le hA₀ hCCum.le hCACum.le
    (hCj 3).le hCMove.le hWT
  refine ⟨C₂, mul_pos (by norm_num) hCS, ?_⟩
  filter_upwards [h2, h16, hFit, eventually_ge_atTop (1 : ℝ)] with K' h2 h16 hFit hK'
  have hK'₀ : 0 < K' := zero_lt_one.trans_le hK'
  obtain ⟨CStep, hCStep, h2⟩ := h2
  obtain ⟨CB, hCB, h16⟩ := h16
  have h3 := h3 K hK A hA K' hK'₀
  have h4 := h4 K hK K' hK'₀
  let W₁ := (2 * (1 - Real.exp (-(ρ' / 4)))⁻¹) ^ 4
  let CEnd := 1 + 2 * (2 / ρ') ^ 2 + 9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * (CFine + 2 * CHigh)
  let Dν := 2 * CAStep + C₀ * K'
  let CR := zstepRatioFactor ρ' CRef A CCum CACum (Cj 3) CMove K' Dν
  let C₁ := CEnd + CEnd * K' * (1 + Bβ) + CEnd * (K' + 4 * CS) + CR * (2 + K')
  have hCEnd : 0 < CEnd := by dsimp [CEnd]; positivity
  have hDν₀ : 0 ≤ Dν := by dsimp only [Dν]; positivity
  have hCR : 0 ≤ CR := zstep_ratio_factor_nonneg hCRef.le hA₀ hCCum.le hCACum.le
    (hCj 3).le hCMove.le hK'₀.le hDν₀
  have hC₁ : CEnd ≤ C₁ := by
    have h₁ := mul_nonneg (mul_nonneg hCEnd.le hK'₀.le) (add_nonneg zero_le_one hBβ)
    have h₂ := mul_nonneg hCEnd.le (add_nonneg hK'₀.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCS.le))
    have h₃ := mul_nonneg hCR (add_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK'₀.le)
    exact (le_add_of_nonneg_right h₁).trans
      ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))
  refine ⟨C₁, hCEnd.trans_le hC₁, ?_⟩
  have hbudget : ∀ᶠ g : ℝ in 𝓝[>] 0,
      K' * (2 * g) ≤ 1 ∧ Dν * (2 * g) ≤ 1 ∧ CS * (2 * g) ≤ 1 / 4 ∧
        CEnd * K' * (2 * g) ^ 2 ≤ 1 := by
    have h₁ := zstep_eventually_lt_zero (f := fun g => K' * (2 * g)) (by fun_prop) (by norm_num : K' * (2 * 0) < 1)
    have h₂ := zstep_eventually_lt_zero (f := fun g => Dν * (2 * g)) (by fun_prop) (by norm_num : Dν * (2 * 0) < 1)
    have h₃ := zstep_eventually_lt_zero (f := fun g => CS * (2 * g)) (by fun_prop) (by norm_num : CS * (2 * 0) < 1 / 4)
    have h₄ := zstep_eventually_lt_zero (f := fun g => CEnd * K' * (2 * g) ^ 2) (by fun_prop)
      (by norm_num : CEnd * K' * (2 * 0) ^ 2 < 1)
    filter_upwards [h₁, h₂, h₃, h₄] with g h₁ h₂ h₃ h₄
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩
  have hgcmp : ∀ᶠ g : ℝ in 𝓝[>] 0, (Bβ + CB * (1 + A)) * (2 * g) ≤ 1 / 2 :=
    (zstep_eventually_lt_zero (f := fun g => (Bβ + CB * (1 + A)) * (2 * g))
      (by fun_prop) (by norm_num : (Bβ + CB * (1 + A)) * (2 * 0) < 1 / 2)).mono fun _ h => h.le
  filter_upwards [h2, h3, h4, h16, hFit, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hgcmp, hbudget]
    with g h2 h3 h4 h16 hFit hg hgcmp ⟨hkg, hδg, hCSg, hEndg⟩
  have hg₁ : 2 * g ≤ 1 := by linarith [hg.2]
  have hg : 0 < g := hg.1
  clear * - h2 h3 h4 h5 h6 h7 h10 h12 h13 h14 h16 hFit hρ' hrate ρ κ δ Λ ρ' b θ Λ' ς Q K A K' g
    hb ho hθ hQ hK hA hK' hK'₀ hg hg₁ hgcmp hTot hRef hMoveT CRef hCRef cRef
    cMove CMove C₀ hC₀ CAStep hCAStep CHigh hCHigh Cj Cj₂ hCj hCj₂ hB CEnergy hCEnergy
    CCum hCCum CACum hCACum CFine hCFine C₁ C₂ CB hCB Bβ hBβ W W₂ W₁ CEnd hCEnd hC₁ hkg hδg hCSg hEndg
    CS hCS CR hCR Dν WT hCMove hA₀ hWT hDν₀
  intro M s m hm a ha α β hα hαβ hβ ν r gm hw
  let I := Set.Ioo α β
  let N := levelSide Q b M m
  let N' := levelSide Q b M (m + 1)
  let t := s.sched m
  let t' := s.sched (m + 1)
  let H (u : ℝ) := flowEnergy b Q M u g m
  let H' (u : ℝ) := flowEnergy b Q M u g (m + 1)
  let Hs (u : ℝ) := stepEnergy b Q M u g m
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩
  have hM : m + 1 ≤ M := (Nat.succ_le_of_lt hm).trans s.n_le
  have hNe : Even N := hQ.2.2.1.mul_right _
  have hNe' : Even N' := hQ.2.2.1.mul_right _
  have htθ : t ≤ θ := zstep_stop_sched_le s hm.le
  have htθ' : t' ≤ θ := zstep_stop_sched_le s (Nat.succ_le_of_lt hm)
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos _, htθ.trans (hθ.2.trans (by norm_num))⟩
  have ht' : t' ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos _, htθ'.trans (hθ.2.trans (by norm_num))⟩
  have hsz : 1 ≤ t * (N : ℝ) ^ 2 := s.one_le_sched_mul_sq hQ (Nat.le_of_succ_le hM)
  have hsz' : 1 ≤ t' * (N' : ℝ) ^ 2 := s.one_le_sched_mul_sq hQ hM
  have hms : t' = (b : ℝ) ^ 2 * t := s.sched_succ (NeZero.ne b) m
  have hwin (l : ℝ) (hl : l ∈ I) : InWindow b m N cst t K K' g a (H l) (ν l) (r l) (gm l) :=
    (zstep_window_flow hM).mp (hw l hl).2
  have hcoords (l : ℝ) (hl : l ∈ I) := (hwin l hl).2.2.1
  have hgml (l : ℝ) (hl : l ∈ I) : 0 < gm l ∧ gm l ≤ 2 * g :=
    ⟨(hwin l hl).2.2.2.2.1, (hwin l hl).2.2.2.2.2.1⟩
  have hfine₄ (l : ℝ) (hl : l ∈ I) : DerivBound ρ' 4 (H l) (CFine * gm l) :=
    zstep_window_fourth_bound (hwin l hl) hρ' hK ((hgml l hl).2.trans hg₁)
  obtain ⟨hν, hr, hgm, hνmid, hfineSlope, ν', r', g', hν', hr', hgm', hcoords', hνmid', hcoarseSlope⟩ :=
    hFit M s m hm a ha α β ν r gm hw
  let step l (hl : l ∈ I) := h2 M s m hm (Hs l) (ν l) (r l) (gm l) a ha (hw l hl).1 (hw l hl).2
  have hνdiff (l : ℝ) (hl : l ∈ I) := (step l hl).2.2.2.2.2.2.2 (ν' l) (r' l) (g' l)
    (by simpa only [H', flowEnergy_succ b Q M l g m hM] using hcoords' l hl)
  obtain ⟨htot, hpt, hTotals⟩ := hTot b N hb ho hNe m t ht hsz
  obtain ⟨htot', hpt', hTotals'⟩ := hTot b N' hb ho hNe' (m + 1) t' ht' hsz'
  refine ⟨hν, hr, hgm, ν', r', g', hν', hr', hgm', hcoords', ?_⟩
  intro l hl
  obtain ⟨hD, hFin⟩ := zstep_stepDerivative_domain h13 b Q M hg m hM l ρ' (ν l) t hρ' (hcoords l hl).2.1 ht
  obtain ⟨hD', hFin'⟩ := h13 b Q M l g hg (m + 1) hM
  refine ⟨hD, hD', hFin, hFin' ρ' hρ' (ν' l) (hcoords' l hl).2.1 t' ht', ?_⟩
  let Hd := bareDeriv b m Hs l
  let Hd' := bareDeriv b (m + 1) H' l
  let x := gm l
  let d := ν l
  let d' := ν' l
  let Q₁ := massQuad b m (b * N') d t
  let V₄ := quarticPart b m (b * N') d t x
  let V := stepV b m (b * N') d t (Hs l)
  let μ (u : ℝ) (φ : TorusField N') := conditionalLaw b (interpEnergy b m (b * N') d t (Hs l) u) φ
  let μ₀ (φ : TorusField N') := conditionalLaw b (refQuad b m (b * N') d t) φ
  let βm := betaCoef b m N' d t
  have hμ₀ : μ 0 = μ₀ := by
    have hh : interpEnergy b m (b * N') d t (Hs l) 0 = refQuad b m (b * N') d t := by
      funext φ
      simp only [interpEnergy, zero_mul, add_zero]
    unfold μ μ₀
    rw [hh]
  have hx := (hgml l hl).1
  have hd := (hcoords l hl).2.1
  have hd' := (hcoords' l hl).2.1
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have htFine : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
    refine ⟨ht.1, ?_⟩
    rw [← one_div, le_div_iff₀ (pow_pos hb₀ _), mul_comm, ← hms]
    exact ht'.2
  have hszFine : 1 ≤ t * ((b * N' : ℕ) : ℝ) ^ 2 := by
    simpa only [N, N', levelSide_succ Q b M m hM] using hsz
  obtain ⟨hCum, hFactors⟩ := h4 M s m hm (Hs l) d (r l) x a ha (hw l hl).1 (hw l hl).2
  obtain ⟨hQsm, hV₄sm, hVsm, hRsm⟩ := zstep_perturbation_smooth
    (b := b) (m := m) (ν := d) (t := t) (g := x)
    ((hw l hl).2.2.2.1.1.2.2.1.of_le (by norm_num))
  have hCQ := zstep_pair_cumulant (ρ := ρ') (C := CCum) (μ := μ 0)
    (fun k hk hk' F L hD h₁ h₂ =>
      let h := hCum 2 (by simp) k hk (hk'.trans (by norm_num)) 0 (by simp) F L hD h₁ h₂
      ⟨fun φ => (h.1 φ).2, h.2⟩)
  let Cv (φ : TorusField N') := jointCumulant (μ₀ φ) ![Q₁, V₄]
  have hCv (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      DerivBound (2 * ρ') k Cv (CCum ^ 3 * x) := by
    have hh := (hCQ Q₁ V₄ CCum (CCum * x) hQsm hV₄sm (fun i hi => (hFactors i hi).1)
      (fun i hi => (hFactors i hi).2.2.1)).2.2 k hk hk'
    rw [hμ₀] at hh
    convert hh using 1
    ring
  obtain ⟨hCovC, hCovI, hQWick, hWickTotal'⟩ :=
    zstep_wick_mass (m := m) (x := x) h7 hb ho hNe' hd htFine hszFine hms
  have hCovV (u : TorusSite N') : refCov b (m + 1) N' d t' u u ≤ CRef :=
    zstep_site_variance_le hCRef.le (((hRef b hb ho).1 N' hNe' (m + 1) d hd t' ht').2.2.2.2.2.2.2.1 hsz') u
  have hT' : 1 / 9 ≤ matrixTotal (refInvDerivT b (m + 1) N' d t') := by rw [(hTotals' d hd).1]; exact htot'
  have hWickTotal : matrixTotal (refAvgHessian b (m + 1) N' d t' Cv) =
      1 / 3 * (b : ℝ) ^ 2 * x * βm * matrixTotal (refInvDerivT b (m + 1) N' d t') := by
    rw [(hTotals' d hd).1]
    exact hWickTotal'
  have hβm : |βm| ≤ Bβ :=
    zstep_beta_of_covariance hρ' (pow_nonneg hCCum.le _) hx hCovC hCovV hT' (hCv 2 (by norm_num) (by norm_num))
      hCovI hWickTotal
  have hCouplingExpansion := (h16 M s m hm (Hs l) d (r l) x a ha (hw l hl).1 (hw l hl).2).2.2
    d' (r' l) (g' l) (by simpa only [H', flowEnergy_succ b Q M l g m hM] using hcoords' l hl)
  have hCompare := zstep_coupling_compare hx (hgml l hl).2 ha (hw l hl).1 hBβ hCB.le hβm hg₁ hgcmp hCouplingExpansion
  have hD₁ : 2 * (2 / ρ') ^ 2 ≤ CEnd := by
    dsimp only [CEnd]
    have hn : 0 ≤ 9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * (CFine + 2 * CHigh) := by positivity
    linarith
  have hD₂ : 9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * CFine ≤ CEnd := by
    dsimp only [CEnd]
    have hn : 0 ≤ 9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * (2 * CHigh) := by positivity
    nlinarith only [hn, sq_nonneg (2 / ρ')]
  have hD₂' : 9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * (2 * CHigh) ≤ CEnd := by
    dsimp only [CEnd]
    have hn : 0 ≤ 9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * CFine := by positivity
    nlinarith only [hn, sq_nonneg (2 / ρ')]
  obtain ⟨Df, hDf, hDf'⟩ := hfineSlope l hl d hd
  obtain ⟨Dc, hDc, hDc'⟩ := hcoarseSlope l hl d' hd'
  have hfE (ε : ℝ) (hε : DerivRemainderLE b m (b * N') ρ' d t Hd ε) :
      ((b : ℝ) ^ m)⁻¹ ^ 2 * |deriv ν l| ≤ CEnd * ε ∧
      |zCoord b m ν r l - zCirc b m (b * N') d t Hd| ≤ CEnd * x * ε := by
    have hε₀ := zstep_remainder_nonneg hε
    have hSettings : CoordsSetting b m N 1 t (H l) :=
      ⟨ht, (hcoords l hl).1.2⟩
    have hEst := (h10 b hb ho N hNe m t (H l) hSettings (CFine * x) (by positivity)
      (hfine₄ l hl) d hd).1
    have hh := zstep_flow_endpoint_bounds h14 hb ho hQ.2.2.1 hg (Nat.le_of_succ_le hM) ht
      isOpen_Ioo hν hr hcoords hl hDf htot
      (hDf'.hasDerivAt (Icc_mem_nhds (hνmid l hl).1 (hνmid l hl).2))
      (fun v hv => ⟨(hTotals v hv).1, (hTotals v hv).2.1⟩)
      hρ' hCEnergy.le (show 0 ≤ CFine * x by positivity) hEst ((zstep_remainder_flow hM).mp hε)
    refine ⟨hh.1.trans (mul_le_mul_of_nonneg_right hD₁ hε₀), ?_⟩
    rw [zstep_zCirc_flow hM]
    refine hh.2.trans ?_
    calc
      _ = (9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * CFine) * x * ε := by ring
      _ ≤ CEnd * x * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₂ hx.le) hε₀
  have hcE (ε : ℝ) (hε : DerivRemainderLE b (m + 1) N' ρ' d' t' Hd' ε) :
      ((b : ℝ) ^ (m + 1))⁻¹ ^ 2 * |deriv ν' l| ≤ CEnd * ε ∧
      |zCoord b (m + 1) ν' r' l - zCirc b (m + 1) N' d' t' Hd'| ≤ CEnd * g' l * ε := by
    have hε₀ := zstep_remainder_nonneg hε
    have hg' : 0 < g' l := (half_pos hx).trans_le hCompare.1
    have hSettings : CoordsSetting b (m + 1) N' 1 t' (H' l) := ⟨ht', (hcoords' l hl).1.2⟩
    have hHigh := (step l hl).2.2.1 4 (by simp)
    rw [← flowEnergy_succ b Q M l g m hM] at hHigh
    have hBound : DerivBound ρ' 4 (H' l) (2 * CHigh * g' l) := by
      refine zstep_jet_mono (zstep_jet_rate hHigh (by linarith) (by positivity)) ?_
      nlinarith only [mul_le_mul_of_nonneg_left hCompare.1 hCHigh.le]
    have hEst := (h10 b hb ho N' hNe' (m + 1) t' (H' l) hSettings (2 * CHigh * g' l)
      (by positivity) hBound d' hd').1
    have hh := zstep_flow_endpoint_bounds h14 hb ho hQ.2.2.1 hg hM ht'
      isOpen_Ioo hν' hr' hcoords' hl hDc htot'
      (hDc'.hasDerivAt (Icc_mem_nhds (hνmid' l hl).1 (hνmid' l hl).2))
      (fun v hv => ⟨(hTotals' v hv).1, (hTotals' v hv).2.1⟩)
      hρ' hCEnergy.le (show 0 ≤ 2 * CHigh * g' l by positivity) hEst hε
    refine ⟨hh.1.trans (mul_le_mul_of_nonneg_right hD₁ hε₀), ?_⟩
    refine hh.2.trans ?_
    calc
      _ = (9 * (CEnergy * W₁ ^ 2) * (2 * (2 / ρ') ^ 2) * (2 * CHigh)) * g' l * ε := by ring
      _ ≤ CEnd * g' l * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₂' hg'.le) hε₀
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, ?_⟩
  · have hh := hfE ε hε
    have he := zstep_remainder_nonneg hε
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right hC₁ he),
      hh.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hx.le) he)⟩
  · have hh := hcE ε hε
    have he := zstep_remainder_nonneg hε
    have hg' := (half_pos hx).le.trans hCompare.1
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right hC₁ he),
      hh.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hg') he)⟩
  intro hz hRz
  let z₀ := zCirc b m (b * N') d t Hd
  let Z₀ := zCirc b (m + 1) N' d' t' Hd'
  let z := zCoord b m ν r l
  let Z := zCoord b (m + 1) ν' r' l
  have hfCov (y : TorusSite (b * N')) : refCov b m (b * N') d t y y ≤ CRef :=
    zstep_site_variance_le hCRef.le
      (((hRef b hb ho).1 (b * N') (hNe'.mul_left _) m d hd t ht).2.2.2.2.2.2.2.1 hszFine) y
  have hI : ∀ᶠ u in 𝓝 l, u ∈ I := isOpen_Ioo.mem_nhds hl
  have hEven (φ : TorusField (b * N')) : Hd (-φ) = Hd φ :=
    zstep_bareDeriv_even (hI.mono fun u hu => (hw u hu).2.2.2.1.1.2.2.2.1) φ
  have hTr (a : TorusSite (b * N')) (φ : TorusField (b * N')) :
      Hd (fun x => φ (x + a)) = Hd φ :=
    zstep_bareDeriv_translation (hI.mono fun u hu => (hw u hu).2.2.2.1.1.2.2.2.2.1.1) a φ
  obtain ⟨e₀, hDom⟩ := hFin' ρ' hρ' d' hd' t' ht'
  obtain ⟨_, hDomOld⟩ := hFin' ρ' hρ' d hd t' ht'
  let q : ℝ := (b : ℝ) ^ 2
  have hq : 0 < q := pow_pos hb₀ _
  have hq₁ : 1 ≤ q := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  let μ1 (φ : TorusField N') := conditionalLaw b (Hs l) φ
  have hMeanD (φ : TorusField N') : q * Hd' φ = ∫ ψ, Hd ψ ∂μ 1 φ := by
    have hEq := (zstep_bareDeriv_succ h12 h13 b Q M hg m hM l φ).2
    have he : μ 1 φ = μ1 φ := zstep_interp_one_law (m := m) (ν := d) (t := t) (Hs l) φ
    rw [he]
    change Hd' φ = _ at hEq
    rw [hEq, mul_inv_cancel_left₀ hq.ne']
  let EQ (φ : TorusField N') := ∫ ψ, Q₁ ψ ∂μ 0 φ
  have hEQform : ∃ c : ℝ, ∀ φ, EQ φ =
      1 / 2 * (b : ℝ) ^ 2 * (φ ⬝ᵥ (refInvDerivT b (m + 1) N' d t' *ᵥ φ)) + c := by
    obtain ⟨c, hc⟩ := hQWick
    refine ⟨c, fun φ => ?_⟩
    change (∫ ψ, Q₁ ψ ∂μ 0 φ) = _
    rw [hμ₀]
    exact hc φ
  have h3p := h3 M s m hm (Hs l) d (r l) x a ha (hw l hl).1 (hw l hl).2
  have hx₀ : x ≤ 1 := (hgml l hl).2.trans hg₁
  have hxK : K' * x ≤ 1 := (mul_le_mul_of_nonneg_left (hgml l hl).2 hK'₀.le).trans hkg
  have hδ₂ : |d' - d| ≤ Dν * x ^ 2 :=
    zstep_stiffness_budget hx.le ht.1.le ht.2 hK'₀.le hCAStep.le hC₀.le hxK (hνdiff l hl).1
  have hδx : |d' - d| ≤ x := by
    have h := (mul_le_mul_of_nonneg_left (hgml l hl).2 hDν₀).trans hδg
    exact hδ₂.trans (by nlinarith only [mul_le_mul_of_nonneg_right h hx.le])
  have hTrow (i : TorusSite N') :
      ∑ j, Real.exp (ρ' * torusDist i j) * |refInvDerivT b (m + 1) N' d' t' i j| ≤ WT := by
    apply zstep_mass_row_le hρ' (c := cRef) (by linarith [min_le_left cRef cMove]) hCRef.le _ i
    intro x y
    have hh := ((hRef b hb ho).1 N' hNe' (m + 1) d' hd' t' ht').2.2.2.2.2.1 x y
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hh
  have hTD (i j : TorusSite N') :
      |refInvDerivT b (m + 1) N' d t' i j - refInvDerivT b (m + 1) N' d' t' i j| ≤
        CMove * |d' - d| * env (2 * ρ') 1 ![i, j] := by
    rw [abs_sub_comm]
    exact (hMoveT b N' hb ho hNe' (m + 1) t' ht' d hd d' hd' i j).trans
      (mul_le_mul_of_nonneg_left (zstep_exp_to_env (by linarith [min_le_right cRef cMove]) i j)
        (mul_nonneg hCMove.le (abs_nonneg _)))
  have hCovV' (u : TorusSite N') : refCov b (m + 1) N' d' t' u u ≤ CRef :=
    zstep_site_variance_le hCRef.le (((hRef b hb ho).1 N' hNe' (m + 1) d' hd' t' ht').2.2.2.2.2.2.2.1 hsz') u
  have haA : a ≤ A * x := (hw l hl).1
  have hrsmall : |r l| ≤ K' * x ^ 2 + a := (hw l hl).2.2.2.2.2.2.2.2
  have hH₂ : ContDiff ℝ 2 (Hs l) := (hw l hl).2.2.2.1.1.2.2.1.of_le (by norm_num)
  have hsmallCoarse : CS * x ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (hgml l hl).2 hCS.le).trans hCSg
  have hEndx : CEnd * K' * x ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (hgml l hl).2 2) (by positivity)).trans hEndg
  have hx'₀ : 0 ≤ g' l := (half_pos hx).le.trans hCompare.1
  have hx'₂ : g' l ≤ 2 * x := hCompare.2.trans (by linarith)
  clear * - l m b Q M N' x a d d' t t' Hs Hd Hd' ν ν' r r' gm g' q βm z₀ Z₀ z Z Q₁ V V₄ μ μ₀ EQ Cv
    K' A CRef CMove CCum CACum Cj Cj₂ W W₂ WT CS C₂ C₁ CR Dν CEnd Bβ B₀
    hb hB hCj hCj₂ hK' hK'₀ hA hCEnd hCS hCR hβm hBβ hρ' ρ' hz hRz hx hx₀ hxK
    hd hd' hx'₀ hx'₂ ha haA hrsmall hH₂ hsmallCoarse hEndx
    hfE hcE hCovC hCovI hCovV hCovV' hTrow hTD hδ₂ hδx hT' hTot hRef
    hQsm hV₄sm hVsm hRsm hDom hDomOld hMeanD hEven hTr hfCov hWickTotal
    hms hszFine htFine ht ht' ho hNe' hTotals' htot' hq hq₁ hb₀ h3p h5 h6 hCum hFactors hCQ hCv hμ₀ hEQform
    hWT hCRef hCMove hCCum hCACum
  have hTCum := zstep_triple_cumulant (ρ := ρ') (C := CCum) (μ := μ)
    (fun k hk hk' u hu F L hD h₁ h₂ =>
      (hCum 3 (by simp) k hk (hk'.trans (by norm_num)) u hu F L hD h₁ h₂).2)
  have hInterp (hDg : HasExpGrowthDerivsThrough 0 Hd) (φ : TorusField N') :
      IntervalIntegrable (fun u => (1 - u) * jointCumulant (μ u φ) ![Hd, V, V]) volume 0 1 ∧
        ∫ ψ, Hd ψ ∂μ 1 φ = (∫ ψ, Hd ψ ∂μ 0 φ) - jointCumulant (μ 0 φ) ![Hd, V] +
          ∫ u in (0 : ℝ)..1, (1 - u) * jointCumulant (μ u φ) ![Hd, V, V] := by
    have hh := h3p.2.2.1.2.2 Hd hDg φ
    exact ⟨hh.2.2.2.1.continuousOn_mul (g := fun u => (1 - u : ℝ)) (by fun_prop), hh.2.2.2.2⟩
  have hTransport : ZstepGaussianTransport b N' m d t t' ρ' (Cj 3) (μ 0) := by
    constructor
    intro F ε hε hFg hF₃
    let F₀ (φ : TorusField N') := ∫ ψ, F ψ ∂μ 0 φ
    let J := refJ b m N' d t
    let A₂ := refAvgHessian b m (b * N') d t F
    have h₃ := h3p.2.2.2 3 F hFg
    have h₂ := h3p.2.2.2 2 F
      ⟨hFg.1.of_le (by norm_num), fun k hk => hFg.2 k (hk.trans (by norm_num))⟩
    refine ⟨h₃.2.1.of_le (by simp), ?_, ?_⟩
    · intro φ ys
      rw [show derivEntry 3 F₀ φ ys =
          ∫ ψ, contractJ b m N' d t (derivEntry 3 F ψ) ys ∂μ 0 φ from
        ((h₃.2.2.2 ys).1 φ).2, hμ₀]
      have hme (xs : Fin 3 → TorusSite (b * N')) : Measurable fun φ => derivEntry 3 F φ xs := by
        unfold derivEntry
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => TorusField (b * N')) ℝ
          (fun i => Pi.single (xs i) 1)).continuous.comp (hFg.1.continuous_iteratedFDeriv le_rfl)).measurable
      have hh := ((h5 N' hNe' m d hd t htFine hszFine).2.1 3 le_rfl ε hε).1
        (derivEntry 3 F) hme hF₃ φ ys
      norm_num at hh
      exact hh.2
    · intro i j
      rw [hms]
      have hh := (h₂.2.2.2 ![i, j]).2
      refine ⟨hh.1, ?_⟩
      have havg : refAvgHessian b (m + 1) N' d (q * t) F₀ i j =
          contractJ b m N' d t (refAvgDeriv b m (b * N') d t 2 F) ![i, j] := hh.2
      rw [havg]
      have hf : refAvgDeriv b m (b * N') d t 2 F = fun ys => A₂ (ys 0) (ys 1) := by
        funext ys
        have he : (![ys 0, ys 1] : Fin 2 → TorusSite (b * N')) = ys := by
          funext k
          fin_cases k <;> rfl
        change refAvgDeriv b m (b * N') d t 2 F ys =
          refAvgDeriv b m (b * N') d t 2 F ![ys 0, ys 1]
        rw [he]
      rw [hf]
      exact zstep_contract_two J A₂ i j
  have hPrecTot : 0 ≤ matrixTotal (refCov b m (b * N') d t)⁻¹ := by
    obtain ⟨_, _, hT⟩ := hTot b (b * N') hb ho (hNe'.mul_left _) m t ht hszFine
    rw [(hT d hd).2.1]
    have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
    exact mul_nonneg ht.1.le (inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht.1.le hτ)))
  have hConst := zstep_refJ_constant (b := b) (N := N') (m := m) ho (hRz.2.2.1) hPrecTot
  have hWick' :
      let Cov (φ : TorusField N') := jointCumulant (μ 0 φ) ![Q₁, V₄]
      (∀ i j, Integrable (fun φ => hessian Cov φ i j) (refLaw b (m + 1) N' d t')) ∧
        matrixTotal (refAvgHessian b (m + 1) N' d t' Cov) =
          q * x * βm / 3 * matrixTotal (refInvDerivT b (m + 1) N' d' t') := by
    dsimp only
    rw [hμ₀]
    refine ⟨hCovI, ?_⟩
    have hT_eq : matrixTotal (refInvDerivT b (m + 1) N' d' t') =
        matrixTotal (refInvDerivT b (m + 1) N' d t') :=
      (hTotals' d' hd').1.trans (hTotals' d hd).1.symm
    rw [hT_eq]
    change matrixTotal (refAvgHessian b (m + 1) N' d t' Cv) = _
    rw [hWickTotal]
    unfold q
    ring
  have hbar (ε : ℝ) (hε : DerivRemainderLE b m (b * N') ρ' d t Hd ε) :
      DerivRemainderLE b (m + 1) N' ρ' d' t' Hd'
        ((max Cj₂ (Cj 3) / (b : ℝ) + CS * x) * ε + CS * x * |z₀|) ∧
      |Z₀ - z₀ * (1 - βm * x / 3)| ≤ CR * ((x ^ 2 + a) * |z₀| + x * ε) := by
    have hTdom : 1 / 9 ≤ matrixTotal (refInvDerivT b (m + 1) N' d' t') := by
      rw [(hTotals' d' hd').1]
      exact htot'
    have hRj := zstep_nonquartic_bound hH₂
      (fun i hi => (hFactors i hi).2.1) (fun i hi => (hFactors i hi).2.2.2.1)
    exact zstep_local_point hρ' hx hx₀ ha haA (show 0 ≤ A by linarith) hK' hxK hrsmall
      hCCum.le hCACum.le hCj₂.le (hCj 3).le hCRef.le hCMove.le hWT hδx hδ₂ hEven hTr hfCov
      hCovV hCovV' hDomOld hDom hTdom hTrow hTD hVsm hV₄sm hQsm
      (fun i hi => (hFactors i hi).1) (fun i hi => (hFactors i hi).2.2.1)
      (fun i hi => (hFactors i hi).2.2.2.2) hRj hMeanD hEQform hInterp hCQ hTCum hTransport
      (fun e F hF ht hR => (h6 N' hNe' m d hd t htFine hszFine e F hF ht hR).1) hConst hWick' hε
  have hcb : max Cj₂ (Cj 3) / (b : ℝ) + CS * x ≤ 1 / 2 := by
    have hb' : (0 : ℝ) < b := hb₀
    have hh : max Cj₂ (Cj 3) / (b : ℝ) ≤ 1 / 8 := by
      apply (div_le_iff₀ hb').2
      apply max_le
      · dsimp [B₀] at hB
        linarith [hCj 3]
      · dsimp [B₀] at hB
        linarith
    linarith only [hh, hsmallCoarse]
  have hfinal := zstep_finish_estimates hx hx'₀ hx'₂ ha hz hCEnd.le hK'₀.le hCR hCS.le hcb hEndx hRz
    (fun ε he => (hfE ε he).2) (fun ε he => (hcE ε he).2) hbar
  refine ⟨hfinal.1.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg x) ha)), hfinal.2⟩
  have hgamm : |1 - βm * x / 3| ≤ 1 + Bβ := by
    have h₁ := abs_sub (1 : ℝ) (βm * x / 3)
    rw [abs_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_mul, abs_of_pos hx] at h₁
    have h₂ := mul_le_mul hβm hx₀ hx.le hBβ
    have h₃ := div_le_self (mul_nonneg (abs_nonneg βm) hx.le) (by norm_num : (1 : ℝ) ≤ 3)
    linarith only [h₁, h₂, h₃]
  dsimp only [C₁]
  have hh := mul_le_mul_of_nonneg_left hgamm (mul_nonneg hCEnd.le hK'₀.le)
  linarith only [hh, hCEnd.le]

end Phi44.Proofs
