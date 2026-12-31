module

public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S8b.Shooting
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S8b.Fixed.BranchComparison
import Phi44.Proofs.S8b.Fixed.FlowMassJets
import Phi44.Proofs.S8b.Fixed.WindowEstimates

/-! Proposition 8.17: the flow at a fixed level (paper lines 2398–2445). -/

open Filter Set
open scoped Matrix Topology ContDiff

namespace Phi44.Proofs

open Fixed

private theorem fixed_margin_at_branch {b Q M i : ℕ} [NeZero b] [NeZero Q]
    {θ g l C K' : ℝ} {s : Stop b θ M} {U : Set ℝ}
    {ν r gm : ℕ → ℝ → ℝ}
    (hC : 0 < C) (hK : 2 * C ^ 3 ≤ K')
    (hU : UniqueFlowCoords b Q M θ g s.sched i U)
    (hcoord : IsFlowCoords b Q M θ g s.sched i U ν r gm) (hl : l ∈ U)
    (htuned : ∃ v a G, IsCoords b i (levelSide Q b M i) θ (s.sched i)
      (flowEnergy b Q M l g i) v a G ∧ 0 ≤ G ∧ G ≤ C / (g⁻¹ + i) ∧ |a| ≤ C * G ^ 2) :
    |r i l| ≤ K' * couplingScale g i ^ 2 / 2 := by
  obtain ⟨v, a, G, hco, hG, hG', hr⟩ := htuned
  have he : (ν i l, r i l, gm i l) = (v, a, G) :=
    (hU i le_rfl l hl).unique (hcoord i le_rfl l hl) hco
  have h₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
  change r i l = a at h₁
  rw [h₁]
  exact margin_from_tuning hC hK hG hG' hr

private theorem fixed_branch_readout {b Q M i : ℕ} [NeZero b] [NeZero Q]
    {θ g l K W R Z : ℝ} {cst : AdmConstants} {s : Stop b θ M}
    (P : ShootingBranch b Q M s i g l cst K W R Z) (hR : 0 ≤ R)
    {U : Set ℝ} (hU : U ∈ 𝓝 l) {ν r gm : ℕ → ℝ → ℝ}
    (hc : IsFlowCoords b Q M θ g s.sched i U ν r gm) :
    ν i l = P.stiffness i l ∧ gm i l = P.coupling i l ∧
      zCoord b i (ν i) (r i) l = zCoord b i (P.stiffness i) (P.remainder i) l :=
  flowCoords_point_eq (flowCoords_eventually_eq_at_level le_rfl le_rfl rfl hU
    (isOpen_Ioo.mem_nhds (P.near l (by simpa only [sub_self, abs_zero] using hR)))
    (isOpen_Ioo.mem_nhds (P.near l (by simpa only [sub_self, abs_zero] using hR)))
    P.unique hc P.coords)

/-- The fixed-level coordinates obey a common modulus, uniform in the
depth and both stops. -/
public theorem fixedLevelFlow_of (h1 : Phi44.TunedMass.Stmt) (h2 : Phi44.Shooting.Stmt)
    (h3 : Phi44.FittedEquation.Stmt) (h4 : Phi44.ReferenceSymbols.Stmt)
    (h5 : Phi44.EnergyExpansion.Stmt) (h6 : Phi44.InterpolatedStep.Stmt)
    (h7 : Phi44.CumulantBounds.LargeBase.Stmt) (h8 : Phi44.JointCumulant.DerivCoarse.Stmt)
    (h9 : Phi44.TiltedMean.hasDerivWithinAt_family.Stmt) (h10 : Phi44.JointCumulant.hasDerivWithinAt_family.Stmt)
    (_h11 : Phi44.FlowBareDerivative.Stmt) (h12 : Phi44.FlowGaussianAverages.Stmt)
    (_h13 : Phi44.BlockPoincare.Stmt) (h14 : Phi44.GaussianReference.Stmt) : Phi44.FixedLevelFlow.Stmt := by
  classical
  have hjet := flow_mass_jet_bounds h6 h7 h8 h9 h10
  have hwin := fixed_window_estimates h3 h5 h14 h12
  unfold TunedMass.Stmt at h1
  unfold Shooting.Stmt at h2
  obtain ⟨ϱ, htune, hshoot, hjet⟩ := (h1.and (h2.and hjet)).exists
  obtain ⟨κ, htune, hshoot, hjet⟩ := (htune.and (hshoot.and hjet)).exists
  obtain ⟨δ, htune, hshoot, hjet⟩ := (htune.and (hshoot.and hjet)).exists
  obtain ⟨Λ, htune, hshoot, hjet⟩ := (htune.and (hshoot.and hjet)).exists
  obtain ⟨ρ, htune, hshoot, hjet, hwin, hρ⟩ := (htune.and (hshoot.and (hjet.and (hwin.and
    (show ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ from self_mem_nhdsWithin))))).exists
  unfold FixedLevelFlow.Stmt
  filter_upwards [htune, hshoot, hjet, hwin, eventually_ge_atTop (3 : ℕ)] with b htune hshoot hjet hwin hb
  intro _ ho
  filter_upwards [htune ho, hshoot ho, hjet ho, hwin ho,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ htune hshoot hjet hwin hθ
  intro Q _ hQ
  obtain ⟨Λ', htune, hshoot, hjet⟩ := (htune.and (hshoot.and hjet)).exists
  obtain ⟨ς, htune, hshoot, hjet⟩ := (htune.and (hshoot.and hjet)).exists
  obtain ⟨K, htune, hshoot, hK⟩ :=
    ((htune Q hQ).and ((hshoot Q hQ).and (eventually_gt_atTop (0 : ℝ)))).exists
  let cst : AdmConstants := ⟨ϱ, ρ, κ * δ, δ, Λ, Λ', ς, θ⟩
  obtain ⟨_, _, CT, hCT, htune⟩ := htune
  obtain ⟨cS, hcS, CS, hCS, T, _, hshoot⟩ := hshoot
  filter_upwards [htune, eventually_ge_atTop (max 0 (T 0))] with Cbar htune hCbar
  have hCbar₀ : 0 ≤ Cbar := (le_max_left _ _).trans hCbar
  filter_upwards [htune, hshoot 0 le_rfl Cbar ((le_max_right _ _).trans hCbar),
    eventually_ge_atTop (max 1 (2 * CT ^ 3))] with K' htune hshoot hK'
  have hK'₀ : 0 < K' := zero_lt_one.trans_le ((le_max_left _ _).trans hK')
  let W := 2 * K' / cS ^ 2
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨E, hE, hwin⟩ := hwin cst rfl rfl K hK W hW
  let g₀ := (1 / 4 : ℝ) / (Cbar + 1)
  have hg₀ : 0 < g₀ := by dsimp [g₀]; positivity
  filter_upwards [htune, hshoot, hwin, hjet Q hQ K hK W hW, Ioo_mem_nhdsGT hg₀]
    with g htune hshoot hwin hjet hg
  have hband : Cbar * g ≤ 1 / 4 := by
    have hh := (le_div_iff₀ (show 0 < Cbar + 1 by positivity)).mp hg.2.le
    linarith only [hh, hg.1.le]
  have hgpos : 0 < g := hg.1
  intro i
  obtain ⟨J, hJ, hjet⟩ := hjet i
  let R := K' * couplingScale g i ^ 2 / (2 * (2 * ((b : ℝ) ^ i) ^ 2 * CS))
  have hR : 0 < R := by
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
    dsimp [R, couplingScale]
    positivity
  obtain ⟨modulus, hmodulus, hlim, hcompare⟩ := compare_branches gaussianReferenceAlias h4 h14 h12
    flowDomain firstObservationPosteriorSite hb ho hQ hθ.2.le hg.1 hρ hR hCS hE.le hJ
    (fun M hm => hwin Q M i hQ.2.2.1 hm) hjet
  refine ⟨modulus, hmodulus, hlim, ?_⟩
  have get (M : ℕ) (s : Stop b θ M) (hi : i ≤ s.n) {l : ℝ}
      (hl : IsStopMass b Q M θ g s.n s.θ' Cbar K' l) :
      Nonempty (ShootingBranch b Q M s i g l cst K W R CS) := by
    obtain ⟨α, β, α', β', hαβ, hα', hβ', hWall, hU, hshoot'⟩ := hshoot M s i hi
    obtain ⟨ν, r, gm, hcoords⟩ := hU.exists_isFlowCoords
    obtain ⟨hreg, hmono, himage, hbounds⟩ := hshoot' ν r gm hcoords
    have hWall_l : l ∈ Icc α β := hWall ▸ wall_at_earlier_level hi hl
    have hOpen_l : l ∈ Ioo α' β' :=
      ⟨hα'.trans_le hWall_l.1, hWall_l.2.trans_lt hβ'⟩
    have htuned : ∃ v a G, IsCoords b i (levelSide Q b M i) θ (s.sched i)
        (flowEnergy b Q M l g i) v a G ∧ 0 ≤ G ∧ G ≤ CT / (g⁻¹ + i) ∧ |a| ≤ CT * G ^ 2 := by
      obtain ⟨a, z, ha, hz, hU', htune'⟩ := (htune M s).2 l hl
      obtain ⟨ν', r', gm', hco'⟩ := hU'.exists_isFlowCoords
      have hh := (htune' ν' r' gm' hco').2.2.2.2 i hi
      have hg₀ := (htune' ν' r' gm' hco').1 i hi |>.2.2.2 l ⟨ha, hz⟩ |>.2.2.2.2.1
      exact ⟨ν' i l, r' i l, gm' i l, hco' i hi l ⟨ha, hz⟩, hg₀.le, hh.2.2.2.2.1, hh.2.2.1⟩
    have hmargin := fixed_margin_at_branch hCT ((le_max_right _ _).trans hK')
      hU hcoords hOpen_l htuned
    have hder (a : ℝ) (ha : a ∈ Icc α β) :
        0 ≤ deriv (r i) a ∧ deriv (r i) a ≤ 2 * ((b : ℝ) ^ i) ^ 2 * CS := by
      have hh := (hbounds a ha).2.2 i le_rfl
      have hz : 0 ≤ zCoord b i (ν i) (r i) a := (show 0 ≤ cS * (1 + g * i) ^ (-(1 / 3 : ℝ)) by
        have hbase : 0 ≤ (1 : ℝ) + g * i := by positivity
        exact mul_nonneg hcS.le (Real.rpow_nonneg hbase _)).trans hh.2.2.1
      exact ⟨(mul_nonneg (by positivity) hz).trans hh.2.2.2.2.1,
        hh.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hh.2.2.2.1 (by positivity))⟩
    have hz : 0 ≤ zCoord b i (ν i) (r i) l ∧ zCoord b i (ν i) (r i) l ≤ CS := by
      have hh := (hbounds l hWall_l).2.2 i le_rfl
      exact ⟨(mul_nonneg hcS.le (Real.rpow_nonneg (by positivity) _)).trans hh.2.2.1, hh.2.2.2.1⟩
    exact shooting_branch_of hCS hθ.2.le hband hi hl hα' hβ' hWall hU hcoords
      ⟨(hreg i le_rfl).1, (hreg i le_rfl).2.1⟩
      (fun m hm a ha => by simpa only [cst, W, zero_mul] using (hreg m hm).2.2.2 a ha)
      hmono (by simpa only [zero_mul, neg_zero, zero_sub, neg_mul] using himage) hmargin hder hz
  intro M s s' hi hi' l l' hl hl' U hU U' hU' ν r gm ν' r' gm' hc hc'
  obtain ⟨P⟩ := get M s hi hl
  obtain ⟨P'⟩ := get M s' hi' hl'
  obtain ⟨hv, hg, hz⟩ := fixed_branch_readout P hR.le hU hc
  obtain ⟨hv', hg', hz'⟩ := fixed_branch_readout P' hR.le hU' hc'
  rw [hv, hv', hg, hg', hz, hz']
  exact hcompare M s s' hi hi' P P'

end Phi44.Proofs
