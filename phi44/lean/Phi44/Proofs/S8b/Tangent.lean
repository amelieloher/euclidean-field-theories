module

public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Shooting
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.BareMassStep
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Statements.Foundations.P1.LatticeGreen
import Phi44.Proofs.S8b.Tangent.RegularStop
import Phi44.Proofs.S8b.Tangent.RatioStep
import Phi44.Proofs.S8b.Tangent.Covariance
import Phi44.Proofs.S8b.Tangent.Averages
import Phi44.Proofs.S8b.Tangent.Slope
import Phi44.Proofs.S8b.Tangent.MassValue
import Phi44.Proofs.S8b.Tangent.Matched
import Phi44.Proofs.S8b.Tangent.Chain
import Phi44.Proofs.S8b.Tangent.Distances
import Phi44.Proofs.S8b.Shoot.EntryScalars
import Phi44.Proofs.S8b.Shoot.Running
import Phi44.Proofs.S8b.Shoot.StopGeometry
import Phi44.Proofs.S8b.Zstep.WindowBounds
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Proposition 8.16, moving the stop, paper lines 2357–2394. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology ContDiff Matrix

private theorem tangent_zero_sched {b M : ℕ} [NeZero b] {θ : ℝ}
    (s : Stop b θ M) : s.sched 0 = s.θ' * (((b : ℝ) ^ s.n) ^ 2)⁻¹ := by
  unfold Stop.sched
  rw [Nat.cast_zero, zero_sub, mul_neg, zpow_neg,
    show (2 : ℤ) * (s.n : ℤ) = ((2 * s.n : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, Nat.mul_comm, pow_mul]

private theorem tangent_band_inside {b Q M : ℕ} [NeZero b] [NeZero Q] {θ g A K' l : ℝ}
    (s : Stop b θ M) (hθ : θ ≤ 1 / 4) (hA : A * g ≤ 1 / 4)
    (hl : IsStopMass b Q M θ g s.n s.θ' A K' l) : l ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl.1.1
  have ht := shooting_sched_mem s (Nat.zero_le s.n)
  rw [← Stop.sched_eq b s 0] at hl₁ hl₂
  exact shooting_entry_band_inside ht.1.le (ht.2.trans hθ) hA
    ⟨by linarith only [hl₁], by linarith only [hl₂]⟩

/-- Moving a stop preserves a continuously differentiable tuning map,
with the comparison estimates of Proposition 8.16. -/
public theorem movingStop_of (h1 : Phi44.TunedMass.Stmt) (h2 : Phi44.Shooting.Stmt)
    (_h3 : Phi44.FittedEquation.Stmt) (h4 : Phi44.ReferenceTotals.partRef.Stmt)
    (h5 : Phi44.ReferenceTotals.partEnergy.Stmt) (h6 : Phi44.ReferenceSymbols.Stmt)
    (h7 : Phi44.OneStep.Stmt) (h8 : Phi44.BareMassStep.Stmt)
    (h9 : Phi44.FlowGaussianAverages.Stmt) (h10 : Phi44.FirstObservationPosterior.site.Stmt)
    (h11 : Phi44.LatticeGreenFunction.Stmt) (_h12 : Phi44.EnergyExpansion.Stmt) :
    Phi44.MovingStop.Stmt := by
  classical
  have h4' := h4
  obtain ⟨cR, hcR, CR, hCR, hRef⟩ := h4'
  obtain ⟨CV, hCV, hCov⟩ := tangent_covariance_bounds h6
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have hsetup : ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), MovingStop.Stmt := by
    filter_upwards [h1, h2, shooting_step_application h7 h8] with ϱ hTune hShoot hStep
    filter_upwards [hTune, hShoot, hStep] with κ hTune hShoot hStep
    filter_upwards [hTune, hShoot, hStep] with δ hTune hShoot hStep
    filter_upwards [hTune, hShoot, hStep] with L hTune hShoot hStep
    filter_upwards [hTune, hShoot, hStep, h5, hpos] with ϱ' hTune hShoot hStep hEnergy hϱ'
    obtain ⟨CE, hCE, hEnergy⟩ := hEnergy
    filter_upwards [hTune, hShoot, hStep, eventually_ge_atTop (3 : ℕ)] with b hTune hShoot hStep hb
    intro ib ho
    have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    filter_upwards [hTune ho, hShoot ho, hStep ho, tangent_precision_small hcR hCR.le, hpos]
      with θ hTune hShoot hStep hprec hθ₀
    obtain ⟨hθ, hprec⟩ := hprec
    have hθ₁ : θ ≤ 1 := hθ.trans (by norm_num)
    have hθ₄ : θ ≤ 1 / 4 := hθ.trans (by norm_num)
    intro Q iQ hQ
    obtain ⟨L', hTune, hShoot, hStep⟩ := (hTune.and (hShoot.and hStep)).exists
    obtain ⟨ς, hTune, hShoot, hStep⟩ := (hTune.and (hShoot.and hStep)).exists
    obtain ⟨K, hTune, hShoot, hStep⟩ := ((hTune Q hQ).and ((hShoot Q hQ).and (hStep Q hQ))).exists
    obtain ⟨_, _, CT, hCT, hTune⟩ := hTune
    obtain ⟨c, hc, _, _, T, _, hShoot⟩ := hShoot
    obtain ⟨hK, hStep⟩ := hStep
    obtain ⟨CM, _, C₂, _, hStep⟩ := hStep 1 le_rfl
    let cst : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, L, L', ς, θ⟩
    let W := ς ^ 2 * K ^ 2 + 2 * (2 * (1 - Real.exp (-(ϱ' / 2)))⁻¹) ^ 4 * K ^ 3
    have hW : 0 ≤ W := by dsimp [W]; positivity
    let lo := θ / (b : ℝ) ^ 2
    have hlo : 0 < lo := div_pos hθ₀ (sq_pos_of_pos hb₀)
    let EM := (CV / lo ^ 2 * Real.exp ((CV / lo) / 2) * convexExpMass ϱ' ^ 3) * W
    let EN := CE * W
    let B := convexExpMass (ϱ' / 2) ^ 2
    let J := convexExpMass (ϱ' / 2) * ((4 / ϱ') ^ 2 * convexExpMass (ϱ' / 4))
    let E := EM * B + 2 * (EM * J + 9 * CR * (EM * B)) * (EN * B)
    have hEM : 0 ≤ EM := by
      have := (convexExpMass_pos hϱ').le
      dsimp [EM]
      positivity
    have hEN : 0 ≤ EN := mul_nonneg hCE.le hW
    have hE : 0 ≤ E := by
      have hB : 0 ≤ B := sq_nonneg _
      have hJ : 0 ≤ J := mul_nonneg (convexExpMass_pos (by positivity : 0 < ϱ' / 2)).le
        (mul_nonneg (sq_nonneg _) (convexExpMass_pos (by positivity : 0 < ϱ' / 4)).le)
      dsimp [E]
      positivity
    let Ddist := 2 / c
    let Dmatch := CT ^ 3 / (c / 4)
    have hDdist : 0 ≤ Ddist := by dsimp [Ddist]; positivity
    have hDmatch : 0 ≤ Dmatch := by dsimp [Dmatch]; positivity
    have hTuneHalf := (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually hTune
    filter_upwards [hTune, hTuneHalf, eventually_ge_atTop (T 0), eventually_gt_atTop (0 : ℝ)]
      with Cbar hTune hTuneHalf hCbar hCbar₀
    obtain ⟨Vmass, hVmass, hValue⟩ := tangent_mass_value h6 h10 h11 hCbar₀.le
      (show 0 ≤ 4 * CT by positivity)
    have hStep' := (tendsto_id.const_mul_atTop hCT).eventually hStep
    filter_upwards [hTune, hTuneHalf, hShoot 0 le_rfl Cbar hCbar, hStep', eventually_gt_atTop (CT ^ 3)]
      with K' hTune hTuneHalf hShoot hStep hK'
    obtain ⟨_, DS, hDS, hStep⟩ := hStep
    let D := DS + DS / 3
    have hD : 0 ≤ D := by dsimp [D]; positivity
    let Lq := D + 2 * (CT + D) ^ 2 + 2 * CT ^ 2 / 3
    have hLq : 0 ≤ Lq := by dsimp [Lq]; positivity
    let Dq := 2 * (Lq * CT)
    have hDq : 0 ≤ Dq := by dsimp [Dq]; positivity
    let C := 1 + 9 * E + Dq + Vmass + 2 * (Ddist + Dmatch) + Dmatch + Ddist
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    filter_upwards [hTune, hTuneHalf, hShoot, hStep, hpos,
      shooting_eventually_mul_le (D := 2) (by norm_num) (show (0 : ℝ) < 1 by norm_num),
      shooting_eventually_mul_le hCbar₀.le (show (0 : ℝ) < 1 / 4 by norm_num),
      shooting_eventually_mul_le (D := 18 * E) (by positivity) (show (0 : ℝ) < 1 by norm_num),
      shooting_eventually_mul_le (D := 2 * (CT + D)) (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num),
      shooting_eventually_mul_le (D := 2 * (Lq * CT)) (by positivity) (show (0 : ℝ) < 1 by norm_num),
      shooting_eventually_mul_le (D := 2 * CE * (W + 2 * CT)) (by positivity)
        (show (0 : ℝ) < 1 / 4 by norm_num)]
      with g hTune hTuneHalf hShoot hStep hg hg₁ hbandSmall hderSmall hqSmall hqSmall' hfitSmall
    have hgb : g ≤ 1 := by linarith only [hg, hg₁]
    let I := Icc lo θ
    have hue (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) :
        ∀ u ∈ I, ∃! q, IsStopMass b Q M θ g n u Cbar K' q :=
      fun u hu => (hTune M ⟨n,u,hb,ho,hθ₀,hn,hnM,hu.1,hu.2⟩).1
    have hpoint (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) (Λ : ℝ → ℝ)
        (hΛ : ∀ u ∈ I, IsStopMass b Q M θ g n u Cbar K' (Λ u))
        (t : ℝ) (ht : t ∈ I) :
        ContDiffWithinAt ℝ 1 Λ I t ∧
        |derivWithin Λ I t| ≤ Ddist * (((b : ℝ) ^ n) ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
        (∀ S ∈ 𝓝 (Λ t), ∀ ν r G : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g (schedAt b n t) n S ν r G →
          (∀ i ≤ n, 0 ≤ G i (Λ t)) ∧
          |derivWithin Λ I t * (((b : ℝ) ^ n) ^ 2 * zCoord b n (ν n) (r n) (Λ t)) - 1| ≤
              9 * E * G n (Λ t) ∧
          ∀ i ≤ n, |zCoord b n (ν n) (r n) (Λ t) * G i (Λ t) ^ (1 / 3 : ℝ) /
            (zCoord b i (ν i) (r i) (Λ t) * G n (Λ t) ^ (1 / 3 : ℝ)) - 1| ≤ Dq * G i (Λ t)) ∧
        |Λ t + 3 * g * latticeGreen 0| ≤ Vmass * (g ^ 2 + (((b : ℝ) ^ n) ^ 2)⁻¹) := by
      let s : Stop b θ M := ⟨n,t,hb,ho,hθ₀,hn,hnM,ht.1,ht.2⟩
      let l := Λ t
      have hl := hΛ t ht
      have hband := tangent_band_margin hg hCbar₀ (hue M n hn hnM t ht) (hTuneHalf M s).1.exists hl
      have hl' := tangent_band_inside s hθ₄ hbandSmall hl
      obtain ⟨α, β, hα, hβ, hu, hTuneData⟩ := (hTune M s).2 l hl
      have hlS : l ∈ Ioo α β := ⟨hα,hβ⟩
      have hS := Ioo_mem_nhds hα hβ
      obtain ⟨ν,r,G,hco⟩ := hu.exists_isFlowCoords
      obtain ⟨hw, hν₀, _, _, hTD⟩ := hTuneData ν r G hco
      have hWl (m : ℕ) (hm : m ≤ n) := (hw m hm).2.2.2 l hlS
      have hG₀ (m : ℕ) (hm : m ≤ n) : 0 < G m l := (hWl m hm).2.2.2.2.1
      have hGg (m : ℕ) (hm : m ≤ n) : G m l ≤ 2 * g := (hWl m hm).2.2.2.2.2.1
      have hG₁ (m : ℕ) (hm : m ≤ n) : G m l ≤ 1 := (hGg m hm).trans hg₁
      have hνint (m : ℕ) (hm : m ≤ n) : ν m l ∈ Ioo (1 / 2 : ℝ) 2 := by
        obtain ⟨ha,hb⟩ := abs_le.mp (hWl m hm).2.2.2.2.2.2.1
        exact ⟨by linarith only [ha], by linarith only [hb]⟩
      have hr (m : ℕ) (hm : m ≤ n) : |r m l| ≤ CT * G m l ^ 2 := (hTD m hm).2.2.1
      have hrwall (m : ℕ) (hm : m ≤ n) : |r m l| < K' * couplingScale g m ^ 2 := by
        have hcap : G m l ≤ CT * couplingScale g m := (hTD m hm).2.2.2.2.1
        have hscale : 0 < couplingScale g m := by unfold couplingScale; positivity
        have hh := pow_le_pow_left₀ (hG₀ m hm).le hcap 2
        refine (hr m hm).trans_lt ((mul_le_mul_of_nonneg_left hh hCT.le).trans_lt ?_)
        rw [mul_pow, ← mul_assoc, show CT * CT ^ 2 = CT ^ 3 by ring]
        exact mul_lt_mul_of_pos_right hK' (sq_pos_of_pos hscale)
      have hjet (m : ℕ) (hm : m ≤ n) :
          DerivBound ϱ' 4 (flowEnergy b Q M l g m) (W * G m l) :=
        zstep_window_fourth_bound (hWl m hm) hϱ' hK (hG₁ m hm)
      have href (m : ℕ) (hm : m ≤ n) :=
        hRef b hb ho (levelSide Q b M m) (shooting_levelSide_even hQ.2.2.1) m (ν m l)
          (Ioo_subset_Icc_self (hνint m hm)) (s.sched m)
          ⟨s.sched_pos m, (shooting_sched_mem s hm).2.trans hθ₁⟩
          (s.one_le_sched_mul_sq hQ (hm.trans hnM))
      have henergy (m : ℕ) (hm : m ≤ n) := by
        have hs := (hco m hm l hlS).1
        exact hEnergy b hb ho (levelSide Q b M m) (shooting_levelSide_even hQ.2.2.1) m (s.sched m)
          (flowEnergy b Q M l g m) ⟨⟨hs.1.1,hs.1.2.trans hθ₁⟩,hs.2⟩
          (W * G m l) (mul_nonneg hW (hG₀ m hm).le) (hjet m hm)
          (ν m l) (Ioo_subset_Icc_self (hνint m hm))
      have hshape (m : ℕ) (hm : m ≤ n) :
          ∃ d, 1 / 2 ≤ d ∧ HasDerivAt
            (coordPsi b m (levelSide Q b M m) (s.sched m) (flowEnergy b Q M l g m)) d (ν m l) := by
        obtain ⟨d, hder, hbd⟩ := (henergy m hm).2
        have hT := (href m hm).2.2.2.2.1
        have hτ := tau_mem_Icc hb m
        have hden : 1 ≤ 1 + s.sched m * tau b m := le_add_of_nonneg_right
          (mul_nonneg (s.sched_pos m).le hτ.1)
        have hq : ((1 + s.sched m * tau b m)⁻¹) ^ 2 ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hden)
        have hzero := (hco m hm l hlS).2.2.2.2.2.1
        have htotal : |matrixTotal (coordB b m (levelSide Q b M m) (s.sched m)
            (flowEnergy b Q M l g m) (ν m l))| ≤ 2 * CT * G m l := by
          have hv : 0 ≤ ν m l := by linarith only [(hνint m hm).1]
          rw [← hzero, hT, abs_mul, abs_mul, abs_of_nonneg hv,
            abs_of_nonneg (sq_nonneg ((1 + s.sched m * tau b m)⁻¹))]
          have hh := mul_le_mul (hνint m hm).2.le (hr m hm) (abs_nonneg _) (by norm_num)
          refine (mul_le_of_le_one_right (mul_nonneg hv (abs_nonneg _)) hq).trans (hh.trans ?_)
          have hsq : G m l ^ 2 ≤ G m l := by
            nlinarith only [mul_nonneg (hG₀ m hm).le (sub_nonneg.mpr (hG₁ m hm))]
          nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * CT by positivity)]
        have hfit : |d + secondMoment (refInvDerivNu b m (levelSide Q b M m) (ν m l) (s.sched m))| ≤ 1 / 4 := by
          refine hbd.trans ?_
          calc
            _ ≤ CE * ((W + 2 * CT) * G m l) := mul_le_mul_of_nonneg_left
              ((add_le_add (le_refl (W * G m l)) htotal).trans_eq (by ring)) hCE.le
            _ ≤ CE * ((W + 2 * CT) * (2 * g)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hGg m hm) (by positivity)) hCE.le
            _ ≤ _ := by nlinarith only [hfitSmall]
        have hpre := (href m hm).2.2.2.2.2.2.2.2.1
        have hpre' := hprec (s.sched m) (levelSide Q b M m) (shooting_sched_mem s hm)
          (Nat.cast_pos.mpr (NeZero.pos _)) (s.one_le_sched_mul_sq hQ (hm.trans hnM))
        exact ⟨d, tangent_fitted_slope hb ⟨s.sched_pos m, (shooting_sched_mem s hm).2.trans hθ⟩
          (hpre.trans hpre') hfit, hder⟩
      choose d hd hd' using hshape
      let d' (m : ℕ) : ℝ := if h : m ≤ n then d m h else 0
      have hd₀ (m : ℕ) (hm : m ≤ n) : 1 / 2 ≤ d' m := by simpa [d',hm] using hd m hm
      have hd₁ (m : ℕ) (hm : m ≤ n) :
          HasDerivAt (coordPsi b m (levelSide Q b M m) (s.sched m) (flowEnergy b Q M l g m))
            (d' m) (ν m l) := by
        simpa [d',hm] using hd' m hm
      obtain ⟨a, e, a', e', ha, haa, hee, hWall, hu', hSData⟩ := hShoot M s n le_rfl
      have hlI : l ∈ Icc a e := hWall ▸ hl.1
      have hsub : Icc a e ⊆ Ioo a' e' := fun u hu => ⟨haa.trans_le hu.1,hu.2.trans_lt hee⟩
      have hS' := Ioo_mem_nhds (hsub hlI).1 (hsub hlI).2
      obtain ⟨v,r',G',hc'⟩ := hu'.exists_isFlowCoords
      have hlaunch := (hSData v r' G' hc').2.2.2 l hlI
      have htransfer (m : ℕ) (hm : m ≤ n) :=
        tangent_coordinate_germ hS hS' hu hco hc' hm
      have hzlower (m : ℕ) (hm : m ≤ n) :
          c * (1 + g * m) ^ (-(1 / 3 : ℝ)) ≤ zCoord b m (ν m) (r m) l := by
        rw [(htransfer m hm).2.2.2]
        exact (hlaunch.2.2 m hm).2.2.1
      have hz (m : ℕ) (hm : m ≤ n) : 0 < zCoord b m (ν m) (r m) l :=
        (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).trans_le (hzlower m hm)
      have hrd : 0 < deriv (r n) l := by
        have hh := (hlaunch.2.2 n le_rfl).2.2.2.2.1
        rw [← (htransfer n le_rfl).2.1.deriv_eq, ← (htransfer n le_rfl).2.2.2] at hh
        exact (mul_pos (by positivity) (hz n le_rfl)).trans_le hh
      have hdiffv := (((hw n le_rfl).1 l hlS).contDiffAt hS).differentiableAt one_ne_zero
      have hdiffr := (((hw n le_rfl).2.1 l hlS).contDiffAt hS).differentiableAt one_ne_zero
      have htS : s.sched n = t := s.sched_n
      have hT := (href n le_rfl).2.2.2.2.1
      have hrzero := tangent_stop_zero s hl hlS hu hco
      have htotal := (hco n le_rfl l hlS).2.2.2.2.2.1
      rw [hrzero, mul_zero, zero_mul] at htotal
      have hterm (V : ℝ → ℝ) (hV₀ : V t = ν n l)
          (hV : ∀ P, HasDerivAt (fun u => coordPsi b n (levelSide Q b M n) u
            (flowEnergy b Q M l g n) (ν n l)) P t → HasDerivAt V (-P / d' n) t) :
          ∃ Y, HasDerivAt (fun u => matrixTotal
            (refAvgHessian b n (levelSide Q b M n) (V u) u (flowEnergy b Q M l g n)) -
              u * tangentD b n u) Y t ∧ |Y + tangentD b n t ^ 2| ≤ E * G n l := by
        have ht₁ : t ∈ Ioc (0 : ℝ) 1 := ⟨hlo.trans_le ht.1,ht.2.trans hθ₁⟩
        have htlt : t < 1 := ht.2.trans_lt (hθ.trans_lt (by norm_num))
        have hv₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans (hνint n le_rfl).1
        have hv := Ioo_subset_Icc_self (hνint n le_rfl)
        have hT' : matrixTotal (refInvDerivT b n (levelSide Q b M n) (ν n l) t) =
            tangentD b n t ^ 2 := by simpa only [htS, tangentD] using hT
        have hdn : matrixTotal (refInvDerivT b n (levelSide Q b M n) (ν n l) t) ≠ 0 := by
          have hτ := tau_mem_Icc hb n
          rw [hT']
          exact pow_ne_zero _ (inv_ne_zero (show 1 + t * tau b n ≠ 0 by
            linarith only [mul_nonneg ht₁.1.le hτ.1]))
        have havg := (tangent_equations_smooth h9 hb ho hQ.2.2.1 hg hnM (l := l) hv ht₁ hdn).1
        have hA : DifferentiableAt ℝ (fun p : ℝ × ℝ => matrixTotal
            (refAvgHessian b n (levelSide Q b M n) p.2 p.1 (flowEnergy b Q M l g n))) (t,ν n l) := by
          exact (havg.comp (t,ν n l)
            (show ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (l,p.2,p.1)) (t,ν n l) by fun_prop)).differentiableAt one_ne_zero
        obtain ⟨hvar,hcov⟩ := hCov (b := b) (N := levelSide Q b M n) hb ho
          (shooting_levelSide_even hQ.2.2.1) n hv hlo ht.1 htlt
        have hmoment := (href n le_rfl).2.2.2.2.2.2.2.2.2
        have hmoment' : |secondMoment (refInvDerivT b n (levelSide Q b M n) (ν n l) t)| ≤ CR := by
          rw [← htS]
          exact (le_add_of_nonneg_right (abs_nonneg _)).trans hmoment
        refine tangent_terminal_derivative hb ht₁ hv₀ hϱ' (hG₀ n le_rfl).le (hG₁ n le_rfl)
          hEM hCR.le hEN (hd₀ n le_rfl) hV₀ hV hA (by simpa only [htS] using htotal.symm)
          hT' hmoment' (fun x y => (tangent_mass_kernel_smooth b _ n hv₀ ht₁.1 x y).differentiableAt
            one_ne_zero |>.comp t ((hasDerivAt_const t (ν n l)).prodMk (hasDerivAt_id t)).differentiableAt)
          (fun x y => ?_) (fun x y => ?_)
        · obtain ⟨Y,hY,hYbd⟩ := tangent_average_mass_bound ht₁.1 hv₀ hϱ'
            (mul_nonneg hW (hG₀ n le_rfl).le) (by positivity : 0 ≤ CV / lo ^ 2)
            (hco n le_rfl l hlS).1.2.2.1 (hjet n le_rfl)
            (by simpa only [htS] using (href n le_rfl).1) hvar hcov x y
          exact ⟨Y,hY,hYbd.trans_eq (by dsimp only [EM]; ring)⟩
        · obtain ⟨Y,hY,hYbd⟩ := (henergy n le_rfl).1 x y
          exact ⟨Y,by simpa only [htS] using hY,hYbd.trans_eq (by dsimp only [EN]; ring)⟩
      clear_value E
      obtain ⟨hcd, hTV⟩ := tangent_regular_stop h9 h4 hQ hθ₁ hg s (l := l) rfl hΛ
        (hue M n hn hnM) hband hS hu hco hνint hrwall hd₀ hd₁
        hdiffv hrd.ne' hdiffr.hasDerivAt hterm
      have habs : |derivWithin Λ I t * (((b : ℝ) ^ n) ^ 2 * zCoord b n (ν n) (r n) l)| ≤ 2 := by
        have he := (abs_add_le (derivWithin Λ I t * (((b : ℝ) ^ n) ^ 2 * zCoord b n (ν n) (r n) l) - 1) 1)
        rw [sub_add_cancel, abs_one] at he
        have hTV' : |derivWithin Λ I t * (((b : ℝ) ^ n) ^ 2 * zCoord b n (ν n) (r n) l) - 1| ≤
            9 * E * G n l := hTV
        refine he.trans ((add_le_add hTV' (le_refl (1 : ℝ))).trans ?_)
        have h := mul_le_mul_of_nonneg_left (hGg n le_rfl) (by positivity : 0 ≤ 9 * E)
        nlinarith only [h, hderSmall]
      have hscaled : c * (1 + g * n) ^ (-(1 / 3 : ℝ)) * ((b : ℝ) ^ n) ^ 2 *
          |derivWithin Λ I t| ≤ 2 := by
        rw [abs_mul, abs_of_pos (mul_pos (by positivity) (hz n le_rfl))] at habs
        have hh := mul_le_mul_of_nonneg_right (hzlower n le_rfl)
          (show 0 ≤ ((b : ℝ) ^ n) ^ 2 * |derivWithin Λ I t| by positivity)
        exact (by nlinarith only [hh, habs])
      have hdist := tangent_scaled_bound (n := n) hb₀ hc hg (by norm_num : (0 : ℝ) ≤ 2) hscaled
      have hquo (i : ℕ) (hi : i ≤ n) := tangent_quotient_of_cancel (i := i) (n := n) hi hG₀ hz hD hCT.le
        hCT.le hGg hg₁ (by nlinarith only [hqSmall] : (CT + D) * (2 * g) ≤ 1 / 2)
        (fun m hm => ⟨((hTD m hm.le).2.2.2.2.2.2 hm).1,
          tangent_step_ratios (cst := cst) (s := s) hStep hlS hl' hu hco hm
            (fun u hu => (hw m hm.le).2.2.2 u hu) (hz m hm.le)
            (((hTD m hm.le).2.2.2.2.2.2 hm).2.2.2)⟩)
        ((hTD i hi).2.2.2.2.2.1) (by change Lq * CT * (2 * g) ≤ 1; nlinarith only [hqSmall'])
      refine ⟨hcd, hdist, ?_, ?_⟩
      · intro U hU ν' r'' G'' hcoords
        have htr (m : ℕ) (hm : m ≤ n) := tangent_coordinate_germ hS hU hu hco hcoords hm
        refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
        · rw [← (htr i hi).2.2.1.self_of_nhds]
          exact (hG₀ i hi).le
        · rw [← (htr n le_rfl).2.2.2, ← (htr n le_rfl).2.2.1.self_of_nhds]
          exact hTV
        · rw [← (htr n le_rfl).2.2.2, ← (htr i hi).2.2.2,
            ← (htr i hi).2.2.1.self_of_nhds, ← (htr n le_rfl).2.2.1.self_of_nhds]
          exact hquo i hi
      · have htℓ : s.sched 0 ≤ (((b : ℝ) ^ n) ^ 2)⁻¹ := by
          rw [tangent_zero_sched]
          exact mul_le_of_le_one_left (by positivity) (s.upper.trans hθ₁)
        have hNℓ : (b : ℝ) ^ n ≤ (levelSide Q b M 0 : ℝ) := by
          have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ.2.1
          simp only [levelSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow]
          exact (pow_le_pow_right₀ hb₁ hnM).trans (le_mul_of_one_le_left (by positivity) hQ₁)
        have hco₀ := hco 0 (Nat.zero_le n) l hlS
        rw [hν₀] at hco₀
        exact hValue hb ho (shooting_levelSide_even hQ.2.2.1) hg hgb
          ⟨s.sched_pos 0,(shooting_sched_mem s (Nat.zero_le n)).2.trans hθ₄⟩
          (by positivity) hNℓ htℓ (s.one_le_sched_mul_sq hQ (Nat.zero_le M)) hbandSmall hl.1.1
          hco₀ ((hr 0 (Nat.zero_le n)).trans (by
            have hh := pow_le_pow_left₀ (hG₀ 0 (Nat.zero_le n)).le (hGg 0 (Nat.zero_le n)) 2
            nlinarith only [mul_le_mul_of_nonneg_left hh hCT.le]))
    have hmatch (M n : ℕ) (hn : 1 ≤ n) (hnM : n < M) (l₁ l₂ : ℝ)
        (hp : IsStopMass b Q M θ g n lo Cbar K' l₁)
        (hq : IsStopMass b Q M θ g (n + 1) θ Cbar K' l₂) :
        |l₁ - l₂| ≤ Dmatch * (((b : ℝ) ^ n) ^ 2)⁻¹ * ((g⁻¹ + n) ^ 2)⁻¹ *
          (1 + g * n) ^ (1 / 3 : ℝ) := by
      have hloθ : lo ≤ θ := div_le_self hθ₀.le (one_le_pow₀ hb₁)
      let s : Stop b θ M := ⟨n+1,θ,hb,ho,hθ₀,by omega,hnM,hloθ,le_rfl⟩
      obtain ⟨a, e, a', e', ha, haa, hee, hWall, hu, hData⟩ := hShoot M s n (Nat.le_succ n)
      have hl₂ : l₂ ∈ Icc a e := by
        rw [← hWall]
        refine ⟨hq.1.1, fun m hm => ?_⟩
        obtain ⟨v,r,G,hco,hlo,hhi⟩ := hq.1.2 m (hm.trans (Nat.le_succ n))
        exact ⟨v,r,G,hco,by simpa only [zero_mul, neg_zero] using hlo,hhi⟩
      have hsub : Icc a e ⊆ Ioo a' e' := fun u hu' => ⟨haa.trans_le hu'.1,hu'.2.trans_lt hee⟩
      obtain ⟨ν,r,G,hco⟩ := hu.exists_isFlowCoords
      have hData' := hData ν r G hco
      obtain ⟨α,β,hα,hβ,hu',hData''⟩ := (hTune M s).2 l₂ hq
      obtain ⟨v,r',G',hc'⟩ := hu'.exists_isFlowCoords
      have hpoint₂ := (hData'' v r' G' hc').2.2.2.2 n (Nat.le_succ n)
      have hEq : r n l₂ = r' n l₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        ((hu n le_rfl l₂ (hsub hl₂)).unique (y₁ := (ν n l₂,r n l₂,G n l₂))
          (y₂ := (v n l₂,r' n l₂,G' n l₂)) (hco n le_rfl l₂ (hsub hl₂))
          (hc' n (Nat.le_succ n) l₂ ⟨hα,hβ⟩))
      have hG' : 0 ≤ G' n l₂ :=
        ((hData'' v r' G' hc').1 n (Nat.le_succ n) |>.2.2.2 l₂ ⟨hα,hβ⟩).2.2.2.2.1.le
      have herr : |r n l₂| ≤ CT ^ 3 * couplingScale g n ^ 2 := by
        rw [hEq]
        refine hpoint₂.2.2.1.trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hG' hpoint₂.2.2.2.2.1 2) hCT.le).trans_eq ?_)
        unfold couplingScale
        ring
      have hlower (x : ℝ) (hx : x ∈ Icc a e) :
          (c / 4) * (1 + g * n) ^ (-(1 / 3 : ℝ)) * ((b : ℝ) ^ n) ^ 2 ≤ deriv (r n) x := by
        have h := (hData'.2.2.2 x hx).2.2 n le_rfl
        calc
          _ ≤ 1 / 4 * ((b : ℝ) ^ n) ^ 2 * zCoord b n (ν n) (r n) x := by
            nlinarith only [mul_le_mul_of_nonneg_left h.2.2.1
              (by positivity : 0 ≤ 1 / 4 * ((b : ℝ) ^ n) ^ 2)]
          _ ≤ _ := h.2.2.2.2.1
      have hh := tangent_matched_stop hp hq haa hee hWall hu hco (hData'.1 n le_rfl).2.1 hlower herr
      have ha' := tangent_scaled_bound (n := n) hb₀ (by positivity : 0 < c / 4) hg
        (by positivity : 0 ≤ CT ^ 3 * couplingScale g n ^ 2) hh
      refine ha'.trans_eq ?_
      dsimp only [Dmatch, couplingScale]
      rw [← inv_pow (g⁻¹ + (n : ℝ))]
      ring
    intro M n hn hnM Λ hΛ lamM hlamM
    have hwithin (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) (F : ℝ → ℝ)
        (hF : ∀ t ∈ I, IsStopMass b Q M θ g j t Cbar K' (F t))
        {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
        |F x - F y| ≤ Ddist * (((b : ℝ) ^ j) ^ 2)⁻¹ * (1 + g * j) ^ (1 / 3 : ℝ) := by
      have hcd : ContDiffOn ℝ 1 F I := fun t ht => (hpoint M j hj hjM F hF t ht).1
      have hh := tangent_within_dist hx hy hcd (fun t ht => (hpoint M j hj hjM F hF t ht).2.1)
      exact hh.trans (mul_le_of_le_one_right (by positivity) (by linarith only [hθ₁,hlo]))
    have hloθ : lo ≤ θ := div_le_self hθ₀.le (one_le_pow₀ hb₁)
    have htop : θ ∈ I := ⟨hloθ,le_rfl⟩
    have hbot : lo ∈ I := ⟨le_rfl,hloθ⟩
    have hex (j : ℕ) (u : ℝ) : ∃ q : ℝ, (1 ≤ j → j ≤ M → u ∈ I →
        IsStopMass b Q M θ g j u Cbar K' q) := by
      by_cases h : 1 ≤ j ∧ j ≤ M ∧ u ∈ I
      · obtain ⟨q,hq⟩ := (hue M j h.1 h.2.1 u h.2.2).exists
        exact ⟨q,fun _ _ _ => hq⟩
      · exact ⟨0,fun h₁ h₂ h₃ => (h ⟨h₁,h₂,h₃⟩).elim⟩
    choose Γ hΓ using hex
    have hΓM : Γ M θ = lamM :=
      (hue M M (hn.trans hnM) le_rfl θ htop).unique
        (hΓ M θ (hn.trans hnM) le_rfl htop) hlamM
    have hΓn : Γ n θ = Λ θ :=
      (hue M n hn hnM θ htop).unique (hΓ n θ hn hnM htop) (hΛ θ htop)
    have hchain :
        |Γ n θ - Γ M θ| ≤ 2 * (Ddist + Dmatch) * (((b : ℝ) ^ n) ^ 2)⁻¹ *
          (1 + g * n) ^ (1 / 3 : ℝ) := by
      let F (k : ℕ) := if n ≤ k then Γ k θ else Γ n θ
      let G (k : ℕ) := if n ≤ k then Γ k lo else Γ n θ
      have hw (k : ℕ) (hk : k ≤ M) :
          |F k - G k| ≤ Ddist * (((b : ℝ) ^ k) ^ 2)⁻¹ * (1 + g * k) ^ (1 / 3 : ℝ) := by
        by_cases h : n ≤ k
        · simpa only [F,G,h,ite_true] using hwithin k (hn.trans h) hk (Γ k)
            (fun t ht => hΓ k t (hn.trans h) hk ht) htop hbot
        · simp only [F,G,h,ite_false,sub_self,abs_zero]
          positivity
      have hm (k : ℕ) (hk : k < M) :
          |G k - F (k+1)| ≤ Dmatch * (((b : ℝ) ^ k) ^ 2)⁻¹ * (1 + g * k) ^ (1 / 3 : ℝ) := by
        by_cases h : n ≤ k
        · have hh := hmatch M k (hn.trans h) hk _ _ (hΓ k lo (hn.trans h) hk.le hbot)
            (hΓ (k+1) θ (by omega) hk htop)
          have hscale' : ((g⁻¹ + (k : ℝ)) ^ 2)⁻¹ ≤ 1 := by
            rw [← inv_pow]
            exact pow_le_one₀ (by positivity) ((tangent_couplingScale_le hg k).trans hgb)
          simp only [F,G,h,ite_true,show n ≤ k+1 by omega]
          exact hh.trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) hscale') (by positivity))
        · have hf : F (k+1) = Γ n θ := by
            by_cases h' : n ≤ k+1
            · have he : k+1 = n := by omega
              simp [F,he]
            · simp [F,h']
          rw [hf]
          simp only [G,h,ite_false,sub_self,abs_zero]
          positivity
      have hh := tangent_chain (by exact_mod_cast hb) hg.le hgb hDdist hDmatch F G hw hm n hnM
      simpa only [F,le_rfl,ite_true,hnM] using hh
    clear_value E Dq Ddist Dmatch
    refine ⟨fun t ht => (hpoint M n hn hnM Λ hΛ t ht).1, ?_, ?_⟩
    · intro t ht
      obtain ⟨_,_,hD,hM⟩ := hpoint M n hn hnM Λ hΛ t ht
      refine ⟨fun S hS ν r G hCo => ?_, ?_, ?_⟩
      · obtain ⟨hposG,hder,hq⟩ := hD S hS ν r G hCo
        refine ⟨hder.trans ?_, fun i hi => (hq i hi).trans ?_⟩
        · exact mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith only [hDq,hVmass,hDdist,hDmatch,hE]) (hposG n le_rfl)
        · exact mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith only [hVmass,hDdist,hDmatch,hE]) (hposG i hi)
      · have hh := hchain
        rw [hΓM, hΓn] at hh
        refine (abs_sub_le (Λ t) (Λ θ) lamM).trans ((add_le_add (hwithin n hn hnM Λ hΛ ht htop) hh).trans ?_)
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by dsimp [C]; linarith only [hVmass,hDq,hE,hDmatch,hDdist]) (by positivity)) (by positivity)
      · rw [sub_neg_eq_add]
        exact hM.trans (mul_le_mul_of_nonneg_right
          (by dsimp [C]; linarith only [hE,hDq,hDdist,hDmatch]) (by positivity))
    · intro hnM l₁ l₂ hl₁ hl₂
      exact (hmatch M n hn hnM l₁ l₂ hl₁ hl₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by dsimp [C]; linarith only [hE,hDq,hVmass,hDdist,hDmatch]) (by positivity)) (by positivity)) (by positivity))
  obtain ⟨_, hsetup⟩ := hsetup.exists
  obtain ⟨_, hsetup⟩ := hsetup.exists
  obtain ⟨_, hsetup⟩ := hsetup.exists
  obtain ⟨_, hsetup⟩ := hsetup.exists
  exact hsetup.exists.choose_spec

end Phi44.Proofs
