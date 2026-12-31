module

public import Phi44.Statements.S8b.Shooting
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8b.BareMassStep
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S7.FirstEnergyAdmissible
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S8b.Shoot.Initial
import Phi44.Proofs.S8b.Shoot.Advance
import Phi44.Proofs.S8b.Shoot.FlowExtend
import Phi44.Proofs.S8b.Shoot.StopGeometry
import Mathlib.Tactic.Linarith

/-! Shooting for the finite-volume flow, paper lines 2252–2323. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology

private theorem shooting_scale_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => a * x) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [eventually_ge_atTop (z / a)] with x hx
  simpa only [mul_comm a] using (div_le_iff₀ ha).mp hx

/-- Lemma 8.14, with its one-step, coefficient and entry hypotheses. -/
public theorem shooting_of (h1 : Phi44.OneStep.Stmt) (h2 : Phi44.BareMassStep.Stmt)
    (h3 : Phi44.FlowCoefficients.Stmt) (h4 : Phi44.FirstEnergyAdmissible.Stmt)
    (h5 : Phi44.FittedEquation.Stmt) (_h6 : Phi44.EnergyExpansion.Stmt)
    (h7 : Phi44.FirstObservationPosterior.site.Stmt)
    (h8 : Phi44.JointCumulant.hasDerivWithinAt_family.Stmt) (_h9 : Phi44.GaussianCumulants.Stmt)
    (_h10 : Phi44.FlowDomain.Stmt) (h11 : Phi44.FlowBareDerivative.Stmt)
    (h12 : Phi44.FlowGaussianAverages.Stmt) : Phi44.Shooting.Stmt := by
  obtain ⟨Dentry, hDE, hInitial⟩ := shooting_initial h7 h8 h12 h11
  have hDE₀ : 0 ≤ Dentry := zero_le_one.trans hDE
  have hStep := shooting_step_application h1 h2
  have hCoef := shooting_coefficient_bounds h3
  have hpos : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := self_mem_nhdsWithin
  have hθmax : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ≤ 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds <|
      Filter.Eventually.mono
        (show ∀ᶠ θ : ℝ in 𝓝 0, θ ∈ Iio (1 / 4) from Iio_mem_nhds (by norm_num))
        (fun _ h => le_of_lt h)
  filter_upwards [hStep, h4] with ϱ hStep hAdm
  filter_upwards [hStep, hAdm] with κ hStep hAdm
  filter_upwards [hStep, hAdm] with δ hStep hAdm
  filter_upwards [hStep, hAdm] with Λ hStep hAdm
  filter_upwards [hStep, hAdm, h5, hCoef, hpos] with ϱ' hStep hAdm hFit hCoef hϱ'
  filter_upwards [hStep, hCoef, eventually_ge_atTop (3 : ℕ)] with b hStep hCoef hb
  intro _ hodd
  have hb₁ : 1 < b := by omega
  have hbr : (1 : ℝ) < b := by exact_mod_cast hb₁
  filter_upwards [hStep hodd, hCoef hodd, hAdm b hb hodd, hFit b hb hodd, hθmax] with
    θ hStep hCoef hAdm hFit hθ
  obtain ⟨ε₀, hε₀, hFit⟩ := hFit
  filter_upwards [hStep, hAdm, eventually_ge_atTop (0 : ℝ)] with Λ' hStep hAdm hΛ'
  filter_upwards [hStep, hAdm, hpos] with ς hStep hAdm hς
  intro Q _ hQ
  obtain ⟨B, hB, Bsum, hBsum, hCoef⟩ := hCoef Q hQ
  have hHalf := (shooting_scale_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually hAdm
  have hAdm' : ∀ᶠ K : ℝ in atTop, _ := hHalf.mono fun K h => by
    simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using h
  filter_upwards [hStep Q hQ, hAdm'] with K hStep hAdm
  obtain ⟨hK, hStep⟩ := hStep
  obtain ⟨cstar, hcstar, Cstar, hCstar, hcstarHalf, _, hRun⟩ :=
    shooting_running_bounds (shooting_beta_pos hb₁)
  let c := cstar / 2
  let C := max Cstar (4 * Dentry + 4)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 / 4 := by dsimp [c]; linarith only [hcstarHalf]
  have hcl : 2 * c ≤ cstar := by dsimp [c]; linarith
  have hCu : Cstar ≤ C := le_max_left _ _
  have hC : 0 < C := hCstar.trans_le hCu
  refine ⟨c, hc, C, hC, fun A => 4 * (A + 1) + 2 * Dentry, ?_, ?_⟩
  · intro a a' ha
    dsimp
    linarith only [ha]
  intro A hA Cbar hCb
  have hCb₀ : 0 < Cbar := by linarith only [hA, hDE, hCb]
  have hCb₁ : 1 ≤ 2 * Cbar := by linarith only [hA, hDE, hCb]
  let A' := max A 1 / c
  have hA' : 1 ≤ A' := (le_div_iff₀ hc).mpr (by linarith only [hc₁, le_max_right A 1])
  obtain ⟨Cmass, hCM, C₂, hCE, hLarge⟩ := hStep A' hA'
  have hScale := shooting_scale_atTop (show 0 < 2 / c ^ 2 by positivity)
  have hMargin₀ : 0 < (b : ℝ) ^ 2 - 1 := by nlinarith only [hbr, sq_nonneg ((b : ℝ) - 1)]
  let E := Cmass * (C ^ 2 + A * C)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  filter_upwards [hScale.eventually hLarge, hScale.eventually (eventually_ge_atTop (4 * Dentry)),
    hScale.eventually (eventually_ge_atTop (4 * C₂)), eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (E / ((b : ℝ) ^ 2 - 1))] with K' hLarge hK₁ hK₂ hK' hmargin
  let K'' := 2 * K' / c ^ 2
  have hKeq : 2 / c ^ 2 * K' = K'' := by dsimp [K'']; ring
  rw [hKeq] at hLarge hK₁ hK₂
  have hK'' : 0 ≤ K'' := by dsimp [K'']; positivity
  have hmargin := (div_lt_iff₀ hMargin₀).mp hmargin
  obtain ⟨_, D, hD, hStep⟩ := hLarge
  have hRun := hRun b hb₁ A c C D B Bsum hA hc hC.le hD.le hB.le hBsum.le
  have hpossmall : 0 ≤ (B + D * (1 + A / c)) * 2 := by positivity
  have hstiffsmall : 0 ≤ D * K'' * 2 := by positivity
  have hmasssmall : 0 ≤ (b : ℝ) ^ 2 * (A + K') + E := by positivity
  filter_upwards [hStep, hRun, hAdm (2 * Cbar) hCb₁, hpos,
    shooting_eventually_mul_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1),
    shooting_eventually_mul_le hK'.le (by norm_num : (0 : ℝ) < 1),
    shooting_eventually_mul_le (show 0 ≤ 2 * Cbar by positivity) (by norm_num : (0 : ℝ) < 1 / 4),
    shooting_eventually_mul_le hDE₀ (by norm_num : (0 : ℝ) < 1 / 100),
    shooting_eventually_mul_le (show 0 ≤ Dentry + 4 * Cbar by positivity) hε₀,
    shooting_eventually_mul_le (show 0 ≤ 2 * K ^ 2 by positivity) (by norm_num : (0 : ℝ) < 1),
    shooting_eventually_mul_le hmasssmall (by norm_num : (0 : ℝ) < 1),
    shooting_eventually_mul_le hpossmall (by norm_num : (0 : ℝ) < 1 / 8),
    shooting_eventually_mul_le hstiffsmall (by norm_num : (0 : ℝ) < 1 / 2)] with
    g hStep hRun hAdm hg hgcap hKg hbuf hentry hε hsize hmass hprod hstiff
  intro M s i hi
  let cst : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
  have hg₁ : g ≤ 1 := by linarith only [hg, hgcap]
  have hKg' : K' * g ^ 2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_right hKg hg.le]
  have hSize : K * √(2 * g) ≤ 1 := by
    have hh : (K * √(2 * g)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hsize]
    nlinarith only [hh, sq_nonneg (K * √(2 * g) - 1)]
  have hProd : (B + D * (1 + A / c)) * (2 * g) ≤ 1 / 8 :=
    by simpa only [mul_assoc] using hprod
  have hStiff : D * K'' * (2 * g) ≤ 1 / 2 :=
    by simpa only [mul_assoc] using hstiff
  have hEven : Even (levelSide Q b M 0) := shooting_levelSide_even hQ.2.2.1
  have hInit : Nonempty (ShootingInterval (Q := Q) s cst g K K' K'' A A' Cbar c C D i 0) := by
    refine (hInitial b Q M cst s hQ hϱ' hΛ' hς.le hθ g K A Cbar K' c C ε₀ D i hg hg₁ hK hA hCb
      hK' hKg' hc hc₁ (le_max_right _ _) hbuf hentry hε hSize hK₁ ?_ ?_).1
    · intro l hl
      have hband : |l - bandCentre (s.sched 0)| ≤ 2 * Cbar * g :=
        abs_le.mpr ⟨by linarith only [hl.1], by linarith only [hl.2]⟩
      exact (hAdm (levelSide Q b M 0) hEven (s.sched 0) (shooting_sched_mem s (Nat.zero_le _))
        l hband).2.2.2.2.1
    · intro l _ hsetting h6mom hmat hder
      exact (hFit (levelSide Q b M 0) hEven 0 (s.sched 0) (flowEnergy b Q M l g 0)
        hsetting h6mom 1 (by norm_num) hmat hder).2
  have hIntervals (j : ℕ) (hj : j ≤ i) :
      Nonempty (ShootingInterval (Q := Q) s cst g K K' K'' A A' Cbar c C D i j) := by
    induction j with
    | zero => exact hInit
    | succ j ih =>
      obtain ⟨I⟩ := ih (Nat.le_of_succ_le hj)
      exact shooting_advance hj hi hg hgcap hA hc hC.le hK' hD.le hB.le hCM.le hcl hCu
        (by simpa only [mul_comm K'] using hmargin) hmass hProd hCoef hRun hK₂ hStiff hStep I
  obtain ⟨I⟩ := hIntervals i le_rfl
  refine ⟨I.α, I.β, I.lo, I.hi, I.interval, I.left, I.right, I.wallSet, I.unique, ?_⟩
  intro ν r gm hco
  have he (m : ℕ) (hm : m ≤ i) (l : ℝ) (hl : l ∈ Ioo I.lo I.hi) :
      ν m l = I.ν m l ∧ r m l = I.r m l ∧ gm m l = I.gm m l := by
    have hh := IsFlowCoords.eq_of_unique b Q M I.unique hco I.coords hm hl
    exact ⟨congrArg Prod.fst hh, congrArg (fun x => x.2.1) hh, congrArg (fun x => x.2.2) hh⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hv, hr, hG⟩ := I.smooth m hm
    refine ⟨hv.congr (fun l hl => (he m hm l hl).1), hr.congr (fun l hl => (he m hm l hl).2.1),
      hG.congr (fun l hl => (he m hm l hl).2.2), ?_⟩
    intro l hl
    obtain ⟨hv, hr, hG⟩ := he m hm l hl
    rw [hv, hr, hG]
    exact I.window m hm l hl
  · intro x hx y hy hxy
    rw [(he i le_rfl x (I.closed_subset_open hx)).2.1, (he i le_rfl y (I.closed_subset_open hy)).2.1]
    exact I.monotone hx hy hxy
  · have hh : EqOn (r i) (I.r i) (Icc I.α I.β) :=
      fun l hl => (he i le_rfl l (I.closed_subset_open hl)).2.1
    rw [hh.image_eq, I.image]
    simp [shootAllowance]
  · intro l hl
    have hs := I.closed_subset_open hl
    have hν₀ := he 0 (Nat.zero_le _) l hs
    have hz₀ := shooting_coordinate_derivs_congr isOpen_Ioo I.unique hco I.coords (Nat.zero_le _) hs
    have hE := I.entry l hl
    rw [hν₀.1, hν₀.2.2, hz₀.2]
    refine ⟨hE.1, hE.2.2.2.2, ?_⟩
    intro m hm
    obtain ⟨hv, _, hG⟩ := he m hm l hs
    obtain ⟨hd, hz⟩ := shooting_coordinate_derivs_congr isOpen_Ioo I.unique hco I.coords hm hs
    rw [hv, hG, hd, hz]
    obtain ⟨hlo, hhi, _, hzlo, hzhi, hdlo, hdhi, hdiff, hrem⟩ := I.bounds l hl m hm
    exact ⟨hlo, hhi, hzlo, hzhi, hdlo, hdhi, hdiff, hrem⟩

end Phi44.Proofs
