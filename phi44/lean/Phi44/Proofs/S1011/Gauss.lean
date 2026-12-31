module

public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.Foundations.S1011.GaussianChain
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
import Phi44.Proofs.S1011.Gauss.Comparison
import Phi44.Proofs.S1011.Gauss.Cumulants
import Phi44.Proofs.S1011.Gauss.Wick
import Phi44.Proofs.S12.Metric.TunedMoments
import Phi44.Proofs.S12.Metric.TunedCoordinates
import Phi44.Proofs.S12.Metric.TunedNativeData
import Phi44.Proofs.S8a.StepCCont.Bounds

/-! The Gaussian chain comparison and Wick moments of Section 11.1. -/

open Filter MeasureTheory Finset Matrix
open scoped Topology Matrix ENNReal

namespace Phi44.Proofs

private theorem gauss_transportWindow {b m N P : ℕ} [NeZero b] [NeZero N] [NeZero P]
    (e : N = P) {H : TorusField N → ℝ} {cst : AdmConstants} {t K W g a ν r x : ℝ}
    (h : InWindow b m N cst t K W g a H ν r x) :
    InWindow b m P cst t K W g a (transportEnergy e H) ν r x := by
  subst P
  have he : transportEnergy rfl H = H := by
    funext φ
    congr 1
  rwa [he]

private theorem gauss_telescope (ν x : ℕ → ℝ) {j n : ℕ} {D : ℝ}
    (hjn : j ≤ n) (h : ∀ i, j ≤ i → i < n → |ν (i + 1) - ν i| ≤ D * x i ^ 2) :
    |ν n - ν j| ≤ D * ∑ i ∈ Ico j n, x i ^ 2 := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    rw [sum_Ico_succ_top hjn, mul_add]
    have he : ν (n + 1) - ν j = (ν (n + 1) - ν n) + (ν n - ν j) := by ring
    rw [he, add_comm (D * _)]
    exact (abs_add_le ..).trans (add_le_add (h n hjn (Nat.lt_succ_self _))
      (ih fun i hi hi' => h i hi (hi'.trans (Nat.lt_succ_self _))))

private theorem gauss_geom_sum (k M : ℕ) :
    ∑ i ∈ Ico k M, (1 / 2 : ℝ) ^ (i - k) ≤ 2 := by
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  calc
    _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ (fun i _ => by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private theorem gauss_envGrowth_nonneg {N l : ℕ} [NeZero N] {ρ : ℝ}
    (xs : Fin l → TorusSite N) (φ : TorusField N) : 0 ≤ envGrowth ρ 1 xs φ := by
  unfold envGrowth
  simp only [Pi.one_apply, one_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- Lemma 11.3, the Gaussian chain comparison. -/
public theorem gaussianChainComparison_of (h1 : TwoChains.Stmt) (h2 : TunedEnergies.partHdiff.Stmt)
    (h3 : TunedMass.Stmt) (h4 : FlowExports.Stmt) (h5 : OneStep.partA.Stmt)
    (_h6 : FlowCoefficients.Stmt) (h7 : GaussianReference.Stmt) (h8 : GaussianChainIsChain.Stmt)
    (h9 : GibbsLaw.quadratic.Stmt) (h10 : FlowDomain.Stmt) : GaussianChainComparison.Stmt := by
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨_, _, B, hB, hRef⟩ := h7
  have hMom := metric_tuned_site_moments h4
  unfold TwoChains.Stmt at h1
  unfold TunedEnergies.partHdiff.Stmt at h2
  unfold TunedMass.Stmt at h3
  unfold OneStep.partA.Stmt at h5
  obtain ⟨ρd, hρd, hDiff⟩ := (hpos.and h2).exists
  obtain ⟨c₀, hChain⟩ := h1.exists
  obtain ⟨ρ, hChain, hTune, hStep⟩ := (hChain.and (h3.and h5)).exists
  obtain ⟨κ, hChain, hTune, hStep⟩ := (hChain.and (hTune.and hStep)).exists
  obtain ⟨δ, hChain, hTune, hStep⟩ := (hChain.and (hTune.and hStep)).exists
  obtain ⟨Λ, hChain, hTune, hStep⟩ := (hChain.and (hTune.and hStep)).exists
  obtain ⟨ζ, hChain⟩ := hChain.exists
  have hrSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ ρd :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, r < ρd from nhdsWithin_le_nhds (Iio_mem_nhds hρd)).mono fun _ h => h.le
  obtain ⟨ρ', hrSmall, hChain, hTune, hStep⟩ :=
    (hrSmall.and (hChain.and (hTune.and hStep))).exists
  unfold GaussianChainComparison.Stmt
  unfold TunedSetup.Eventually at hDiff hMom ⊢
  filter_upwards [hDiff, hMom] with kap hDiff hMom
  filter_upwards [hDiff, hMom, hChain, hTune, hStep, eventually_ge_atTop (3 : ℕ)] with
    b hDiff hMom hChain hTune hStep hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨ε₀, hε₀, hChain⟩ := (hpos.and hChain).exists
  obtain ⟨C₀, hC₀, hStep⟩ := hStep hodd
  have hθa : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioc 0 (1 / 2) :=
    (hpos.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))).mono
      fun _ h => ⟨h.1, h.2.le⟩
  filter_upwards [hDiff bpos hodd, hMom bpos hodd, hTune hodd, hStep, hθa] with
    θ hDiff hMom hTune hStep hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hTune, hStep⟩ := (hTune.and hStep).exists
  obtain ⟨ς, hTune, hStep⟩ := (hTune.and hStep).exists
  obtain ⟨K, hK, c, hc, Ct, hCt, hTune⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hTune Q hratio)).exists
  obtain ⟨_, _, hStep⟩ := hStep Q hratio
  obtain ⟨Ca, hCa, hStep⟩ := hStep K hK 1 le_rfl
  have hw : Tendsto (fun W : ℝ => Ct * W) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hCt).2 tendsto_id
  filter_upwards [hDiff Q Qpos hratio, hMom Q Qpos hratio, hTune] with Cbar hDiff hMom hTune
  filter_upwards [hDiff, hMom, hTune, hw.eventually hStep, eventually_ge_atTop (0 : ℝ)] with
    W hDiff hMom hTune hStep hW
  obtain ⟨_, _, hStep⟩ := hStep
  obtain ⟨Cd, hCd, hDiff⟩ := hDiff
  obtain ⟨Cm, hCm, hMom⟩ := hMom
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, W, bpos, Qpos⟩
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩
  let CH := 2 * Real.exp (8 ^ 2 * Cm ^ 2 * Real.exp 1) + 2 * Real.exp (32 * B)
  obtain ⟨Cchain, hCchain, _, hChain⟩ := hChain θ hθ Λ' ς hodd CH (by unfold CH; positivity)
  let A := Ca * (1 + Ct * W) + C₀ * (Ct * W)
  let R := Cd * (Ct / c + A * Ct)
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨Cchain * (2 * R + 1), by positivity, ?_⟩
  have heps : ∀ᶠ g : ℝ in 𝓝[>] 0, K * Real.sqrt (2 * g) ≤ ε₀ := by
    have hh : ContinuousAt (fun g : ℝ => K * Real.sqrt (2 * g)) 0 := by fun_prop
    have ht := hh.tendsto
    simp only [mul_zero, Real.sqrt_zero] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).eventually_le_const hε₀
  have hgSmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hDiff, hMom, hTune, hStep, hpos, heps, hgSmall] with g hDiff hMom hTune hStep hg heps hgSmall
  intro T M j k hM hjk hkM
  let s := Stop.last b θ M hM hb hodd hratio.1
  let HA := flowEnergy b Q M (T.lam M) g
  let HB := fun i (φ : TorusField (levelSide Q b M i)) =>
    1 / 2 * (φ ⬝ᵥ ((refCov b i (levelSide Q b M i) (T.nu M j) (s.sched i))⁻¹ *ᵥ φ))
  let a := fun _ : ℕ => R * T.coup M j
  obtain ⟨α, β, hα, hβ, hUnique, hInfo⟩ := (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hCoords⟩ := hUnique.exists_isFlowCoords
  have hEq := metric_tuned_coordinates D T M hM s rfl rfl hα hβ hUnique ν rem gm hCoords
  have hl : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
  have hInfo := hInfo ν rem gm hCoords
  have hWin (i : ℕ) (hi : i ≤ M) :
      InWindow b i (levelSide Q b M i) cst (s.sched i) K (Ct * W) g 0 (HA i)
        (T.nu M i) (rem i (T.lam M)) (T.coup M i) := by
    have h := (hInfo.1 i hi).2.2.2 (T.lam M) hl
    rwa [(hEq i hi).1, (hEq i hi).2] at h
  have hRaw (i : ℕ) (hi : i ≤ M) := hInfo.2.2.2.2 i hi
  have hcoupling (i : ℕ) (hi : i ≤ M) :
      c / (g⁻¹ + i) ≤ T.coup M i ∧ T.coup M i ≤ Ct / (g⁻¹ + i) := by
    have h := hRaw i hi
    rw [(hEq i hi).2] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  have hsum (i : ℕ) (hi : i ≤ M) : ∑ l ∈ Icc i M, T.coup M l ^ 2 ≤ Ct * T.coup M i := by
    have h := (hRaw i hi).2.2.2.2.2.1
    rw [(hEq i hi).2] at h
    exact (le_of_eq (sum_congr rfl fun l hmem =>
      congrArg (· ^ 2) (hEq l (mem_Icc.mp hmem).2).2.symm)).trans h
  have hν (i : ℕ) (hi : i ≤ M) : T.nu M i ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
    have h := abs_le.mp (hWin i hi).2.2.2.2.2.2.1
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hjM := hjk.trans hkM
  have hv := hν j hjM
  have hv' : T.nu M j ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hstepEq (i : ℕ) (hi : i < M) :
      stepEnergy b Q M (T.lam M) g i = toStep hi (HA i) :=
    stepEnergy_eq _ _ _ _ _ _ hi
  have hδν (i : ℕ) (hi : i < M) :
      |T.nu M (i + 1) - T.nu M i| ≤ A * T.coup M i ^ 2 := by
    let x := T.coup M i
    let H := stepEnergy b Q M (T.lam M) g i
    have hW' : InWindow b i _ cst (s.sched i) K (Ct * W) g 0 H (T.nu M i) (rem i (T.lam M)) x := by
      dsimp only [H]
      rw [hstepEq i hi, toStep]
      exact gauss_transportWindow _ (hWin i hi.le)
    have hx : 0 < x := hW'.2.2.2.2.1
    have hx' : x ≤ 1 := by linarith only [hW'.2.2.2.2.2.1, hgSmall]
    have hnext := hCoords (i + 1) hi _ hl
    rw [(hEq (i + 1) hi).1, (hEq (i + 1) hi).2, flowEnergy_succ b Q M (T.lam M) g i hi] at hnext
    have hh := hStep M s i hi H (T.nu M i) _ x 0 le_rfl (by simpa only [one_mul] using hx.le) hW'
    have hνstep := (hh.2.2.2.2.2.2.2 _ _ _ hnext).1
    have ht₀ := s.sched_pos i
    have ht₁ : s.sched i ≤ 1 := (metric_sched_small hθ.1 hi).trans
      (div_le_one_of_le₀ (hθ.2.trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans
        (one_le_pow₀ (by exact_mod_cast bpos : (1 : ℝ) ≤ b)))) (by positivity))
    have ht₂ : s.sched i ^ 2 ≤ 1 := by nlinarith only [ht₀, ht₁, mul_nonneg ht₀.le (sub_nonneg.mpr ht₁)]
    refine hνstep.trans ?_
    change Ca * (x ^ 2 + Ct * W * x ^ 3) + C₀ * (Ct * W) * s.sched i ^ 2 * x ^ 2 ≤ A * x ^ 2
    have hx₃ : x ^ 3 ≤ x ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_left hx₃ (by positivity : 0 ≤ Ca * (Ct * W)),
      mul_le_mul_of_nonneg_left ht₂ (by positivity : 0 ≤ C₀ * (Ct * W) * x ^ 2)]
  have hgj : 0 < T.coup M j := (hWin j hjM).2.2.2.2.1
  have hDi (i : ℕ) (hji : j ≤ i) (hi : i ≤ M) :
      T.coup M i + |T.nu M j - T.nu M i| ≤ (Ct / c + A * Ct) * T.coup M j := by
    have hratio' : T.coup M i ≤ Ct / c * T.coup M j := by
      have hden : g⁻¹ + (j : ℝ) ≤ g⁻¹ + (i : ℝ) := add_le_add_right (by exact_mod_cast hji : (j : ℝ) ≤ i) _
      calc
        _ ≤ Ct / (g⁻¹ + i) := (hcoupling i hi).2
        _ ≤ Ct / (g⁻¹ + j) := div_le_div_of_nonneg_left hCt.le (by positivity) hden
        _ = Ct / c * (c / (g⁻¹ + j)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcoupling j hjM).1 (by positivity)
    have hsum' : ∑ l ∈ Ico j i, T.coup M l ^ 2 ≤ Ct * T.coup M j :=
      (sum_le_sum_of_subset_of_nonneg (fun l hl => mem_Icc.mpr
        ⟨(mem_Ico.mp hl).1, (mem_Ico.mp hl).2.le.trans hi⟩) (fun l _ _ => sq_nonneg (T.coup M l))).trans
        (hsum j hjM)
    have hd := (gauss_telescope (T.nu M) (T.coup M) hji
      (fun l _ hli => hδν l (hli.trans_le hi))).trans (mul_le_mul_of_nonneg_left hsum' hA.le)
    rw [abs_sub_comm]
    linarith only [hratio', hd]
  have hDom := flowInDomain_of_flowDomain h10 b Q M (mass := T.lam M) hg
  have hCA : IsChain b Q M k M HA :=
    ⟨hkM, le_rfl, fun i _ hi => hDom.1 i hi,
      fun i _ hi => by rw [← hstepEq i hi]; exact hDom.2 i hi,
      fun i _ hi => ⟨0, fun φ => by dsimp only [HA]; rw [add_zero, ← hstepEq i hi, flowEnergy_succ b Q M (T.lam M) g i hi]⟩⟩
  have hCB : IsChain b Q M k M HB := h8 b hodd Q M k M hkM le_rfl _ θ (by linarith [hv'.1]) hθ.1
  have hCov (i : ℕ) (hi : i ≤ M) := (hRef b hb hodd).1 (levelSide Q b M i)
    (hratio.2.2.1.mul_right _) i (T.nu M j) hv'
    (s.sched i) ⟨s.sched_pos i, by
      have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast bpos
      change θ * (b : ℝ) ^ (2 * ((i : ℤ) - M)) ≤ 1
      exact (mul_le_of_le_one_right hθ.1.le (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans
        (hθ.2.trans (by norm_num))⟩
  have hLaw (i : ℕ) (hi : i ≤ M) :
      gibbsLaw (HB i) = refLaw b i (levelSide Q b M i) (T.nu M j) (s.sched i) :=
    gauss_quadratic_law h9 (hCov i hi).1
  have h₁ (i : ℕ) (_ : k ≤ i) (hi : i < M) :
      IsChainEnergy cst b i _ ε₀ (HA i) ∧ IsChainEnergy cst b i _ ε₀ (HB i) := by
    have hh := hRaw i hi.le
    rw [(hEq i hi.le).1, (hEq i hi.le).2] at hh
    refine ⟨Or.inl ⟨_, ?_, (hWin i hi.le).2.1, _, _, metric_sched_small hθ.1 hi, hh.1⟩,
      Or.inr ⟨_, hv', _, ⟨s.sched_pos i, metric_sched_small hθ.1 hi⟩, 0, fun φ => (add_zero _).symm⟩⟩
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hWin i hi.le).2.2.2.2.2.1) hK.le).trans heps
  obtain ⟨hProb, hS3⟩ := hMom T M hM
  have h₂ (i : ℕ) (_ : k ≤ i) (hi : i ≤ M) (x : TorusSite (levelSide Q b M i)) :
      (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HA i)) +
        ∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HB i) ≤ ENNReal.ofReal CH := by
    let : IsProbabilityMeasure (levelLaw b Q M (T.lam M) g i) := hProb i hi
    obtain ⟨⟨hint, hbound⟩, _⟩ := metric_level_exponential_moments hCm hS3 i hi x 8
    have hDiag : refCov b i (levelSide Q b M i) (T.nu M j) (s.sched i) x x ≤ B := by
      have h := (hCov i hi).2.2.2.2.2.2.2.1 (s.one_le_sched_mul_sq (Q := Q) hratio hi) x x
      exact (le_abs_self _).trans (h.trans (div_le_self hB.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))))
    rw [hLaw i hi]
    dsimp only [CH]
    rw [ ENNReal.ofReal_add (by positivity) (by positivity)]
    change (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂levelLaw b Q M (T.lam M) g i) + _ ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact add_le_add (ENNReal.ofReal_le_ofReal hbound) (gauss_ref_lintegral (hCov i hi).1 x hDiag)
  have h₃ (i : ℕ) (hki : k ≤ i) (hi : i < M) :
      0 ≤ a i ∧ DerivBound (ρ' / 4) 1 (fun φ => HA i φ - HB i φ) (a i) ∧
        DerivBound (ρ' / 4) 2 (fun φ => HA i φ - HB i φ) (a i) := by
    have hd := (hDiff T M i hM hi.le).2 (T.nu M j) hv
    have hs := (hWin i hi.le).2.1.2.1.1
    have hcoef : Cd * (T.coup M i + |T.nu M j - T.nu M i|) ≤ a i := by
      dsimp only [a, R]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hDi i (hjk.trans hki) hi.le) hCd.le
    have hbound {l : ℕ} (xs : Fin l → TorusSite (levelSide Q b M i)) (φ : TorusField _) :
        Cd * (T.coup M i + |T.nu M j - T.nu M i|) * envGrowth (ρd / 4) 1 xs φ ≤
          a i * envGrowth (ρ' / 4) 1 xs φ :=
      mul_le_mul hcoef (stepCCont_envGrowth_mono xs (by linarith only [hrSmall]) φ)
        (gauss_envGrowth_nonneg xs φ) (by dsimp only [a]; positivity)
    refine ⟨by dsimp only [a]; positivity, gauss_difference_deriv hs ?_ ?_ ?_⟩
    · exact (hCov i hi.le).1.inv.isHermitian
    · exact fun φ x => ((hd φ).1 x).trans (hbound _ _)
    · exact fun φ x y => ((hd φ).2 x y).trans (hbound _ _)
  have hcomp := (hChain Q hratio.2.2.1 M k M le_rfl HA HB a hCA hCB h₁ h₂ h₃).1
  refine ⟨hDom, hv', fun F f hf => ?_⟩
  have hh := hcomp k le_rfl hkM F f hf
  rw [hLaw k hkM] at hh
  refine ⟨hh.1, hh.2.1, hh.2.2.trans ?_⟩
  have hstar : 0 ≤ starSum f := sum_nonneg fun x _ => sum_nonneg fun y _ => hf.2.1 x y
  have hgeom : ∑ i ∈ Ico k M, (1 / 2 : ℝ) ^ (i - k) * a i ≤ 2 * (R * T.coup M j) := by
    simp only [a, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (gauss_geom_sum k M) (by positivity)
  have ht : 0 ≤ (1 / 2 : ℝ) ^ (M - k) := by positivity
  apply mul_le_mul_of_nonneg_right _ hstar
  let q : ℝ := (1 / 2) ^ (M - k)
  have he : 2 * (R * T.coup M j) + q ≤ (2 * R + 1) * (T.coup M j + q) := by
    have hz : 0 ≤ R * q := mul_nonneg hR.le ht
    nlinarith only [hgj, hz]
  calc
    _ ≤ Cchain * (2 * (R * T.coup M j) + q) :=
      mul_le_mul_of_nonneg_left (add_le_add hgeom (le_refl q)) hCchain.le
    _ ≤ Cchain * ((2 * R + 1) * (T.coup M j + q)) := mul_le_mul_of_nonneg_left he hCchain.le
    _ = _ := by rw [mul_assoc]

private theorem gauss_tuned_lower (hTune : TunedMass.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M j : ℕ), 1 ≤ M → j ≤ M → c / (g⁻¹ + j) ≤ T.coup M j := by
  unfold TunedMass.Stmt at hTune
  obtain ⟨ρ, hTune⟩ := hTune.exists
  unfold TunedSetup.Eventually
  filter_upwards [hTune] with κ hTune
  obtain ⟨δ, hTune⟩ := hTune.exists
  obtain ⟨Λ, hTune⟩ := hTune.exists
  obtain ⟨ρ', hTune⟩ := hTune.exists
  filter_upwards [hTune, eventually_ge_atTop (3 : ℕ)] with b hTune hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hTune hodd] with θ hTune
  obtain ⟨Λ', hTune⟩ := hTune.exists
  obtain ⟨ς, hTune⟩ := hTune.exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, c, hc, _, _, hTune⟩ := (hTune Q hratio).exists
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune] with W hTune
  refine ⟨c, hc, hTune.mono ?_⟩
  intro g hTune T M j hM hj
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, W, bpos, Qpos⟩
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨α, β, hα, hβ, hUnique, hInfo⟩ := (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hCoords⟩ := hUnique.exists_isFlowCoords
  have hEq := metric_tuned_coordinates D T M hM s rfl rfl hα hβ hUnique ν rem gm hCoords
  have hh := ((hInfo ν rem gm hCoords).2.2.2.2 j hj).2.2.2.1
  simpa only [(hEq j hj).2] using hh

/-- Proposition 11.4, Wick moments at level `j`. -/
public theorem wickMoments_of (h1 : GaussianChainComparison.Stmt) (h2 : GaussianReference.Stmt)
    (h3 : TunedMass.Stmt) (h4 : GaussianCumulants.Stmt) : WickMoments.Stmt := by
  obtain ⟨_, _, B, hB, hRef⟩ := h2
  have hLower := gauss_tuned_lower h3
  unfold WickMoments.Stmt
  unfold GaussianChainComparison.Stmt at h1
  unfold TunedSetup.Eventually at h1 hLower ⊢
  filter_upwards [h1, hLower] with κ hCmp hLower
  filter_upwards [hCmp, hLower, eventually_ge_atTop (3 : ℕ)] with b hCmp hLower hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  have hθa : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hCmp bpos hodd, hLower bpos hodd, hθa] with θ hCmp hLower hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hCmp Q Qpos hratio, hLower Q Qpos hratio] with Cbar hCmp hLower
  filter_upwards [hCmp, hLower] with W hCmp hLower
  obtain ⟨C, hC, hCmp⟩ := hCmp
  obtain ⟨c, hc, hLower⟩ := hLower
  let E := 16 + 24 * B
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨2 * C * E, by positivity, ?_⟩
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hCmp, hLower, hpos] with g hCmp hLower hg
  intro T j
  have hfloor : 0 < c / (g⁻¹ + (j : ℝ)) := by positivity
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually_le_const hfloor)
  refine ⟨max 1 (j + n), fun M hM => ?_⟩
  have hM₁ : 1 ≤ M := (le_max_left ..).trans hM
  have hjn : j + n ≤ M := (le_max_right ..).trans hM
  have hjM : j ≤ M := by omega
  have htail : (1 / 2 : ℝ) ^ (M - j) ≤ T.coup M j :=
    (hn _ (by omega)).trans (hLower T M j hM₁ hjM)
  obtain ⟨hDom, hν, hCmp⟩ := hCmp T M j j hM₁ le_rfl hjM
  let s := Stop.last b θ M hM₁ hb hodd hratio.1
  let S := refCov b j (levelSide Q b M j) (T.nu M j) (s.sched j)
  have ht : s.sched j ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos j, by
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast bpos
    change θ * (b : ℝ) ^ (2 * ((j : ℤ) - M)) ≤ 1
    exact (mul_le_of_le_one_right hratio.1.le (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans hθ.le⟩
  have hcov := (hRef b hb hodd).1 (levelSide Q b M j) (hratio.2.2.1.mul_right _)
    j (T.nu M j) hν _ ht
  have hentry (x y : TorusSite (levelSide Q b M j)) : |S x y| ≤ B :=
    (hcov.2.2.2.2.2.2.2.1 (s.one_le_sched_mul_sq hratio hjM) x y).trans
      (div_le_self hB.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
  refine ⟨hM₁, hjM, hDom, hν, fun d hd xs => ?_⟩
  obtain ⟨f, hf, hfs⟩ := gauss_wick_star S hB.le hentry d hd xs
  obtain ⟨hint, _, hbnd⟩ := hCmp _ f hf
  have hm := gauss_wick_mean h4 hcov.1.posSemidef d hd xs
  change (∫ φ, wickProduct S d xs φ ∂refLaw b j (levelSide Q b M j) (T.nu M j) (s.sched j)) = 0 at hm
  change |(∫ φ, wickProduct S d xs φ ∂T.law M j) -
    ∫ φ, wickProduct S d xs φ ∂refLaw b j (levelSide Q b M j) (T.nu M j) (s.sched j)| ≤ _ at hbnd
  rw [hm, sub_zero] at hbnd
  refine ⟨hint, hbnd.trans ?_⟩
  have hg' : 0 ≤ T.coup M j := (show 0 ≤ (1 / 2 : ℝ) ^ (M - j) by positivity).trans htail
  have hcoef : C * (T.coup M j + (1 / 2 : ℝ) ^ (M - j)) ≤ 2 * C * T.coup M j := by
    nlinarith only [mul_le_mul_of_nonneg_left htail hC.le]
  have hsum : 0 ≤ starSum f := sum_nonneg fun x _ => sum_nonneg fun z _ => hf.2.1 x z
  exact (mul_le_mul hcoef hfs hsum (by positivity)).trans_eq (by ring)

end Phi44.Proofs
