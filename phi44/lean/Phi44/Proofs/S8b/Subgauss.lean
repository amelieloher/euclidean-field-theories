module

public import Phi44.Statements.S8b.OddObservables
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.S8b.Subgauss.LevelStep
import Phi44.Proofs.S8b.Subgauss.Spin

/-! Lemma 8.19 (paper lines 2490–2503), with constants uniform over the stops. -/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology Matrix

namespace Phi44.Proofs

open Subgauss

private theorem step_admissible_transport {b N N' m : ℕ} [NeZero b] [NeZero N] [NeZero N']
    {k : AdmConstants} {ε : ℝ} (e : N = N') {H : TorusField N → ℝ}
    (h : IsStepAdmissible k b m N ε H) :
    IsStepAdmissible k b m N' ε (transportEnergy e H) := by
  subst N'
  exact h

private theorem hessian_origin_transport {b N N' m : ℕ} [NeZero b] [NeZero N] [NeZero N']
    {ν t a ϱ' : ℝ} (e : N = N') {H : TorusField N → ℝ}
    (h : ∀ x y, |hessian H 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ a * env ϱ' 1 ![x, y]) :
    ∀ x y, |hessian (transportEnergy e H) 0 x y - (refCov b m N' ν t)⁻¹ x y| ≤
      a * env ϱ' 1 ![x, y] := by
  subst N'
  exact h

private theorem energy_regular_transport {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') {H : TorusField N → ℝ}
    (h : IsRegularEnergy H) : IsRegularEnergy (transportEnergy e H) := by
  subst N'
  exact h

private theorem mixture_of_step_admissible {b N m : ℕ} [NeZero b] [NeZero N]
    {k : AdmConstants} {ε ε₀ : ℝ} {H : TorusField N → ℝ}
    (h : IsStepAdmissible k b m N ε H) (hε : ε ≤ ε₀) :
    IsMixture k b m N ε₀ H := by
  refine ⟨0, subset_convexHull ℝ _ ?_⟩
  have hh := IsMixtureComponent.shifted H ε 0 0 hε h
  simpa only [add_zero, zero_dotProduct, sub_zero, Set.mem_ofPred_eq] using hh

private theorem sqrt_ge_one {s : ℝ} (hs : 2 ≤ s) : 1 ≤ Real.sqrt s := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ s by linarith)

private theorem half_recursion {D L s R : ℝ} (hD : 0 < D) (hs : 2 ≤ s)
    (hL : 4 * Real.sqrt D + 2 ≤ L) (hR : R ≤ 1 / 2) :
    2 * Real.sqrt (D * s) + 1 + R * (L * Real.sqrt s) ≤ L * Real.sqrt s := by
  have hL₀ : 0 ≤ L := (by positivity : 0 ≤ 4 * Real.sqrt D + 2).trans hL
  rw [Real.sqrt_mul hD.le]
  nlinarith only [sqrt_ge_one hs, mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg s),
    mul_le_mul_of_nonneg_right hR (show 0 ≤ L * Real.sqrt s by positivity)]

/-- The uniform coordinate moments of the stopped flow and of the bare spins. -/
public theorem levelMoments_of (h1 : Phi44.TunedMass.Stmt) (h2 : Phi44.BoundsAtEveryField.Stmt)
    (h3 : Phi44.BrascampLieb.Stmt) (h4 : Phi44.ConditionalLawBounds.Stmt)
    (h5 : Phi44.SubGaussian.ofTiltedVariance.Stmt) (h6 : Phi44.FirstObservationPosterior.site.Stmt)
    (h7 : Phi44.FlowDomain.Stmt) (h8 : Phi44.LevelLawChain.Stmt)
    (h9 : Phi44.ObservationPosterior.Stmt) : Phi44.LevelMoments.Stmt := by
  classical
  unfold TunedMass.Stmt at h1
  unfold ConditionalLawBounds.Stmt at h4
  obtain ⟨c, hc, h2⟩ := h2
  obtain ⟨c₀, h4, hc₀⟩ := (h4.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
  obtain ⟨ϱ, h1, h2, h4⟩ := (h1.and (h2.and h4)).exists
  obtain ⟨κ, h1, h2, h4⟩ := (h1.and (h2.and h4)).exists
  obtain ⟨δ, h1, h2, h4⟩ := (h1.and (h2.and h4)).exists
  obtain ⟨Λ, h1, h2, h4⟩ := (h1.and (h2.and h4)).exists
  obtain ⟨ζ, h4, hζ⟩ := (h4.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
  obtain ⟨ϱ', h1, h2, h4⟩ := (h1.and (h2.and h4)).exists
  obtain ⟨A, hA, h2⟩ := h2
  obtain ⟨D, hD, h4⟩ := h4
  unfold LevelMoments.Stmt
  filter_upwards [h1, h4, coarse_weights hD hc₀ hζ, eventually_ge_atTop (3 : ℕ)] with b h1 h4 hRow hb
  intro _ hOdd
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  obtain ⟨ε₀, h4, hε₀⟩ := (h4.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
  filter_upwards [h1 hOdd, h2 b hb hOdd, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with θ h1 h2 hθ
  obtain ⟨Λ', h1, h2⟩ := (h1.and h2).exists
  obtain ⟨ς, h1, h2⟩ := (h1.and h2).exists
  obtain ⟨_, _, h2, h2Step⟩ := h2
  intro Q _ hQ
  obtain ⟨K, h1, hK⟩ := ((h1 Q hQ).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨_, _, C, hC, h1⟩ := h1
  let a := c * (θ / (b : ℝ) ^ 2) / 2
  have ha : 0 < a := by dsimp [a]; positivity [hθ.1]
  let L := max (2 * Real.sqrt a⁻¹) (4 * Real.sqrt D + 2)
  have hL : 0 < L := (by positivity : 0 < 2 * Real.sqrt a⁻¹).trans_le (le_max_left _ _)
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with Cbar h1 hCbar
  filter_upwards [h1] with K' h1
  refine ⟨2 + 2 * L, by positivity, ?_⟩
  let g₁ := (ε₀ / K) ^ 2 / 2
  let g₂ := a / (2 * A * C)
  let g₃ := Cbar⁻¹
  have hg₁ : 0 < g₁ := by dsimp [g₁]; positivity
  have hg₂ : 0 < g₂ := by dsimp [g₂]; positivity
  have hg₃ : 0 < g₃ := by dsimp [g₃]; positivity
  filter_upwards [h1, Ioo_mem_nhdsGT hg₁, Ioo_mem_nhdsGT hg₂, Ioo_mem_nhdsGT hg₃] with g h1 hgε hga hgm
  intro M stop mass hMass
  have hg := hgε.1
  obtain ⟨α, β, hα, hβ, hUnique, hTune⟩ := (h1 M stop).2 mass hMass
  obtain ⟨ν, r, gm, hCoords⟩ := hUnique.exists_isFlowCoords
  have hT := hTune ν r gm hCoords
  have hW (j : ℕ) (hj : j ≤ stop.n) := (hT.1 j hj).2.2.2 mass ⟨hα, hβ⟩
  have hB (j : ℕ) (hj : j ≤ stop.n) := (hT.2.2.2.2 j hj).1
  have hHess (j : ℕ) (hj : j ≤ stop.n) := (hT.2.2.2.2 j hj).2.1
  have hgm_hi (j : ℕ) (hj : j ≤ stop.n) : gm j mass ≤ 2 * g := (hW j hj).2.2.2.2.2.1
  have hgm_pos (j : ℕ) (hj : j ≤ stop.n) : 0 < gm j mass := (hW j hj).2.2.2.2.1
  have hEven (j : ℕ) : Even (levelSide Q b M j) := by
    unfold levelSide
    exact hQ.2.2.1.mul_right _
  have hReg (j : ℕ) (hj : j ≤ stop.n) : IsRegularEnergy (flowEnergy b Q M mass g j) :=
    (hW j hj).2.1.2.1
  have hεsize (j : ℕ) (hj : j ≤ stop.n) : K * Real.sqrt (gm j mass) ≤ ε₀ := by
    have h := hgm_hi j hj
    have hsq : gm j mass ≤ (ε₀ / K) ^ 2 := by dsimp [g₁] at hgε; linarith only [h, hgε.2]
    have hroot := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hroot
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < K)).mp hroot
  have hPert (j : ℕ) (hj : j ≤ stop.n) : A * (C * gm j mass) ≤ a := by
    have hh := mul_le_mul_of_nonneg_left (hgm_hi j hj) (show 0 ≤ A * C by positivity)
    have hcut := (le_div_iff₀ (by positivity : 0 < 2 * A * C)).mp hga.2.le
    nlinarith only [hh, hcut]
  have hDom := h7 b Q M mass g hg
  have hProb (j : ℕ) (hj : j ≤ stop.n) : IsProbabilityMeasure (levelLaw b Q M mass g j) :=
    (hDom.2.2.1 j (hj.trans stop.n_le)).isProbabilityMeasure
  refine ⟨hProb, hDom.1.isProbabilityMeasure, ?_⟩
  intro s hs
  have hs₀ : 0 < s := by linarith
  have hTerm :
      ∀ x : TorusSite (levelSide Q b M stop.n),
        eLpNorm' (fun z => z x) s (levelLaw b Q M mass g stop.n) ≤ ENNReal.ofReal (L * Real.sqrt s) := by
    let j := stop.n
    let H := flowEnergy b Q M mass g j
    have hR := hReg j le_rfl
    have hSmooth : ContDiff ℝ 2 H := hR.1.of_le (by simp)
    have hbnd := h2 (levelSide Q b M j) (hEven j) j _ H (hW j le_rfl).2.1
      (ν j mass) (hB j le_rfl).1 (stop.sched j) (hB j le_rfl).2.1
      (C * gm j mass) (mul_nonneg hC.le (hgm_pos j le_rfl).le) (hHess j le_rfl)
    have hcut : a ≤ c * stop.sched j / 2 := by
      dsimp [a, j]
      rw [stop.sched_n]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left stop.lower hc.le) (by norm_num)
    have hh := terminal_hessian hSmooth ((hc : 0 < c)) ((hPert j le_rfl).trans hcut) (fun z => (hbnd z).1)
    have hh' : HessianGE a H := fun z v =>
      (mul_le_mul_of_nonneg_right hcut (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hh z v)
    intro x
    have he := terminal_exp h3 h5 ha hSmooth hh' hR.2.1 x
    refine (moment_of_exp (measurable_pi_apply x) (inv_pos.mpr ha) hs (fun t => (he t).1)
      (fun t => (he t).2.trans ?_)).trans ?_
    · have hle : Real.exp (a⁻¹ * t ^ 2 / 2) ≤ Real.exp (a⁻¹ * t ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg t)])
      linarith only [hle, Real.exp_nonneg (a⁻¹ * t ^ 2)]
    · rw [Real.sqrt_mul (inv_nonneg.mpr ha.le), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hStep (j : ℕ) (hj : j < stop.n)
      (hNext : ∀ y : TorusSite (levelSide Q b M (j + 1)),
        eLpNorm' (fun p => p y) s (levelLaw b Q M mass g (j + 1)) ≤ ENNReal.ofReal (L * Real.sqrt s)) :
      ∀ x : TorusSite (levelSide Q b M j),
        eLpNorm' (fun z => z x) s (levelLaw b Q M mass g j) ≤ ENNReal.ofReal (L * Real.sqrt s) := by
    have hjM : j + 1 ≤ M := (Nat.succ_le_of_lt hj).trans stop.n_le
    let N := levelSide Q b M (j + 1)
    let e : levelSide Q b M j = b * N := levelSide_succ Q b M j hjM
    let V := stepEnergy b Q M mass g j
    have hVeq : V = transportEnergy e (flowEnergy b Q M mass g j) := stepEnergy_eq _ _ _ _ _ _ hjM
    have hV : IsRegularEnergy V := hVeq ▸ energy_regular_transport e (hReg j hj.le)
    have hVm := hV.1.continuous.measurable
    have hz : fderiv ℝ V 0 = 0 := even_fderiv_zero (hV.1.differentiable (by simp) 0) hV.2.1
    have ht : stop.sched j ≤ θ / (b : ℝ) ^ 2 := by
      apply (le_div_iff₀ (pow_pos hb₀ 2)).mpr
      rw [mul_comm, ← stop.sched_succ (NeZero.ne b)]
      exact (hB (j + 1) (Nat.succ_le_of_lt hj)).2.1.2
    have hStepAdm : IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b j (b * N)
        (K * Real.sqrt (gm j mass)) V := by
      rw [hVeq]
      exact step_admissible_transport e ⟨(hW j hj.le).2.1, ν j mass, stop.sched j, ht, hB j hj.le⟩
    have hOrigin : ∀ x y, |hessian V 0 x y - (refCov b j (b * N) (ν j mass) (stop.sched j))⁻¹ x y| ≤
        (C * gm j mass) * env ϱ' 1 ![x, y] := by
      rw [hVeq]
      exact hessian_origin_transport e (hHess j hj.le)
    have hscale : a ≤ c * ((b : ℝ) ^ 2)⁻¹ := by
      have hθ₂ : θ ≤ 2 := by linarith only [hθ.2]
      calc
        a ≤ c * (2 / (b : ℝ) ^ 2) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hθ₂ (by positivity)) hc.le)
            (by norm_num)
        _ = c * ((b : ℝ) ^ 2)⁻¹ := by simp only [div_eq_mul_inv]; ring
    have hGram := h2Step N (hEven (j + 1)) j _ V hStepAdm.1
      (ν j mass) (hB j hj.le).1 (stop.sched j) (hB j hj.le).2.1 (C * gm j mass)
      (mul_nonneg hC.le (hgm_pos j hj.le).le) hOrigin ((hPert j hj.le).trans hscale)
    have hProbCond (p : TorusField N) : IsProbabilityMeasure (conditionalLaw b V p) := by
      have hDiff : ContDiff ℝ 2 V := hV.1.of_le (by simp)
      have hCond : ContDiff ℝ 2 (conditionalPotential b V p) := by
        unfold conditionalPotential Matrix.mulVec dotProduct
        fun_prop
      exact (h3 (TorusSite (b * N)) _ _ (by positivity) hCond
        (conditional_hessian hDiff hc.le hGram p)).1.isProbabilityMeasure
    have hMix := mixture_of_step_admissible hStepAdm (hεsize j hj.le)
    have hData := h4 θ ⟨hθ.1, hθ.2.le⟩ Λ' ς hOdd N (hEven (j + 1)) j V hMix
    let : IsProbabilityMeasure (levelLaw b Q M mass g (j + 1)) := hProb _ (Nat.succ_le_of_lt hj)
    let : IsProbabilityMeasure (gibbsLaw V) := by
      rw [hVeq, ← gibbs_transport e]
      let : IsProbabilityMeasure (gibbsLaw (flowEnergy b Q M mass g j)) := hProb _ hj.le
      infer_instance
    intro x
    let i := siteCast e x
    let w (y : TorusSite N) := D * (b : ℝ) ^ (-ζ) * Real.exp (-c₀ * torusDist i (scaleSite b y) / b)
    have hM p := (hData p).2.2.2.2.2 hz i
    have hMean (p : TorusField N) : |∫ z, z i ∂conditionalLaw b V p| ≤ 1 + ∑ y, w y * |p y| := by
      simpa only [w, Finset.mul_sum, mul_assoc] using hM p
    have hFine := fine_bound hVm hs hD (show 0 ≤ L * Real.sqrt s by positivity) i
      (fun y => by dsimp [w]; positivity) hProbCond
      (fun p => (hData p).2.2.2.2.1 i) hMean hNext
    rw [level_bind h8 h9 hg hjM hVm] at hFine
    change eLpNorm' (fun z => z x) s (gibbsLaw (flowEnergy b Q M mass g j)) ≤ _
    rw [norm_transport e, ← hVeq]
    exact hFine.trans (ENNReal.ofReal_le_ofReal (half_recursion hD hs (le_max_right _ _) (hRow N i)))
  have hAll (j : ℕ) (hj : j ≤ stop.n) :
      ∀ x : TorusSite (levelSide Q b M j),
        eLpNorm' (fun z => z x) s (levelLaw b Q M mass g j) ≤ ENNReal.ofReal (L * Real.sqrt s) := by
    induction hj using Nat.decreasingInduction with
    | self => exact hTerm
    | of_succ j hj ih => exact hStep j hj ih
  constructor
  · intro j hj x
    exact (hAll j hj x).trans (ENNReal.ofReal_le_ofReal (by
      nlinarith only [mul_nonneg (show 0 ≤ 2 + L by positivity) (Real.sqrt_nonneg s)]))
  · intro x
    have hm : -1 ≤ mass := by
      have hh := (abs_le.mp hMass.1.1).1
      have ht := (hB 0 (Nat.zero_le _)).2.1
      have hband : 0 ≤ bandCentre (schedAt b stop.n stop.θ' 0) := by
        rw [← stop.sched_eq]
        exact div_nonneg ht.1.le (by linarith only [ht.2, hθ.2])
      have hcg : Cbar * g ≤ 1 := by
        have h : g < 1 / Cbar := by simpa only [one_div] using hgm.2
        have h := (lt_div_iff₀ (by positivity : 0 < Cbar)).mp h
        nlinarith only [h]
      nlinarith only [hh, hband, hcg]
    have h0 := hAll 0 (Nat.zero_le _) x
    rw [(h8 b Q M mass g hg).2.2.2.1] at h0
    have hSpin := spin_bound h3 h5 h6 hm hg hs (show 0 ≤ L * Real.sqrt s by positivity) x h0
    rw [show 2 * Real.sqrt s + 2 * (L * Real.sqrt s) = (2 + 2 * L) * Real.sqrt s by ring] at hSpin
    exact hSpin

end Phi44.Proofs
