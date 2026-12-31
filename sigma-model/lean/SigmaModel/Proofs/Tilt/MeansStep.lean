module

public import SigmaModel.Statements.Tilt.GrowthAssembly
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# TiltGrowthStep from the means and the variance, P2:L5508–5522
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal
open SigmaModel.CompactGridFacts

namespace SigmaModel

namespace Tilt.StepAsm

theorem nu_le_one {n : ℕ} (hn : 3 ≤ n) : spinNu n 1 ≤ 1 := by
  unfold spinNu harmonicExponent
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ) - 2 := by linarith
  push_cast
  rw [div_div, div_le_one (by positivity)]
  nlinarith

/-- Second order expansion of an exponential moment of a function bounded above. -/
theorem exp_moment {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → ℝ) (hF : Measurable F) (M p : ℝ) (hp : 0 ≤ p)
    (h0 : ∀ᵐ v ∂μ, 0 ≤ F v) (hM : ∀ᵐ v ∂μ, F v ≤ M) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (p*F v)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (p*(∫ v, F v ∂μ) +
        p^2*Real.exp (p*M) * ProbabilityTheory.variance F μ)) := by
  set m := ∫ v, F v ∂μ with hm
  have hbd : ∀ᵐ v ∂μ, ‖F v‖ ≤ M := by
    filter_upwards [h0, hM] with v h1 h2
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]
  have hL2 : MemLp F 2 μ := (MemLp.of_bound hF.aestronglyMeasurable M hbd)
  have hint : Integrable F μ := hL2.integrable one_le_two
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  have hint2 : Integrable (fun v => (F v - m)^2) μ :=
    (hL2.sub (memLp_const m)).integrable_sq
  have hvar : ProbabilityTheory.variance F μ = ∫ v, (F v - m)^2 ∂μ :=
    ProbabilityTheory.variance_eq_integral hF.aemeasurable
  have hexp : ∀ x : ℝ, ∀ K : ℝ, 0 ≤ K → x ≤ K → Real.exp x ≤ 1 + x + x^2*Real.exp K := by
    intro x K hK hx
    rcases le_total x 0 with h | h
    · have h1 : Real.exp x ≤ 1 + x + x^2/2 := by
        have := Real.quadratic_le_exp_of_nonneg (x := -x) (by linarith)
        rw [Real.exp_neg] at this
        have hpos := Real.exp_pos x
        have h3 : (1 + -x + (-x)^2/2) * Real.exp x ≤ 1 := by
          calc _ ≤ (Real.exp x)⁻¹ * Real.exp x := by gcongr
            _ = 1 := inv_mul_cancel₀ hpos.ne'
        nlinarith [sq_nonneg (x^2), sq_nonneg x, mul_nonneg (sq_nonneg x) (sq_nonneg x)]
      have h2 : 1 ≤ Real.exp K := Real.one_le_exp hK
      nlinarith [sq_nonneg x]
    · have h1 : Real.exp x - 1 - x ≤ x^2*Real.exp x := by
        have := Real.add_one_le_exp (-x)
        rw [Real.exp_neg] at this
        have hpos := Real.exp_pos x
        have h4 : 1 - x ≤ (Real.exp x)⁻¹ := by linarith
        have h5 : (1-x)*Real.exp x ≤ 1 := by
          calc _ ≤ (Real.exp x)⁻¹ * Real.exp x := by gcongr
            _ = 1 := inv_mul_cancel₀ hpos.ne'
        nlinarith [mul_nonneg h (sub_nonneg.mpr (Real.add_one_le_exp x))]
      have : Real.exp x ≤ Real.exp K := Real.exp_le_exp.mpr hx
      nlinarith [sq_nonneg x]
  have hM0 : 0 ≤ M := by
    obtain ⟨v, h1, h2⟩ := (h0.and hM).exists
    linarith
  have hpt : ∀ᵐ v ∂μ, Real.exp (p*F v) ≤
      Real.exp (p*m)*(1 + p*(F v - m) + p^2*Real.exp (p*M)*(F v - m)^2) := by
    filter_upwards [hM] with v h2
    have h3 := hexp (p*(F v - m)) (p*M) (by positivity) (by nlinarith)
    have e : Real.exp (p*F v) = Real.exp (p*m)*Real.exp (p*(F v - m)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have := Real.exp_pos (p*m)
    refine mul_le_mul_of_nonneg_left (h3.trans (le_of_eq (by ring))) this.le
  have hi1 : Integrable (fun v => F v - m) μ := hint.sub (integrable_const m)
  have hrhs : Integrable (fun v => Real.exp (p*m)*(1 + p*(F v - m) +
      p^2*Real.exp (p*M)*(F v - m)^2)) μ :=
    ((((integrable_const (1:ℝ)).add (hi1.const_mul p))).add
      (hint2.const_mul _)).const_mul _
  have hint3 : ∫ v, Real.exp (p*m)*(1 + p*(F v - m) + p^2*Real.exp (p*M)*(F v - m)^2) ∂μ =
      Real.exp (p*m)*(1 + p^2*Real.exp (p*M)*ProbabilityTheory.variance F μ) := by
    have a1 : Integrable (fun v => 1 + p*(F v - m)) μ :=
      (integrable_const (1:ℝ)).add (hi1.const_mul p)
    have a2 : Integrable (fun v => p^2*Real.exp (p*M)*(F v - m)^2) μ := hint2.const_mul _
    have a3 : Integrable (fun v => p*(F v - m)) μ := hi1.const_mul p
    rw [integral_const_mul, integral_add a1 a2, integral_add (integrable_const _) a3,
      integral_const_mul, integral_const_mul, hvar, integral_sub hint (integrable_const _)]
    simp [← hm]
  calc (∫⁻ v, ENNReal.ofReal (Real.exp (p*F v)) ∂μ)
      ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (p*m)*(1 + p*(F v - m) +
          p^2*Real.exp (p*M)*(F v - m)^2)) ∂μ :=
        lintegral_mono_ae (hpt.mono fun v h => ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (Real.exp (p*m)*(1 + p^2*Real.exp (p*M)*
          ProbabilityTheory.variance F μ)) := by
        rw [← hint3, ofReal_integral_eq_lintegral_ofReal hrhs]
        filter_upwards [hpt] with v h
        exact (Real.exp_pos _).le.trans h
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (p^2*Real.exp (p*M)*ProbabilityTheory.variance F μ)]

theorem measurable_edgeCost {R n : ℕ} [NeZero R] (y : Site R R) :
    Measurable fun v : Config (Site R R) n => edgeCost v y := by
  unfold edgeCost Grad.edgeVariation
  refine Finset.measurable_fun_sum _ fun z _ => ?_
  refine measurable_const.mul (Measurable.pow_const (Measurable.sqrt ?_) 2)
  refine Finset.measurable_fun_sum _ fun w _ => ?_
  split_ifs
  · fun_prop
  · exact measurable_const

theorem one_le_gain {n : ℕ} {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid) (hg : g.Legal)
    (hL : 10 ≤ g.L) (v : Config g.X n) (y : g.Y) (h : 0 < ‖g.mean φ v y‖) :
    1 ≤ gain g φ v y := by
  unfold gain
  refine (one_le_inv₀ h).mpr ?_
  unfold Grid.mean
  refine (norm_sum_le _ _).trans ?_
  have : ∀ x, ‖g.Q φ y x • (v x : Amb n)‖ = g.Q φ y x := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Q_nonneg hφ g y x)]
    simp
  simp_rw [this]
  exact (Q_sum hφ hg hL y).le

theorem half_le_mean (r : Cal.Rules) {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (hD : r.ChainInput D) (i : Fin s.J)
    (v : Cal.Level s true i.castSucc) (hv : v ∈ Cal.levelSupport D r.t true i.castSucc)
    (y : (s.grid hs true i).Y) : 1/2 ≤ ‖(s.grid hs true i).mean r.φ v y‖ := by
  let := (D.steps true i).order
  have hmean := ((hD.2.2.2.2.2.2.1 true).2.2.1 i).2.2.1.2.2.2.2.2.2.2.1
  have hc : Continuous fun q : Config (s.grid hs true i).X s.n =>
        ‖(s.grid hs true i).mean r.φ q y‖ := by
    unfold Grid.mean; fun_prop
  have hcl : IsClosed {q : Config (s.grid hs true i).X s.n |
      1/2 ≤ ‖(s.grid hs true i).mean r.φ q y‖} := isClosed_le continuous_const hc
  have hsub : Cal.levelSupport D r.t true i.castSucc ⊆
      {q : Config (s.grid hs true i).X s.n | 1/2 ≤ ‖(s.grid hs true i).mean r.φ q y‖} := by
    unfold Cal.levelSupport
    refine closure_minimal ?_ hcl
    intro q hq
    refine (hmean q ?_ y).le
    by_contra hcon
    simp only [Set.mem_ofPred_eq, compactWeight] at hq
    split_ifs at hq with h
    · exact hcon h
    · exact lt_irrefl _ hq
  exact hsub hv

theorem step_arith (Cs lam CL γ ν W B u τ d L2 I m1 m2 Va V P : ℝ) (p : ℝ) (hp : 0 < p)
    (hlam : lam = 8*Cs) (hCs : 0 < Cs) (hB : 1 ≤ B) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hν : ν ≤ 1) (h1 : Cs*(1+lam) ≤ γ/12) (h2 : 4*Cs ≤ L2) (h3 : (1+lam)*CL*τ ≤ lam/4)
    (h4 : W/B ≤ γ/24) (h5 : W/B ≤ lam/4) (h6 : (1+lam)*CL*u ≤ γ/24)
    (hI : I = m1 + lam*m2)
    (hm1 : m1 ≤ (ν*γ+Cs)/B + Cs*d + CL*(B⁻¹*u + τ*d))
    (hm2 : m2 ≤ Cs/B + Cs/L2*d + CL*(B⁻¹*u + τ*d))
    (hP : 0 ≤ P) (hW : W = p*P*V) (hVa : Va ≤ V*(B⁻¹^2 + B⁻¹*d)) :
    p*I + p^2*P*Va ≤ p*((5/4 : ℝ)*γ/B + lam*d) := by
  have hB0 : 0 < B := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hL2 : 0 < L2 := by linarith
  have hi : 0 < B⁻¹ := inv_pos.mpr hB0
  have e1 : p^2*P*Va ≤ p*(W*(B⁻¹^2 + B⁻¹*d)) := by
    have : p^2*P*Va ≤ p^2*P*(V*(B⁻¹^2 + B⁻¹*d)) := by gcongr
    refine this.trans (le_of_eq ?_)
    rw [hW]; ring
  have e2 : I + W*(B⁻¹^2 + B⁻¹*d) ≤ (5/4 : ℝ)*γ/B + lam*d := by
    have q1 : Cs/L2 ≤ 1/4 := by rw [div_le_iff₀ hL2]; linarith
    have q2 : lam*(Cs/L2) ≤ lam/4 := by nlinarith
    simp only [div_eq_mul_inv] at *
    have q3 : I ≤ B⁻¹*(ν*γ + Cs*(1+lam) + (1+lam)*CL*u) +
        d*(Cs + lam*(Cs*L2⁻¹) + (1+lam)*CL*τ) := by
      rw [hI]
      have := mul_le_mul_of_nonneg_left hm2 hlam0.le
      linarith
    have q4 : ν*γ ≤ γ := by nlinarith
    have q5 : B⁻¹*(ν*γ + Cs*(1+lam) + (1+lam)*CL*u + W*B⁻¹) ≤ B⁻¹*(5/4*γ) := by
      refine mul_le_mul_of_nonneg_left ?_ hi.le
      linarith
    have q6 : d*(Cs + lam*(Cs*L2⁻¹) + (1+lam)*CL*τ + W*B⁻¹) ≤ d*lam := by
      refine mul_le_mul_of_nonneg_left ?_ hd
      linarith
    linarith
  calc p*I + p^2*P*Va ≤ p*I + p*(W*(B⁻¹^2 + B⁻¹*d)) := by linarith
    _ = p*(I + W*(B⁻¹^2 + B⁻¹*d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 hp.le

theorem step_finish {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (μ : Measure (Config g.X n))
    [IsProbabilityMeasure μ] (x : g.X) (y : g.Y)
    (lam p Cs CL γ ν W B τ d L2 M V : ℝ) (hp0 : 0 < p)
    (hlam : lam = 8*Cs) (hCs : 0 < Cs) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hν : ν ≤ 1) (h1 : Cs*(1+lam) ≤ γ/12) (h2 : 4*Cs ≤ L2) (h3 : (1+lam)*CL*τ ≤ lam/4)
    (h4 : W/B ≤ γ/24) (h5 : W/B ≤ lam/4) (h6 : (1+lam)*CL*B^(-(1/2:ℝ)) ≤ γ/24)
    (hM : M = Real.log 2 + lam*GrowthAsm.costBound) (hW : W = p*Real.exp (p*M)*V)
    (hgain : ∀ᵐ v ∂μ, 1 ≤ gain g φ v y ∧ gain g φ v y ≤ 2)
    (hm1 : (∫ v, Real.log (gain g φ v y) ∂μ) ≤ (ν*γ+Cs)/B + Cs*d +
      CL*(B^(-(3/2 : ℝ)) + τ*d))
    (hm2 : (∫ v, edgeCost v x ∂μ) ≤ Cs/B + Cs/L2*d + CL*(B^(-(3/2 : ℝ)) + τ*d))
    (hvar : ProbabilityTheory.variance (fun v => Real.log (gain g φ v y) + lam*edgeCost v x) μ ≤
      V*(B⁻¹^2 + B⁻¹*d)) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (p*(Real.log (gain g φ v y) + lam*edgeCost v x))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (p*((5/4 : ℝ)*γ/B + lam*d))) := by
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  let F : Config g.X n → ℝ := fun v => Real.log (gain g φ v y) + lam*edgeCost v x
  have hFm : Measurable F := by
    refine Measurable.add (Real.measurable_log.comp (measurable_gain g φ y)) ?_
    exact (measurable_edgeCost x).const_mul lam
  have hF0 : ∀ᵐ v ∂μ, 0 ≤ F v := by
    filter_upwards [hgain] with v h
    exact add_nonneg (Real.log_nonneg h.1)
      (mul_nonneg hlam0.le (GrowthAsm.edgeCost_nonneg v x))
  have hFM : ∀ᵐ v ∂μ, F v ≤ M := by
    filter_upwards [hgain] with v h
    rw [hM]
    refine add_le_add (Real.log_le_log (by linarith [h.1]) h.2) ?_
    exact mul_le_mul_of_nonneg_left (GrowthAsm.edgeCost_le v x) hlam0.le
  refine (exp_moment μ F hFm M p hp0.le hF0 hFM).trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr ?_))
  have hbd1 : ∀ᵐ v ∂μ, ‖Real.log (gain g φ v y)‖ ≤ Real.log 2 := by
    filter_upwards [hgain] with v h
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h.1)]
    exact Real.log_le_log (by linarith [h.1]) h.2
  have hbd2 : ∀ᵐ v ∂μ, ‖edgeCost v x‖ ≤ GrowthAsm.costBound := by
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (GrowthAsm.edgeCost_nonneg v x)]
    exact GrowthAsm.edgeCost_le v x
  have hi1 : Integrable (fun v => Real.log (gain g φ v y)) μ :=
    Integrable.of_bound (Real.measurable_log.comp (measurable_gain g φ y)).aestronglyMeasurable
      _ hbd1
  have hi2 : Integrable (fun v => edgeCost v x) μ :=
    Integrable.of_bound (measurable_edgeCost x).aestronglyMeasurable _ hbd2
  have hI : ∫ v, F v ∂μ = (∫ v, Real.log (gain g φ v y) ∂μ) + lam*∫ v, edgeCost v x ∂μ := by
    rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul lam)]
  have hB0 : 0 < B := by linarith
  have hu : B ^ (-(3/2 : ℝ)) = B⁻¹ * B ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hB0]; norm_num
  rw [hu] at hm1 hm2
  exact step_arith Cs lam CL γ ν W B (B ^ (-(1/2 : ℝ))) τ d L2 _ _ _ _ V (Real.exp (p*M)) p hp0
    hlam hCs hB1 hd hγ hν h1 h2 h3 h4 h5 h6 hI hm1 hm2 (Real.exp_pos _).le hW hvar

/-- `TiltGrowthStep` follows from the means and the variance (P2:L5508–5522). -/
theorem _root_.SigmaModel.TiltGrowthStep.proof_of (h1 : TiltGrowthMeans.Stmt)
    (h2 : TiltGrowthVariance.Stmt) (h3 : CalReverseStepSupport.Stmt) : TiltGrowthStep.Stmt := by
  intro k a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  obtain ⟨Cs, L₁, hCs, hL₁, h1⟩ := h1 k a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  obtain ⟨L₂, hL₂, h2⟩ := h2 k a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  -- the weight, and L large
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 8*Cs := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℕ, ∀ L : ℕ, L₃ ≤ L →
      Cs*(1+lam) ≤ stiffGamma k.n L / 12 ∧ 4*Cs ≤ (L:ℝ)^2 := by
    have hn : (3:ℝ) ≤ k.n := by exact_mod_cast a1
    have hlog : Filter.Tendsto (fun L : ℕ => Real.log (L:ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have e1 := hlog.eventually_ge_atTop (Cs*(1+lam)*12*(2*Real.pi))
    have e2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4*Cs+1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (e1.and e2)
    refine ⟨N, fun L hL => ?_⟩
    obtain ⟨h5, h6⟩ := hN L hL
    have hpi := Real.pi_pos
    constructor
    · unfold stiffGamma
      rw [div_div, le_div_iff₀ (by positivity)]
      have h7 : 0 ≤ Real.log (L:ℝ) := le_trans (by positivity) h5
      nlinarith
    · nlinarith
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _),
    fun L hL hd core hk hcL hN kpen ζ b1 b2 b3 b4 => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hLa, hLb, hLc⟩ := hL
  obtain ⟨CL, τ₁, σ₁, hCL, hτ₁, hσ₁, h1⟩ := h1 L hLa hd core hk hcL
  obtain ⟨τ₂, hτ₂, h2⟩ := h2 L hLb hd core hk hcL hN kpen ζ b1 b2 b3 b4
  obtain ⟨hL3, hL4⟩ := hL₃ L hLc
  refine ⟨min (min τ₁ τ₂) (lam/(4*((1+lam)*CL))), by positivity, fun τ hτ ht => ?_⟩
  have ht1 : τ ≤ τ₁ := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : τ ≤ τ₂ := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : (1+lam)*CL*τ ≤ lam/4 := by
    have h := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨σ₂, hσ₂, h2⟩ := h2 τ hτ ht2
  refine ⟨min (σ₁*τ) σ₂, by positivity, fun r hr hv c1 c2 c3 c4 c5 c6 c7 hfree => ?_⟩
  have hrn : r.n = k.n := by
    have : core.n = k.n := congrArg Prod.fst hk
    rw [← this, ← hr]
  have hrL : r.L = L := by rw [← hcL, ← hr]
  have hσpos : 0 < r.t.σ := hv.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  have hrad : ConditionalRadii r.t τ₁ σ₁ := by
    refine ⟨by rw [c4]; exact hτ, by rw [c4]; exact ht1, hσpos, ?_, ?_, c7⟩
    · rw [c4]; exact c5.trans (min_le_left _ _)
    · rw [c4]; exact c6
  obtain ⟨H₁, hH₁, h1⟩ := h1 r hr hv hrad
  obtain ⟨H₂, V, hH₂, hV, h2⟩ := h2 r hr hv c1 c2 c3 c4 (c5.trans (min_le_right _ _)) c6 c7
    hfree lam hlam0
  obtain ⟨H₃, hH₃, h3⟩ := h3 r hv
  refine ⟨lam, max H₁ (max H₂ H₃), hlam0, hH₁.trans (le_max_left _ _), fun p hp => ?_⟩
  have hp0 : 0 < p := by linarith
  set γ := stiffGamma r.n r.L with hγ
  have hγ12 : Cs*(1+lam) ≤ γ/12 := by rw [hγ, hrn, hrL]; exact hL3
  have hγ0 : 0 < γ := by
    have : 0 < Cs*(1+lam) := by positivity
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log 2 + lam*GrowthAsm.costBound := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = p*Real.exp (p*M)*V := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  -- the threshold for the strength
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, ∀ B ≥ B₁, 1 ≤ B ∧ W/B ≤ γ/24 ∧ W/B ≤ lam/4 ∧
      (1+lam)*CL*B^(-(1/2:ℝ)) ≤ γ/24 := by
    have t1 : Filter.Tendsto (fun B : ℝ => W/B) Filter.atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop Filter.tendsto_id _
    have t2 : Filter.Tendsto (fun B : ℝ => (1+lam)*CL*B^(-(1/2:ℝ))) Filter.atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1/2) (by norm_num)).const_mul ((1+lam)*CL)
      simpa using this
    have e1 := t1.eventually_le_const (show (0:ℝ) < γ/24 by positivity)
    have e2 := t1.eventually_le_const (show (0:ℝ) < lam/4 by positivity)
    have e3 := t2.eventually_le_const (show (0:ℝ) < γ/24 by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop (1:ℝ)).and (e1.and (e2.and e3)))
    exact ⟨N, hN⟩
  refine ⟨max B₁ (max H₁ (max H₂ H₃)), le_max_right _ _, ?_⟩
  intro s hs D hH E hE i hBi U hU
  simp only [max_le_iff] at hH hBi
  obtain ⟨hBge, _⟩ := hBi
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB₁ _ hBge
  have := s.levelNeZero hs true i.succ
  have := s.levelNeZero hs true i.castSucc
  intro g x y
  have hmean := h1 s hs D hH.1 E hE i U hU x
  have hvar := h2 s hs D hH.2.1 E hE i U hU x
  have hCI := hE.1
  have hsupp : IsProbabilityMeasure (E.reverse.steps i U) ∧
      E.reverse.steps i U (Cal.levelSupport D r.t true i.castSucc)ᶜ = 0 := by
    have := (h3 s hs D hH.2.2 hCI true i).1 U hU
    rw [hE.2.2.2.2.1.2.1 i U hU]
    exact this
  let μ : Measure (Cal.Level s true i.castSucc) := E.reverse.steps i U
  have hμp : IsProbabilityMeasure μ := hsupp.1
  have hμs : ∀ᵐ v ∂μ, v ∈ Cal.levelSupport D r.t true i.castSucc := hsupp.2
  have hleg : g.Legal := (hCI.2.2.2.2.2.2.2.2.1 true i).1
  have hgL : 10 ≤ g.L := by
    have : g.L = r.L := hCI.2.1
    rw [this]; exact hv.2.1
  have hgain : ∀ᵐ v ∂μ, 1 ≤ gain g r.φ v y ∧ gain g r.φ v y ≤ 2 := by
    filter_upwards [hμs] with v hv'
    have h2 := GrowthAsm.gain_le_two r hCI i v hv' y
    refine ⟨one_le_gain hv.2.2.2.1 g hleg hgL v y ?_, h2⟩
    exact lt_of_lt_of_le (by norm_num) (half_le_mean r hCI i v hv' y)
  exact @step_finish s.n g r.φ μ hμp x y lam p Cs CL γ (spinNu r.n 1) W (D.b i.val) r.t.τ (edgeCost U y)
    ((r.L:ℝ)^2) M V hp0 hlam hCs hB1 (GrowthAsm.edgeCost_nonneg U y) hγ0 (nu_le_one hv.1) hγ12
    (by rw [hrL]; exact hL4) (by rw [c4]; exact ht3) hB2 hB3 hB4 hM hW hgain hmean.1 hmean.2 hvar

end Tilt.StepAsm

end SigmaModel
