module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Proofs.SmallBall.Bound
import YMFlow.Lib.Misc.Misc04

/-!
# Lemma 7.6 (l.smallball): prescribed fields have probability at least `exp(-(log β_m)^{6D+9})`

Proof of 07:363-395, for `m = m' + 1`, `α = β_m`, `γ = β_{m'}`. Step 1: the event `𝒜` that
`|U_{m'}(p)| ≤ δ = γ^{-1/2}(log γ)²` on the plaquettes of the fine cube `Ỹ` (corner `b o - (R₀+2)b`,
side `b d + 2(R₀+2)b + 1`) has probability `≥ 1/2` (Tail; Side for the size of the torus). Step 2: on
`𝒜`, the gauge `g̃` of CubeGauge gives `(gU_m)_e = ζ'_e q_e` with `|q_e| ≤ C d̃ δ`. Step 3: the noise `ζ_e`
in a ball of radius `s = α^{-D-1/2}/(K_L+1)` gives the required field; the Haar measure of the ball is
at least `(s/(10N))^{2N²}` (a covering count, `Haar`), the density is at least `exp(-C(log α)^{2D+4})`.
The event is closed (`Closed`). "`β_m ≥ C̄`" is the list `c1`-`c7` of inequalities in `u = log β`.
-/

public section

noncomputable section

open Filter
open scoped ENNReal Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ} {ε : ℝ}

/-- Lemma 7.6 for one flow and `β_{m+1}` above the threshold. -/
theorem flow_bound (hN : 0 < N) {K : Construction N ε} {c₁ : ℝ} (hc₁ : LogRadius N c₁) {D : ℝ}
    (hD : 1 ≤ D) {CG : ℝ} (hCGpos : 0 < CG) (hCGb : CubeGaugeBody K CG) {cT CT : ℝ}
    (hTail : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), Tail.Body F m hm cT CT)
    (hSide : Side.Stmt N ε K) {Ke re : ℝ} (hre : 0 < re) (hKe : 0 ≤ Ke)
    (hexp : ∀ X : Lie N, ‖X‖ < re → absSU (expSU X) ≤ Ke * ‖X‖) {KL rL : ℝ} (hrL : 0 < rL)
    (hKL : 0 ≤ KL)
    (hlip : ∀ V W : SU N, fd V 1 < rL → fd W 1 < rL → absSU V < c₁ → absSU W < c₁ →
      ‖(logSU V).mat - (logSU W).mat‖ ≤ KL * fd V W)
    {C₁ C₆ θ₀ U₀ : ℝ} (hC₁ : C₁ = (K.b : ℝ) + 2 * (((K.R₀ + 2) * K.b : ℕ) : ℝ) + 1)
    (hC₆ : C₆ = (8 * (1 + Real.sqrt N * Ke) ^ 2 + 16 * N * CG ^ 2 * C₁ ^ 2) +
      2 * N ^ 2 * (Real.log (10 * N * (KL + 1)) + D + 1))
    (hθ₀ : θ₀ = min (min c₁ re) rL / (2 * (Real.sqrt N * Ke + 1)))
    (c1 : ∀ u ≥ U₀, 1 ≤ u)
    (c2 : ∀ u ≥ U₀, 2 * C₁ * u ^ D <
      Real.exp ((Real.exp u / 2 - K.βstar - kappa N * Real.log K.b) / kappa N))
    (c3 : ∀ u ≥ U₀, u ^ 2 ≤ K.c * Real.exp (Real.log u ^ 2))
    (c4 : ∀ u ≥ U₀, 16 * C₁ ^ 4 * u ^ (4 * D) * Real.exp (CT * u) * Real.exp (-(cT * u ^ 4)) ≤ 1 / 2)
    (c5 : ∀ u ≥ U₀, CG * C₁ * (u ^ (D + 2) * Real.exp (-(1 / 2) * u)) ≤ 1)
    (c6 : ∀ u ≥ U₀, Real.exp (-(1 / 2) * u) * (u ^ D + 1) ≤ θ₀)
    (c7 : ∀ u ≥ U₀, 64 * C₆ + 1 ≤ u ^ 5)
    (F : Flow K) (m : ℕ) (hm : F.Def (m + 1)) (hα1 : Real.exp U₀ ≤ F.βs (m + 1))
    (hα2 : 2 * (kappa N * Real.log K.b) ≤ F.βs (m + 1))
    (o : Pt (Torus (F.side (m + 1)))) (d : ℕ) (hd : (d : ℝ) ≤ Real.log (F.βs (m + 1)) ^ D)
    (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hB : ∀ e, M2.LinkOfCubeSideT o d e → ‖B e‖ ≤ Real.log (F.βs (m + 1)) ^ D) :
    let E : Set (Field (Torus (F.side (m + 1))) (SU N)) :=
      {U | ∃ g : Gauge (Torus (F.side (m + 1))) N, ∀ e, M2.LinkOfCubeSideT o d e →
        absSU (gaugeAct g U e) < c₁ ∧
          ‖F.βs (m + 1) ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - B e‖ ≤ F.βs (m + 1) ^ (-D)}
    IsClosed E ∧ MeasurableSet E ∧
      ENNReal.ofReal (Real.exp (-(Real.log (F.βs (m + 1)) ^ (6 * D + 9)))) ≤ F.law (m + 1) hm E := by
  intro E
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨hα0, hαγ, hγ2, hxU, hx1, hxy, hy2⟩ := flow_numbers F m hm c1 hα1 hα2
  have hyU := hxU.trans hxy
  set ρ := (F.βs (m + 1) ^ ((1 : ℝ) / 2))⁻¹ * (Real.log (F.βs (m + 1)) ^ D + 1) with hρ
  have hainv : (F.βs (m + 1) ^ ((1 : ℝ) / 2))⁻¹ =
      Real.exp (-(1 / 2) * Real.log (F.βs (m + 1))) := by
    rw [Real.rpow_def_of_pos hα0, ← Real.exp_neg]; ring_nf
  have hρθ : ρ ≤ θ₀ := by rw [hρ, hainv]; exact c6 _ hxU
  have hxD : 1 ≤ Real.log (F.βs (m + 1)) ^ D := Real.one_le_rpow hx1 hD0
  have hρ0 : 0 ≤ ρ := by rw [hρ, hainv]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
  obtain ⟨t1, t2, t3, t4, t5⟩ :=
    theta_facts hc₁.1 hre hrL (mul_nonneg (Real.sqrt_nonneg _) hKe) hρ0 (hρθ.trans_eq hθ₀)
  have hK1 : Ke * ρ ≤ c₁ / 2 := by
    have h1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
    have h2 : Ke ≤ Real.sqrt N * Ke + 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h2 hρ0).trans t5
  have hα1' : 1 ≤ F.βs (m + 1) := by
    have := Real.add_one_le_exp (Real.log (F.βs (m + 1)))
    rw [Real.exp_log hα0] at this; linarith
  have hr1 : F.βs (m + 1) ^ (-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hα1' (by linarith)
  have hclosed : IsClosed E := by
    refine closed_part hc₁ hKe hexp _ B (Real.rpow_pos_of_pos hα0 _) hB ?_ t3 hK1
    rw [hρ]
    exact mul_le_mul_of_nonneg_left (by linarith)
      (inv_nonneg.2 (Real.rpow_nonneg hα0.le _))
  exact ⟨hclosed, hclosed.measurableSet, prob_bound hN hc₁ hD0 hCGpos hCGb hTail hSide hKe hexp
    hKL hlip hC₁ hC₆ F m hm hα0 hαγ hγ2 hx1 hxy hy2 (c2 _ hxU) (c3 _ hyU) (c4 _ hyU) (c5 _ hyU)
    (c7 _ hxU) hρ t1 t2 t3 t4 o d hd B hB hclosed.measurableSet⟩

/-- The threshold inequality `c2` (the side of the torus). -/
theorem ev_c2 {K : Construction N ε} (hN : 0 < N) {C₁ D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ u : ℝ in atTop, 2 * C₁ * u ^ D <
      Real.exp ((Real.exp u / 2 - K.βstar - kappa N * Real.log K.b) / kappa N) := by
  have hκ : 0 < kappa N := by
    unfold kappa
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  set K₃ := (K.βstar + kappa N * Real.log K.b) / kappa N with hK₃
  filter_upwards [Lib.Misc.ev_side (2 * C₁ * Real.exp K₃) (1 / (2 * kappa N)) D (by positivity) hD] with u hu
  have e : (Real.exp u / 2 - K.βstar - kappa N * Real.log K.b) / kappa N =
      1 / (2 * kappa N) * Real.exp u + -K₃ := by
    rw [hK₃]; field_simp; ring
  rw [e, Real.exp_add]
  have h1 := mul_lt_mul_of_pos_right hu (Real.exp_pos (-K₃))
  calc 2 * C₁ * u ^ D = 2 * C₁ * Real.exp K₃ * u ^ D * Real.exp (-K₃) := by
        rw [show 2 * C₁ * Real.exp K₃ * u ^ D * Real.exp (-K₃) =
          2 * C₁ * u ^ D * (Real.exp K₃ * Real.exp (-K₃)) by ring, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]
    _ < _ := h1

/-- The threshold inequality `c6` (the radius of the logarithm and of the exponential). -/
theorem ev_c6 {D θ₀ : ℝ} (hD : 0 ≤ D) (hθ₀ : 0 < θ₀) :
    ∀ᶠ u : ℝ in atTop, Real.exp (-(1 / 2) * u) * (u ^ D + 1) ≤ θ₀ := by
  filter_upwards [Lib.Misc.ev_small D (θ₀ / 2) (by positivity), eventually_ge_atTop (1 : ℝ)] with u hu hu1
  have h1 : 1 ≤ u ^ D := Real.one_le_rpow hu1 hD
  have h2 : Real.exp (-(1 / 2) * u) * (u ^ D + 1) ≤ 2 * (u ^ D * Real.exp (-(1 / 2) * u)) := by
    nlinarith [Real.exp_pos (-(1 / 2) * u)]
  linarith

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.CubeGauge.Stmt N ε K) → (_root_.YMFlow.Tail.Stmt N ε K) →
    (_root_.YMFlow.Side.Stmt N ε K) → _root_.YMFlow.M2.SmallBall.Stmt N ε K := by
  intro N ε K hCG hT hSide c₁ hc₁ D hD
  have hN : 0 < N := by have := K.two_le_N; omega
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨CG, hCGpos, hCGb⟩ := hCG
  obtain ⟨cT, CT, hcT, hTail⟩ := hT
  obtain ⟨Ke, re, hre, hKe, hexp⟩ := exists_absSU_expSU_le hN
  obtain ⟨KL, rL, hrL, hKL, hlip⟩ := exists_logSU_lip hN hc₁
  set C₁ : ℝ := (K.b : ℝ) + 2 * (((K.R₀ + 2) * K.b : ℕ) : ℝ) + 1 with hC₁
  set C₆ : ℝ := (8 * (1 + Real.sqrt N * Ke) ^ 2 + 16 * N * CG ^ 2 * C₁ ^ 2) +
      2 * N ^ 2 * (Real.log (10 * N * (KL + 1)) + D + 1) with hC₆
  set θ₀ : ℝ := min (min c₁ re) rL / (2 * (Real.sqrt N * Ke + 1)) with hθ₀
  have hC₁0 : 0 < C₁ := by positivity
  have hθ₀0 : 0 < θ₀ := by
    have := lt_min (lt_min hc₁.1 hre) hrL
    positivity
  have e5 : ∀ᶠ u : ℝ in atTop, CG * C₁ * (u ^ (D + 2) * Real.exp (-(1 / 2) * u)) ≤ 1 := by
    filter_upwards [Lib.Misc.ev_small (D + 2) (1 / (CG * C₁)) (by positivity)] with u hu
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < CG * C₁)).1 hu
    calc CG * C₁ * (u ^ (D + 2) * Real.exp (-(1 / 2) * u)) =
        u ^ (D + 2) * Real.exp (-(1 / 2) * u) * (CG * C₁) := by ring
      _ ≤ 1 := h.le
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and
    ((ev_c2 (K := K) (C₁ := C₁) hN hD0).and ((ev_tau2 K.c K.c_pos).and
    ((ev_tail (16 * C₁ ^ 4) CT cT D hcT (by positivity) hD0).and (e5.and ((ev_c6 hD0 hθ₀0).and
    ((tendsto_pow_atTop (by norm_num : (5 : ℕ) ≠ 0)).eventually_ge_atTop (64 * C₆ + 1))))))))
  refine ⟨max (Real.exp U₀) (2 * (kappa N * Real.log K.b)), ?_⟩
  intro F m hm h1m hα o d hd B hB
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact flow_bound hN hc₁ hD hCGpos hCGb hTail hSide hre hKe hexp hrL hKL hlip hC₁ hC₆ hθ₀
    (fun u hu => (hU₀ u hu).1) (fun u hu => (hU₀ u hu).2.1) (fun u hu => (hU₀ u hu).2.2.1)
    (fun u hu => (hU₀ u hu).2.2.2.1) (fun u hu => (hU₀ u hu).2.2.2.2.1)
    (fun u hu => (hU₀ u hu).2.2.2.2.2.1) (fun u hu => (hU₀ u hu).2.2.2.2.2.2) F k hm
    ((le_max_left _ _).trans hα) ((le_max_right _ _).trans hα) o d hd B hB

end YMFlow.M2.Proofs.SmallBall
