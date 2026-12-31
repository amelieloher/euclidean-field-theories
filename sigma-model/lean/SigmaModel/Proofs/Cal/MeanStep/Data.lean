module

public import SigmaModel.Proofs.Cal.MeanStep.Residual
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# The mean of the residual field from the outputs of the clock at one coarse field
For CalMeanStep, P2:L5000–5009. The frame, the regular input and the guard on the centres are
built from the conditional inverse, the Taylor bounds and the centre estimates.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalMeanStep

open Compact Stiff Grad

variable {d : ℕ} {g : Grid}

/-- The conclusions of `ConditionalInverse` at one coarse field and one frame. -/
@[expose] def InverseAt (D : ConditionalData g d) (V : Config g.Y (d+1))
    (cstar Cstar CE : ℝ) (N₀ : ℕ) (Cp cp : ℝ≥0 → ℝ) (E : Frame d g.X) : Prop :=
  EuclidPotential (D.W V E) (cstar / (g.L : ℝ)^2) ∧
  IsProbabilityMeasure (euclidLaw D.b (D.W V E)) ∧
  ConditionalInverseBound D.b cstar Cstar (D.W V E) ∧
  (∀ m, N₀ ≤ m → EuclidPotential (D.WM V E m) (cstar / (g.L : ℝ)^2)) ∧
  ∀ N ≥ N₀, ConditionalCoupling D V E N cstar CE Cp cp

/-- The numerical step of the guard on the centres. -/
theorem centre_guard {τ σ Cc M KM : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCc : 0 ≤ Cc)
    (hKM : 0 ≤ KM) (hM0 : 0 ≤ M) (hM : M ≤ KM * τ) (hσ : σ ≤ τ/200)
    (hτc : τ * (64 * (Cc * (KM + KM^2) + 1)) ≤ 1) :
    Cc * (τ^2 * M + M^2) + 2*σ < τ/32 := by
  have h1 : τ^2 * M + M^2 ≤ (KM + KM^2) * τ^2 := by
    have h2 : τ^2 * M ≤ τ^2 * (KM * τ) := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    have h3 : M^2 ≤ (KM * τ)^2 := pow_le_pow_left₀ hM0 hM 2
    have h4 : τ^2 * (KM * τ) ≤ KM * τ^2 := by
      have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hKM (sq_nonneg τ))
      nlinarith
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h1 hCc
  have h6 : Cc * ((KM + KM^2) * τ^2) ≤ τ/64 := by
    have h7 : τ * (Cc * (KM + KM^2)) ≤ 1/64 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 hτ.le
    nlinarith
  linarith

/-- The majorant of the chords of a field in the chart. -/
theorem exists_majorant_le {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Grid) (n : ℕ) (τ : ℝ), 0 ≤ τ → ∀ V : Config g.Y n, V ∈ chart τ →
      ∀ x, 0 ≤ g.majorant a V x ∧ g.majorant a V x ≤ K * τ := by
  obtain ⟨S, hS, h⟩ := CompactLocalCentres.exp_siteDist_sum ha
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  refine ⟨2 * Real.exp a * S, by positivity, fun g n τ hτ V hV x => ?_⟩
  refine ⟨Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _), ?_⟩
  have : NeZero g.coarse := g.coarse_pos
  have h1 (e : Bond g.coarse) :
      Real.exp (-a * bondDistance (g.index x) e) * chord V e ≤
        Real.exp a * Real.exp (-a * siteDist (g.index x) e.1) * τ := by
    refine mul_le_mul ?_ (hV e).le (norm_nonneg _) (by positivity)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : siteDist (g.index x) e.1 ≤ bondDistance (g.index x) e + 1 := by
      unfold bondDistance
      rcases le_total (siteDist (g.index x) e.1) (siteDist (g.index x) e.tip) with h3 | h3
      · rw [min_eq_left h3]
        exact Nat.le_succ _
      · rw [min_eq_right h3]
        have h4 := CompactLocalCentres.siteDist_triangle (g.index x) e.tip e.1
        have h5 : siteDist e.tip e.1 ≤ 1 := by
          have h6 : siteDist e.tip e.1 = siteDist e.1 e.tip := Bg.PathGeometry.dist_comm _ _
          rw [h6]
          exact Bg.PathGeometry.dist_step_le e
        omega
    have h7 : (siteDist (g.index x) e.1 : ℝ) ≤ bondDistance (g.index x) e + 1 := by
      exact_mod_cast h2
    nlinarith
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  have h8 : ∑ e : Bond g.coarse, Real.exp a * Real.exp (-a * siteDist (g.index x) e.1) * τ =
      2 * Real.exp a * (∑ y : g.Y, Real.exp (-a * siteDist (g.index x) y)) * τ := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  refine h8.le.trans ?_
  have h9 := h g.coarse (g.index x)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by positivity)) hτ

/-- The mean of one residual spin from the outputs at one coarse field. -/
theorem data_mean_le (hN : GradNormalizedWallLimit.Stmt) (hd : 2 ≤ d)
    (D : ConditionalData g d)
    {c B a csp M' p Cc ac Ch ch vh cstar Cstar CE α lmax Cm KC KM : ℝ} {M Ader : ℕ → ℝ}
    {j N₀ : ℕ} {Cp cp : ℝ≥0 → ℝ}
    (hI : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hc : 0 < c) (hcs : 0 < cstar) (hcsa : cstar ≤ a) (hCs : 0 ≤ Cstar)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ)
    (hpred : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖)
    (hex : ∃ E : Frame d g.X, Stiff.IsFrame (D.pred V) E)
    (hinv : ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      InverseAt D V cstar Cstar CE N₀ Cp cp E)
    (htay : ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ z x, ‖D.q V E z x‖ = 1) ∧
      ∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
        q ∈ chart (D.tests.τ/2))
    (hmom : ∀ E : Frame d g.X,
      GradRegularInput D M M' p cstar (max B Cstar) (min c cstar) csp V E →
      MomentBounds D α Cm V E)
    (hQ : ∀ Y, ∑ x, g.Q D.φ Y x = 1)
    (hpos : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)
    [IsProbabilityMeasure (compactResidual D V)]
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (hb : 0 < D.b) (hL : 0 < g.L)
    (hCc : 0 ≤ Cc) (hKM : 0 ≤ KM)
    (hmaj : ∀ x, 0 ≤ g.majorant ac V x ∧ g.majorant ac V x ≤ KM * D.tests.τ)
    (hσ : D.tests.σ ≤ D.tests.τ/200)
    (hτc : D.tests.τ * (64 * (Cc * (KM + KM^2) + 1)) ≤ 1)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord D.trunc τ z - cutCoord D.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    (hCm : 0 < Cm) (hC : ∀ x, |g.C D.φ D.incoming.K x x| ≤ KC)
    (x : g.X) (hl : localScale D α V x ≤ lmax) :
    ‖(∫ q, (q x : Amb (d+1)) ∂compactResidual D V) - g.predict D.φ D.incoming.K V x‖ ≤
      2*Λ*(Cp 2 * Real.exp (-cp 2 * D.b)) +
      (Cm * lmax + (1 + 32/D.tests.τ) * ((d : ℝ) * (KC + Cm * lmax^2))) *
        localScale D α V x ^ 2 +
      ∑ Y, |g.P D.φ D.incoming.K x Y| *
        ‖(V Y : Amb (d+1)) - g.predict D.φ D.incoming.K V x‖^2 := by
  obtain ⟨E, hE⟩ := hex
  obtain ⟨hpot, hprob, hinvb, hwall, hcoup⟩ := hinv E hE
  obtain ⟨hleg, hbump, htests, hprec, hquad, hreg, hbτ, hcentres, -⟩ := id hI
  have hchart : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
      D.q V E z ∈ ambientChart (chart (D.tests.τ/2)) := fun z =>
    ⟨fun x => (htay E hE).1 z x, grad_chart_of_coord _ _ ((htay E hE).1 z) ((htay E hE).2 z)⟩
  have hne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0 := fun y h => by
    have := hpred y
    rw [h, norm_zero] at this
    norm_num at this
  have hRI : GradRegularInput D M M' p cstar (max B Cstar) (min c cstar) csp V E := by
    have hLr : (0 : ℝ) < g.L := by exact_mod_cast hL
    refine ⟨hleg, htests, hbump, hreg,
      grad_precision_mono D (min_le_left _ _) (le_max_left _ _) hcsa hprec,
      grad_quad_mono (min_le_left _ _) (le_max_left _ _) hquad, hbτ, hQ, hchart,
      grad_posDef_of_precision D hc hL hprec, hE, fun y => (hpred y).le, ?_,
      grad_inverseBound_mono le_rfl hCs (le_max_right _ _) hinvb⟩
    refine grad_potential_mono (div_pos (lt_min hc hcs) (pow_pos hLr 2)) ?_ hpot
    exact div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hcen : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ <
      D.tests.τ/32 := by
    intro y
    obtain ⟨Sstar, -, -, -, -, h⟩ := hcentres
    have hV4 : V ∈ chart (4*D.tests.τ) := fun e => (hV e).trans (by linarith)
    have h1 := (h V hV4 y).2.2
    change ‖(D.centres V y : Amb (d+1)) - g.T D.φ D.incoming.K V y‖ + _ < _
    refine (add_le_add h1 le_rfl).trans_lt ?_
    exact centre_guard hτ hτ1 hCc hKM (hmaj y).1 (hmaj y).2 hσ hτc
  exact residual_mean_le hN hd hI hc hcs hV hne hE hwall hcoup hchart (hmom E hRI) hpos hcen
    hτ hτ1 hb hL hΛ hlip hCm hC x hl

end SigmaModel.CalMeanStep
