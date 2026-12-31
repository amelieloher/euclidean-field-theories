module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Residual
public import SigmaModel.Statements.Grad.StepAssembly
public import SigmaModel.Proofs.Grad.ResidualPoincare.Closed.GradResidualPoincare
public import SigmaModel.Proofs.Stiff.Interpolation.Geometry
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Variance of the test under the compact residual law, P2:L3592–3602, L5508–5511
Target: `TiltGrowthVariance`.

The compact residual law has a Poincare constant of order one over the coupling. The spins at two
sites of nearby blocks differ by the fluctuation and by the chords of the coarse field.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Tilt MeasureTheory
  Filter Set
open scoped Topology

/-- The local energy of two blocks at distance at most two is comparable. -/
theorem energy_le_shift {R n : ℕ} [NeZero R] {a : ℝ} (ha : 0 ≤ a) (V : Site R R → Amb n)
    (Y Y' : Site R R) (h : siteDist Y Y' ≤ 2) :
    energy a V Y' ≤ Real.exp (2*a) * energy a V Y := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have h1 := CompactLocalCentres.siteDist_triangle Y Y' Z
  have h2 : (siteDist Y Z : ℝ) ≤ 2 + siteDist Y' Z := by
    exact_mod_cast h1.trans (by omega : siteDist Y Y' + siteDist Y' Z ≤ 2 + siteDist Y' Z)
  nlinarith

/-- Spins at two sites, from their second moments about two nearby points. -/
theorem integral_pair_sq_le {X : Type*} [Fintype X] {n : ℕ} (ν : Measure (Config X n))
    [IsProbabilityMeasure ν] (a : X → Amb n) (x x' : X) (S D : ℝ)
    (hx : ∫ q, ‖(q x : Amb n) - a x‖ ^ 2 ∂ν ≤ S)
    (hx' : ∫ q, ‖(q x' : Amb n) - a x'‖ ^ 2 ∂ν ≤ S) (hD : ‖a x - a x'‖ ≤ D) :
    ∫ q, ‖(q x : Amb n) - (q x' : Amb n)‖ ^ 2 ∂ν ≤ 6 * S + 3 * D ^ 2 := by
  have hint : ∀ f : Config X n → ℝ, Continuous f → Integrable f ν := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 : Integrable (fun q : Config X n => ‖(q x : Amb n) - a x‖ ^ 2) ν :=
    hint _ (by fun_prop)
  have h2 : Integrable (fun q : Config X n => ‖(q x' : Amb n) - a x'‖ ^ 2) ν :=
    hint _ (by fun_prop)
  have hpt : ∀ q : Config X n, ‖(q x : Amb n) - (q x' : Amb n)‖ ^ 2 ≤
      3 * ‖(q x : Amb n) - a x‖ ^ 2 + 3 * ‖(q x' : Amb n) - a x'‖ ^ 2 + 3 * D ^ 2 := by
    intro q
    have h3 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb n) (a x) (q x' : Amb n)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (a x) (a x') (q x' : Amb n)
    have h5 : ‖a x' - (q x' : Amb n)‖ = ‖(q x' : Amb n) - a x'‖ := norm_sub_rev _ _
    have h6 : ‖(q x : Amb n) - (q x' : Amb n)‖ ≤
        ‖(q x : Amb n) - a x‖ + ‖(q x' : Amb n) - a x'‖ + D := by linarith
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    nlinarith [sq_nonneg (‖(q x : Amb n) - a x‖ - ‖(q x' : Amb n) - a x'‖),
      sq_nonneg (‖(q x : Amb n) - a x‖ - D), sq_nonneg (‖(q x' : Amb n) - a x'‖ - D)]
  have h8 := (h1.const_mul 3).add (h2.const_mul 3)
  have h9 := h8.add (integrable_const (μ := ν) (3 * D ^ 2))
  have h10 := integral_mono (hint _ (by fun_prop)) h9 hpt
  simp only [Pi.add_apply] at h10
  have h11 : ∫ q : Config X n, (3 * ‖(q x : Amb n) - a x‖ ^ 2 +
        3 * ‖(q x' : Amb n) - a x'‖ ^ 2 + 3 * D ^ 2) ∂ν =
      3 * ∫ q, ‖(q x : Amb n) - a x‖ ^ 2 ∂ν +
        3 * ∫ q, ‖(q x' : Amb n) - a x'‖ ^ 2 ∂ν + 3 * D ^ 2 := by
    rw [integral_add _ (integrable_const _), integral_add (h1.const_mul 3) (h2.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    exact h8
  rw [h11] at h10
  linarith

/-- The spins at a point with cubic coordinates, at two sites of nearby blocks, differ by the
local energy of the coarse field. -/
theorem norm_minimum_sub_le {g : Grid} {d : ℕ} (W : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (W.pred V) E)
    (zstar : EuclidCoords g.X d) (K CM Cmaj Cpr α rate : ℝ) (hK : 0 ≤ K) (hCM : 0 ≤ CM)
    (hCmaj : 0 ≤ Cmaj) (hα : 0 ≤ α)
    (hLip : ∀ (z z' : EuclidCoords g.X d) (x : g.X),
      ‖W.q V E z x - W.q V E z' x‖ ≤ K * ‖euclidSite z x - euclidSite z' x‖)
    (hz : ∀ x, ‖euclidSite zstar x‖ ≤ CM * (g.majorant rate V x) ^ 3)
    (hmaj1 : ∀ x, g.majorant rate V x ≤ 1)
    (hmaj : ∀ x, g.majorant rate V x ^ 2 ≤
      Cmaj * energy α (fun Y => (V Y : Amb (d+1))) (g.index x))
    (hpred : ∀ x, 3/4 < ‖g.predict W.φ W.incoming.K V x‖)
    (y y' : g.X) (hyy : siteDist (g.index y) (g.index y') ≤ 2)
    (hpr : ‖g.predict W.φ W.incoming.K V y - g.predict W.φ W.incoming.K V y'‖ ≤
      Cpr * Real.sqrt (energy α (fun Y => (V Y : Amb (d+1))) (g.index y))) :
    ‖W.q V E zstar y - W.q V E zstar y'‖ ≤
      (K * CM * Real.sqrt Cmaj * (1 + Real.exp α) + 3 * Cpr) *
        Real.sqrt (energy α (fun Y => (V Y : Amb (d+1))) (g.index y)) := by
  have hmajn : ∀ x, 0 ≤ g.majorant rate V x := fun x =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hdev : ∀ x, ‖W.q V E zstar x - W.pred V x‖ ≤
      K * CM * Real.sqrt Cmaj * Real.sqrt (energy α (fun Y => (V Y : Amb (d+1))) (g.index x)) := by
    intro x
    have h1 := hLip zstar 0 x
    rw [q_zero W V E hE] at h1
    have h2 : euclidSite (0 : EuclidCoords g.X d) x = 0 := rfl
    rw [h2, sub_zero] at h1
    have h3 : (g.majorant rate V x) ^ 3 ≤ g.majorant rate V x :=
      pow_le_of_le_one (hmajn x) (hmaj1 x) (by norm_num)
    have h4 : g.majorant rate V x ≤
        Real.sqrt Cmaj * Real.sqrt (energy α (fun Y => (V Y : Amb (d+1))) (g.index x)) := by
      rw [← Real.sqrt_mul hCmaj]
      exact Real.le_sqrt_of_sq_le (hmaj x)
    refine h1.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    exact (hz x).trans (mul_le_mul_of_nonneg_left (h3.trans h4) hCM)
  set e := energy α (fun Y => (V Y : Amb (d+1))) (g.index y) with he
  have hshift : Real.sqrt (energy α (fun Y => (V Y : Amb (d+1))) (g.index y')) ≤
      Real.exp α * Real.sqrt e := by
    have h1 := energy_le_shift hα (fun Y => (V Y : Amb (d+1))) _ _ hyy
    have h2 : Real.exp (2 * α) = (Real.exp α) ^ 2 := by
      rw [sq, ← Real.exp_add, two_mul]
    rw [h2] at h1
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)]
  have hT : ‖W.pred V y - W.pred V y'‖ ≤ 3 * (Cpr * Real.sqrt e) := by
    have hne : g.predict W.φ W.incoming.K V y' ≠ 0 := fun h => by
      have := hpred y'
      rw [h, norm_zero] at this
      norm_num at this
    exact (ConditionalTaylor.norm_hat_sub_hat (hpred y).le hne).trans
      (mul_le_mul_of_nonneg_left hpr (by norm_num))
  have h1 := norm_sub_le_norm_sub_add_norm_sub (W.q V E zstar y) (W.pred V y)
    (W.q V E zstar y')
  have h2 := norm_sub_le_norm_sub_add_norm_sub (W.pred V y) (W.pred V y') (W.q V E zstar y')
  have h3 : ‖W.pred V y' - W.q V E zstar y'‖ ≤
      K * CM * Real.sqrt Cmaj * (Real.exp α * Real.sqrt e) := by
    rw [norm_sub_rev]
    exact (hdev y').trans (mul_le_mul_of_nonneg_left hshift
      (mul_nonneg (mul_nonneg hK hCM) (Real.sqrt_nonneg _)))
  have h4 := hdev y
  rw [← he] at h4
  have h5 : (K * CM * Real.sqrt Cmaj * (1 + Real.exp α) + 3 * Cpr) * Real.sqrt e =
      K * CM * Real.sqrt Cmaj * Real.sqrt e +
      K * CM * Real.sqrt Cmaj * (Real.exp α * Real.sqrt e) + 3 * (Cpr * Real.sqrt e) := by
    ring
  linarith

/-- The variance of the test under the compact residual law at one coarse field. -/
theorem exists_residual_variance_le (d : ℕ) (hd : 2 ≤ d) (trunc : PassProfile (1/32) (1/16))
    (cstar CL cL CM rate Bp aP lam : ℝ) (hcs : 0 < cstar) (hCL : 0 < CL) (hcL : 0 < cL)
    (hCM : 0 < CM) (hrate : 0 < rate) (hBp : 0 < Bp) (haP : 0 < aP) (hlam : 0 ≤ lam)
    (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (W : ConditionalData g d), g.L = L → Legal10 g W.φ →
      W.trunc = trunc →
      ∀ (c₁ csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ),
      W.Input c₁ Bp aP csp M' p Cc ac Ch ch vh M Ader j →
      W.tests.τ * (4 * g.L) ≤ 1 → 8 * W.tests.τ * CompactMargins.expMass rate ≤ 1 →
      ∀ V ∈ chart W.tests.τ,
      (∀ x, ‖(W.centres V x : Amb (d+1)) - W.pred V x‖ + 2 * W.tests.σ < W.tests.τ / 32) →
      (∀ x, 3/4 < ‖g.predict W.φ W.incoming.K V x‖) →
      (∃ E : Frame d g.X, Stiff.IsFrame (W.pred V) E) →
      (∀ E : Frame d g.X, Stiff.IsFrame (W.pred V) E →
        (∀ z x, ‖W.q V E z x‖ = 1) ∧
        ∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = W.q V E z x) →
          q ∈ chart (W.tests.τ / 2)) →
      (∀ E : Frame d g.X, Stiff.IsFrame (W.pred V) E →
        ∃ zstar : EuclidCoords g.X d,
          (∀ x, ‖euclidSite zstar x‖ ≤ CM * (g.majorant rate V x) ^ 3) ∧
          ∃ N₀ : ℕ, ∀ m ≥ N₀, EuclidPotential (W.WM V E m) (cstar / (g.L : ℝ) ^ 2) ∧
            ∀ (x : g.X) (u : ℝ), 0 ≤ u →
              euclidLaw W.b (W.WM V E m) {z | u < ‖euclidSite (z - zstar) x‖} ≤
                ENNReal.ofReal (CL * Real.exp (-cL * W.b * u ^ 2))) →
      0 < g.regularFactor W.φ W.tests W.b W.incoming.U W.centres W.Z V →
      IsProbabilityMeasure (compactResidual W V) ∧
      ∀ x : g.X,
        ∫ q, (test g W.φ lam x q - ∫ q', test g W.φ lam x q' ∂compactResidual W V) ^ 2
            ∂compactResidual W V ≤
          C * W.b⁻¹ * (W.b⁻¹ + edgeCost V (g.index x)) := by
  obtain ⟨K, hK, hspin⟩ := exists_spin_lipschitz d trunc
  obtain ⟨Bq, hBq, hpoin⟩ := GradResidualPoincare.proof d hd trunc cstar hcs
  set α : ℝ := min rate aP with hα
  have hα0 : 0 < α := lt_min hrate haP
  obtain ⟨Cmaj, hCmaj, hmaj⟩ := exists_majorant_sq_le (r := rate) (a := α) hrate
    (min_le_left _ _)
  obtain ⟨Cpr, hCpr, hpr⟩ := exists_predict_sub_le (B := Bp) (r := aP) (a := α) hBp haP hα0.le
    (min_le_right _ _)
  obtain ⟨Cgr, hCgr, hgr⟩ := exists_integral_gradient_le (α := α) (lam := lam) hα0 hlam L
  set S0 : ℝ := K ^ 2 * (CL / cL) with hS0
  have hS00 : 0 ≤ S0 := mul_nonneg (sq_nonneg _) (div_nonneg hCL.le hcL.le)
  set A : ℝ := K * CM * Real.sqrt Cmaj * (1 + Real.exp α) + 3 * Cpr with hA
  set P : ℝ := 6 * S0 + 3 * A ^ 2 + 1 with hP
  have hP0 : 0 < P := by positivity
  refine ⟨Bq * ((L : ℝ) ^ 2 + 1) * Cgr * P, by positivity, ?_⟩
  intro g W hgL hleg htr c₁ csp M' p Cc ac Ch ch vh M Ader j hin hτL hτm V hV hc hpred
    hframe htay hconv hfac
  have hin' := hin
  obtain ⟨-, -, hvalid, hprec, -, -, hbτ, -, hhist⟩ := hin'
  have hτ : 0 < W.tests.τ := hvalid.2.2.2.2.1
  have hτ1 : W.tests.τ < 1 := hvalid.2.2.2.2.2.1
  have hσ : 0 < W.tests.σ := hvalid.2.2.2.2.2.2.2.2.2.2.1
  have hb : 0 < W.b := lt_of_lt_of_le (by positivity) hbτ
  have hV2 : V ∈ chart (2 * W.tests.τ) := fun e => (hV e).trans_le (by linarith)
  have hZ : ∀ q ∈ chart W.tests.τ, 0 ≤ W.Z (q, V) := fun q hq =>
    (hhist.2.2.1 (q, V) ⟨hq, fun e => (hV e).trans_le (by linarith)⟩).le
  obtain ⟨hprob, -⟩ := GradResidualPoincare.compactResidual_support W V hσ hZ hfac
  refine ⟨hprob, fun x => ?_⟩
  set ν := compactResidual W V with hν
  obtain ⟨E, hE⟩ := hframe
  obtain ⟨hunit, hch⟩ := htay E hE
  obtain ⟨zstar, hzstar, N₀, hN⟩ := hconv E hE
  have hz : ∀ z, (∀ x, ‖W.q V E z x‖ = 1) ∧
      W.q V E z ∈ ambientChart (chart (W.tests.τ / 2)) := fun z =>
    ⟨hunit z, grad_chart_of_coord _ _ (hunit z) (hch z)⟩
  have hF : FieldFrame W V E := ⟨hE, hτ, hτ1⟩
  have hγ' : 0 < cstar / (g.L : ℝ) ^ 2 := (hN N₀ le_rfl).1.1
  have hloc : W.localFrame V E V = E := by
    funext y u
    simp [ConditionalData.localFrame, transport, (hE y).2.2 u]
  have hlim : ∀ H : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ) →
      Tendsto (fun m => ∫ z, normalizedExtension H (W.q V E z) ∂euclidLaw W.b (W.WM V E m))
        atTop (𝓝 (∫ q, H q ∂ν)) := by
    intro H hH
    have h := GradNormalizedWallLimit.proof d hd g W c₁ Bp aP csp M' p Cc ac Ch ch vh M Ader j
      hin V hV E hE hc hz ⟨_, N₀, hγ', fun m hm => (hN m hm).1⟩ hfac H hH 0 (by norm_num)
      Fin.elim0 Fin.elim0
    have hfam : ∀ m, W.family V E (some m) V = W.WM V E m := fun m => by
      change W.WM V (W.localFrame V E V) m = W.WM V E m
      rw [hloc]
    simp only [jet, iteratedFDeriv_zero_apply, CompactLocalCentres.normalizedExtension_coe,
      hloc, hfam] at h
    exact h
  have htail : ∀ᶠ m in atTop, ∀ (y : g.X) (u : ℝ), 0 ≤ u →
      euclidLaw W.b (W.WM V E m) {z | u < ‖euclidSite (z - zstar) y‖} ≤
        ENNReal.ofReal (CL * Real.exp (-(cL * W.b) * u ^ 2)) := by
    filter_upwards [eventually_ge_atTop N₀] with m hm y u hu
    rw [← neg_mul cL W.b]
    exact (hN m hm).2 y u hu
  have hsecond : ∀ y, ∫ q, ‖(q y : Amb (d+1)) - W.q V E zstar y‖ ^ 2 ∂ν ≤ S0 * W.b⁻¹ := by
    intro y
    refine (integral_spin_sq_le W V E hunit ν hlim zstar K CL (cL * W.b) hCL.le
      (mul_pos hcL hb) (hspin g W V E htr hF) htail y).trans (le_of_eq ?_)
    rw [hS0]
    field_simp
  -- the points about which the spins fluctuate
  have hmaj1 : ∀ y, g.majorant rate V y ≤ 1 := fun y => by
    refine (ConditionalInterpolation.majorant_le hrate hτ.le hV2 y).trans ?_
    linarith
  have hPb : ∀ y Y, |g.P W.φ W.incoming.K y Y| ≤
      Bp * Real.exp (-aP * siteDist (g.index y) Y) := fun y Y =>
    le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
      (hprec.2.2.2.2.2 y Y 0)
  have hP1 : ∀ y, ∑ Y, g.P W.φ W.incoming.K y Y = 1 := hprec.2.2.2.2.1
  have hpair : ∀ y y' : g.X, siteDist (g.index y) (g.index y') ≤ 2 →
      ∫ q, ‖(q y : Amb (d+1)) - (q y' : Amb (d+1))‖ ^ 2 ∂ν ≤
        P * (W.b⁻¹ + energy α (fun Y => (V Y : Amb (d+1))) (g.index y)) := by
    intro y y' hyy
    set e := energy α (fun Y => (V Y : Amb (d+1))) (g.index y) with he
    have he0 : 0 ≤ e := energy_nonneg _ _ _
    have hD : ‖W.q V E zstar y - W.q V E zstar y'‖ ≤ A * Real.sqrt e :=
      norm_minimum_sub_le W V E hE zstar K CM Cmaj Cpr α rate hK.le hCM.le hCmaj.le hα0.le
        (hspin g W V E htr hF) hzstar hmaj1 (fun x => hmaj g (d+1) V x) hpred y y' hyy
        (hpr g (d+1) (g.P W.φ W.incoming.K) V hPb hP1 y y' hyy)
    refine (integral_pair_sq_le ν (W.q V E zstar) y y' (S0 * W.b⁻¹) _ (hsecond y) (hsecond y')
      hD).trans ?_
    rw [mul_pow, Real.sq_sqrt he0, hP]
    have h1 : 0 ≤ W.b⁻¹ := (inv_pos.mpr hb).le
    nlinarith [mul_nonneg hS00 he0, mul_nonneg (sq_nonneg A) h1]
  -- the Poincare inequality
  have hmem : ∀ᵐ q ∂ν, q ∈ chart W.tests.τ := by
    have h : ∀ᵐ q ∂(productUnif g.X (d+1)).restrict (chart W.tests.τ), q ∈ chart W.tests.τ :=
      ae_restrict_mem (CompactLocalCentres.isOpen_chart _).measurableSet
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  have hvar := variance_le_of_poincare ν W.tests.τ (Bq * (g.L : ℝ) ^ 2 / W.b)
    (test g W.φ lam x) (contDiffOn_test hleg hτ.le hτL lam x)
    (hpoin g W c₁ Bp aP csp M' p Cc ac Ch ch vh M Ader j htr hin V hV E hE hc hz
      ⟨N₀, fun m hm => (hN m hm).1⟩ hfac)
  have hgrad := hgr g W.φ hleg hgL (d+1) W.tests.τ hτ.le hτL ν hmem V P W.b⁻¹ hP0.le
    (inv_pos.mpr hb).le hpair x
  refine hvar.trans ?_
  have h1 : 0 ≤ W.b⁻¹ + edgeCost V (g.index x) := by
    have h2 : 0 ≤ edgeCost V (g.index x) := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    exact add_nonneg (inv_pos.mpr hb).le h2
  refine (mul_le_mul_of_nonneg_left hgrad (by positivity)).trans ?_
  have h3 : (g.L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 + 1 := by
    rw [hgL]
    linarith
  calc Bq * (g.L : ℝ) ^ 2 / W.b * (Cgr * P * (W.b⁻¹ + edgeCost V (g.index x)))
      = Bq * (g.L : ℝ) ^ 2 * Cgr * P * W.b⁻¹ * (W.b⁻¹ + edgeCost V (g.index x)) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ _ := by
      have h4 : 0 ≤ W.b⁻¹ := (inv_pos.mpr hb).le
      gcongr

end SigmaModel.TiltGrowthVariance
