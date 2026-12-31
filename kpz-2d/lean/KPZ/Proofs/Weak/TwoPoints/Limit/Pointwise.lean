module

public import KPZ.Defs.Mollifier
public import KPZ.Proofs.Weak.TwoPoints.KernelBounds
public import KPZ.Proofs.Weak.TwoPoints.Limit.Bracket
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.GaussianSum
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paper 1, Remark 6.7: the smoothed periodised kernels converge pointwise

`K_{d,l}(σ; y, z) = ∫ ρ_d(w) (bracket of (e.ex.a) on 𝕋_l at w) dw` tends to the integrand of
`(e.ex.a)` as `d → 0` and `l → ∞`, for every `σ > 1` and `y, z`:

* `0 ≤ p^l_t(x) - p_t(x) ≤ 4 (1/(l √(2πt)) + 1/l²)` for `|x| ≤ l/2` (the translates by
  nonzero lattice vectors are at most four times the heat kernel at time `4t` there, and
  `KPZ.resolvent_periodize_heat_zero_le` bounds their sum);
* the mollifier `ρ_d` has mass one and support in `B_{d/4}`, and the planar bracket is continuous.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak.TwoPoints.LimitAux

/-! ### The periodised heat kernel converges to the planar one -/

/-- A nonzero point of the lattice `lℤ²` has norm at least `l`. -/
theorem le_norm_of_mem_lattice {l : ℝ≥0∞} {β : Plane} (hβ : β ∈ lattice l) (h0 : β ≠ 0) :
    l.toReal ≤ ‖β‖ := by
  obtain ⟨m, rfl⟩ := hβ
  have hm : m ≠ 0 := by
    rintro rfl
    apply h0
    show l.toReal • (WithLp.toLp 2 fun i => (((0 : Fin 2 → ℤ) i : ℤ) : ℝ) : Plane) = 0
    rw [toLp_intCast_zero, smul_zero]
  have hN : (1 : ℝ) ≤ (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by
    have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra! h
      apply hm
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hz : ((m 0 ^ 2 + m 1 ^ 2 : ℤ) : ℝ) = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by push_cast; ring
    rw [← hz]
    have : (1 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 := by
      rcases hne with h | h
      · have := Int.one_le_abs h
        nlinarith [sq_abs (m 0), sq_nonneg (m 1)]
      · have := Int.one_le_abs h
        nlinarith [sq_abs (m 1), sq_nonneg (m 0)]
    exact_mod_cast this
  have hsq : ‖l.toReal • (WithLp.toLp 2 (fun i => (m i : ℝ)) : Plane)‖ ^ 2 =
      l.toReal ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
  have ha := ENNReal.toReal_nonneg (a := l)
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [hsq]
  nlinarith [sq_nonneg l.toReal]

/-- **The torus kernel is close to the planar one**: for `|x| ≤ l/2`,
`0 ≤ p^l_t(x) - p_t(x) ≤ 4 (1/(l √(2πt)) + 1/l²)`. -/
theorem periodize_heat_sub_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    {x : Plane} (hx : ‖x‖ ≤ l.toReal / 2) :
    0 ≤ periodize l (heatKernel t) x - heatKernel t x ∧
      periodize l (heatKernel t) x - heatKernel t x ≤
        4 * (1 / (l.toReal * Real.sqrt (Real.pi * (2 * t))) + 1 / l.toReal ^ 2) := by
  classical
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  let z0 : lattice l := ⟨0, WeightAux.zero_mem_lattice l⟩
  have hs1 := freeHeat_summable ha.ne' ht x
  have hs2 := freeHeat_summable ha.ne' (by positivity : 0 < 2 * (2 * t)) 0
  have e1 := hs1.tsum_eq_add_tsum_ite z0
  have e2 := hs2.tsum_eq_add_tsum_ite z0
  have hz0 : ((z0 : lattice l) : Plane) = 0 := rfl
  simp only [hz0, sub_zero] at e1 e2
  unfold periodize
  rw [e1]
  have hq := resolvent_periodize_heat_zero_le ha.ne' (by positivity : 0 < 2 * t)
  unfold periodize at hq
  rw [e2] at hq
  have hp0 : heatKernel (2 * (2 * t)) 0 = 1 / (4 * Real.pi * (2 * t)) := by
    simp only [heatKernel, norm_zero]
    simp
    ring
  rw [hp0] at hq
  have hterm : ∀ β : lattice l,
      (if β = z0 then 0 else heatKernel t (x - β)) ≤
        4 * (if β = z0 then 0 else heatKernel (2 * (2 * t)) (0 - β)) := by
    intro β
    split_ifs with hβ
    · simp
    · have hne : (β : Plane) ≠ 0 := fun h => hβ (Subtype.ext h)
      have hb := le_norm_of_mem_lattice β.2 hne
      have hd : ‖(β : Plane)‖ / 2 ≤ ‖x - β‖ := by
        have := norm_sub_norm_le (β : Plane) x
        rw [norm_sub_rev] at this
        linarith
      simp only [heatKernel, zero_sub, norm_neg]
      have hexp : Real.exp (-‖x - (β : Plane)‖ ^ 2 / (2 * t)) ≤
          Real.exp (-‖(β : Plane)‖ ^ 2 / (2 * (2 * (2 * t)))) := by
        rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (‖(β : Plane)‖ / 2) ^ 2 ≤ ‖x - β‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hd 2
        nlinarith
      have hc : (2 * Real.pi * t)⁻¹ = 4 * (2 * Real.pi * (2 * (2 * t)))⁻¹ := by
        field_simp
        ring
      rw [hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
        (by norm_num)
  have hnn : ∀ β : lattice l, 0 ≤ (if β = z0 then 0 else heatKernel t (x - β)) := by
    intro β
    split_ifs
    · exact le_rfl
    · exact resolvent_heatKernel_nonneg ht.le _
  have hsum1 : Summable fun β : lattice l => (if β = z0 then 0 else heatKernel t (x - β)) :=
    (hs1.indicator {β | β ≠ z0}).congr fun β => by
      by_cases h : β = z0 <;> simp [h]
  have hsum2 : Summable fun β : lattice l =>
      (if β = z0 then 0 else heatKernel (2 * (2 * t)) (0 - β)) :=
    (hs2.indicator {β | β ≠ z0}).congr fun β => by
      by_cases h : β = z0 <;> simp [h]
  have hle := hsum1.tsum_le_tsum hterm (hsum2.mul_left 4)
  rw [tsum_mul_left] at hle
  constructor
  · simp only [add_sub_cancel_left]
    exact tsum_nonneg hnn
  · simp only [add_sub_cancel_left]
    have h4 : 1 / (4 * Real.pi * (2 * t)) +
        ∑' β : lattice l, (if β = z0 then 0 else heatKernel (2 * (2 * t)) (0 - β)) -
        1 / (4 * Real.pi * (2 * t)) ≤
        1 / (l.toReal * Real.sqrt (Real.pi * (2 * t))) + 1 / l.toReal ^ 2 := by linarith
    rw [add_sub_cancel_left] at h4
    linarith

/-- The error bound `4 (1/(l √(2πt)) + 1/l²)` is antitone in `t`. -/
theorem heat_error_antitone {a t t' : ℝ} (ha : 0 < a) (ht : 0 < t) (htt : t ≤ t') :
    4 * (1 / (a * Real.sqrt (Real.pi * (2 * t'))) + 1 / a ^ 2) ≤
      4 * (1 / (a * Real.sqrt (Real.pi * (2 * t))) + 1 / a ^ 2) := by
  have h1 : 0 < Real.sqrt (Real.pi * (2 * t)) := Real.sqrt_pos.2 (by positivity)
  gcongr

theorem tendsto_heat_error (t : ℝ) :
    Tendsto (fun a : ℝ => 4 * (1 / (a * Real.sqrt (Real.pi * (2 * t))) + 1 / a ^ 2)) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ => 1 / (a * Real.sqrt (Real.pi * (2 * t)))) atTop (𝓝 0) := by
    simp_rw [one_div, mul_inv]
    simpa only [zero_mul] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (Real.sqrt (Real.pi * (2 * t)))⁻¹
  have h2 : Tendsto (fun a : ℝ => 1 / a ^ 2) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  simpa only [add_zero, mul_zero] using (h1.add h2).const_mul 4

/-! ### The planar bracket -/

/-- The bracket of `(e.ex.a)` on the plane, at the smoothing variable `w`. -/
noncomputable def planeBracket (σ : ℝ) (y z w : Plane) : ℝ :=
  heatKernel (2 * (σ - 1)) (y - z - w) - 2 * heatKernel (2 * σ - 1) (y - w) -
    2 * heatKernel (2 * σ - 1) (z - w) + 3 * heatKernel (2 * σ) (-w)

theorem planeBracket_zero (σ : ℝ) (y z : Plane) : planeBracket σ y z 0 = integrand (y, z) σ := by
  simp only [planeBracket, integrand, sub_zero, neg_zero]

theorem continuous_planeBracket {σ : ℝ} (hσ : 1 < σ) (y z : Plane) :
    Continuous (planeBracket σ y z) := by
  have hc : ∀ t : ℝ, 0 < t → Continuous (heatKernel t) := fun t _ => by
    unfold heatKernel
    fun_prop
  unfold planeBracket
  have h1 := hc (2 * (σ - 1)) (by linarith)
  have h2 := hc (2 * σ - 1) (by linarith)
  have h3 := hc (2 * σ) (by linarith)
  fun_prop

/-- `|bracket on 𝕋_l - bracket on ℝ²| ≤ 8 · 4 (1/(l √(2πτ)) + 1/l²)` when all the points are in
the ball of radius `l/2`, with `τ = 2(σ-1)`. -/
theorem abs_torusBracket_sub_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {σ : ℝ} (hσ : 1 < σ)
    {y z w : Plane} (hyzw : ‖y‖ + ‖z‖ + ‖w‖ ≤ l.toReal / 2) :
    |torusBracket l σ y z w - planeBracket σ y z w| ≤
      8 * (4 * (1 / (l.toReal * Real.sqrt (Real.pi * (2 * (2 * (σ - 1))))) +
        1 / l.toReal ^ 2)) := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  set E := 4 * (1 / (l.toReal * Real.sqrt (Real.pi * (2 * (2 * (σ - 1))))) + 1 / l.toReal ^ 2)
  have hτ : 0 < 2 * (σ - 1) := by linarith
  have hY := norm_nonneg y
  have hZ := norm_nonneg z
  have hW := norm_nonneg w
  have n1 : ‖y - z - w‖ ≤ l.toReal / 2 :=
    ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans hyzw
  have n2 : ‖y - w‖ ≤ l.toReal / 2 := (norm_sub_le _ _).trans (by linarith)
  have n3 : ‖z - w‖ ≤ l.toReal / 2 := (norm_sub_le _ _).trans (by linarith)
  have n4 : ‖-w‖ ≤ l.toReal / 2 := by rw [norm_neg]; linarith
  have d1 := periodize_heat_sub_le hl hlt hτ n1
  have d2 := periodize_heat_sub_le hl hlt (by linarith : 0 < 2 * σ - 1) n2
  have d3 := periodize_heat_sub_le hl hlt (by linarith : 0 < 2 * σ - 1) n3
  have d4 := periodize_heat_sub_le hl hlt (by linarith : 0 < 2 * σ) n4
  have a2 := heat_error_antitone ha hτ (by linarith : 2 * (σ - 1) ≤ 2 * σ - 1)
  have a4 := heat_error_antitone ha hτ (by linarith : 2 * (σ - 1) ≤ 2 * σ)
  have hE : 0 ≤ E := by positivity
  unfold torusBracket planeBracket
  rw [abs_le]
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]

/-! ### The mollifier `ρ_d` -/

variable (η : Mollifier)

theorem rho_hasCompactSupport {d : ℝ} (hd : 0 < d) : HasCompactSupport (rescale d η.autocorr) :=
  HasCompactSupport.intro' (isCompact_closedBall 0 (d / 4)) Metric.isClosed_closedBall
    fun x hx => resolvent_rescale_autocorr_vanishes η hd (by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)

theorem integrable_rho_mul {d : ℝ} (hd : 0 < d) {g : Plane → ℝ} (hg : Continuous g) :
    Integrable (fun w => rescale d η.autocorr w * g w) :=
  ((resolvent_continuous_rescale_autocorr η d).mul hg).integrable_of_hasCompactSupport
    ((rho_hasCompactSupport η hd).mul_right)

theorem integrable_rho {d : ℝ} (hd : 0 < d) : Integrable (rescale d η.autocorr) := by
  simpa only [mul_one] using integrable_rho_mul η hd (g := fun _ => (1 : ℝ)) continuous_const

theorem integral_rho {d : ℝ} (hd : 0 < d) : ∫ w, rescale d η.autocorr w = 1 := by
  have h := resolvent_lintegral_rescale_autocorr η hd
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rho η hd)
    (ae_of_all _ (resolvent_rescale_autocorr_nonneg η))] at h
  have h0 : 0 ≤ ∫ w, rescale d η.autocorr w :=
    integral_nonneg (resolvent_rescale_autocorr_nonneg η)
  rwa [ENNReal.ofReal_eq_one] at h

theorem norm_le_of_rho_ne_zero {d : ℝ} (hd : 0 < d) {w : Plane}
    (hw : rescale d η.autocorr w ≠ 0) : ‖w‖ ≤ d / 4 := by
  by_contra h
  exact hw (resolvent_rescale_autocorr_vanishes η hd (not_le.1 h))

/-- `|∫ ρ_d g| ≤ C` when `|g| ≤ C` on `B_{d/4}`. -/
theorem abs_integral_rho_mul_le {d : ℝ} (hd : 0 < d) {g : Plane → ℝ} {C : ℝ}
    (hg : ∀ w, ‖w‖ ≤ d / 4 → |g w| ≤ C) :
    |∫ w, rescale d η.autocorr w * g w| ≤ C := by
  have hC : (∫ w, rescale d η.autocorr w * C) = C := by
    rw [integral_mul_const, integral_rho η hd, one_mul]
  rw [← Real.norm_eq_abs, ← hC]
  refine norm_integral_le_of_norm_le ((integrable_rho η hd).mul_const C) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (resolvent_rescale_autocorr_nonneg η w)]
  by_cases hw : rescale d η.autocorr w = 0
  · rw [hw, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hg w (norm_le_of_rho_ne_zero η hd hw))
      (resolvent_rescale_autocorr_nonneg η w)

/-! ### The smoothed kernel and its pointwise limit -/

/-- The integrand of `a_{d,l}` after the integration in `w`:
`K_{d,l}(σ; y, z) = ∫ ρ_d(w) (bracket on 𝕋_l at w) dw`. -/
noncomputable def torusK (d : ℝ) (l : ℝ≥0∞) (σ : ℝ) (y z : Plane) : ℝ :=
  ∫ w, rescale d η.autocorr w * torusBracket l σ y z w

theorem continuous_torusBracket {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {σ : ℝ} (hσ : 1 < σ)
    (y z : Plane) : Continuous (torusBracket l σ y z) := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hc : ∀ t : ℝ, 0 < t → Continuous (periodize l (heatKernel t)) := fun t ht =>
    (freeHeat_periodized_spatial ha ht).1.continuous
  have h1 := hc (2 * (σ - 1)) (by linarith)
  have h2 := hc (2 * σ - 1) (by linarith)
  have h3 := hc (2 * σ) (by linarith)
  unfold torusBracket
  fun_prop

/-- **Pointwise convergence of the smoothed periodised kernels**: for `σ > 1`,
`K_{d,l}(σ; y, z) → integrand of (e.ex.a)` as `d → 0⁺`, `l → ∞`. -/
theorem tendsto_torusK {σ : ℝ} (hσ : 1 < σ) (y z : Plane) :
    Tendsto (fun p : ℝ × ℝ => torusK η p.1 (ENNReal.ofReal p.2) σ y z)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (integrand (y, z) σ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- continuity of the planar bracket at `w = 0`
  have hcont := (continuous_planeBracket hσ y z).continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r, hr, hr'⟩ := hcont (ε / 4) (by positivity)
  -- the torus error
  have herr := (tendsto_heat_error (2 * (σ - 1))).const_mul 8
  rw [mul_zero] at herr
  have hev := herr.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have hbig : ∀ᶠ a : ℝ in atTop, 2 * (‖y‖ + ‖z‖ + 1) ≤ a ∧ 1 ≤ a :=
    (eventually_ge_atTop _).and (eventually_ge_atTop 1)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < min r 1 :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (gt_mem_nhds (lt_min hr one_pos)))
  filter_upwards [hsmall.prod_mk (hev.and hbig)] with p hp
  obtain ⟨⟨hd, hdr⟩, hl8, hbig1, hl1⟩ := hp
  change 0 < p.1 at hd
  have hdr1 : p.1 < r := hdr.trans_le (min_le_left _ _)
  have hd1 : p.1 < 1 := hdr.trans_le (min_le_right _ _)
  set l := ENNReal.ofReal p.2
  have hl : 0 < l := ENNReal.ofReal_pos.2 (by linarith)
  have hlt : l < ⊤ := ENNReal.ofReal_lt_top
  have hlr : l.toReal = p.2 := ENNReal.toReal_ofReal (by linarith)
  rw [Real.dist_eq]
  have hI : (∫ w, rescale p.1 η.autocorr w * integrand (y, z) σ) = integrand (y, z) σ := by
    rw [integral_mul_const, integral_rho η hd, one_mul]
  have hsplit : torusK η p.1 l σ y z - integrand (y, z) σ =
      ∫ w, rescale p.1 η.autocorr w * (torusBracket l σ y z w - integrand (y, z) σ) := by
    calc torusK η p.1 l σ y z - integrand (y, z) σ
        = (∫ w, rescale p.1 η.autocorr w * torusBracket l σ y z w) -
          ∫ w, rescale p.1 η.autocorr w * integrand (y, z) σ := by rw [hI]; rfl
      _ = _ := by
        rw [← integral_sub (integrable_rho_mul η hd (continuous_torusBracket hl hlt hσ y z))
          ((integrable_rho η hd).mul_const _)]
        simp only [mul_sub]
  rw [hsplit]
  refine lt_of_le_of_lt (abs_integral_rho_mul_le η hd (C := ε / 2) fun w hw => ?_) (by linarith)
  have hw1 : ‖w‖ ≤ 1 := hw.trans (by linarith)
  have h1 := abs_torusBracket_sub_le hl hlt hσ (y := y) (z := z) (w := w)
    (by rw [hlr]; linarith)
  rw [hlr] at h1
  have h2 : |planeBracket σ y z w - integrand (y, z) σ| < ε / 4 := by
    rw [← planeBracket_zero, ← Real.dist_eq]
    exact hr' (by rw [dist_zero_right]; linarith)
  calc |torusBracket l σ y z w - integrand (y, z) σ|
      ≤ |torusBracket l σ y z w - planeBracket σ y z w| +
        |planeBracket σ y z w - integrand (y, z) σ| := abs_sub_le _ _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add (h1.trans hl8.le) h2.le
    _ = ε / 2 := by ring

end KPZ.Weak.TwoPoints.LimitAux
