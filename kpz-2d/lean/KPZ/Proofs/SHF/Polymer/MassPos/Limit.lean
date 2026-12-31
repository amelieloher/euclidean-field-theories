module

public import KPZ.Proofs.SHF.Polymer.Construct.Reference
public import KPZ.Proofs.SHF.Polymer.MassPos.Prelimit
public import KPZ.Statements.SHF.KernelLimit
import KPZ.Proofs.SHF.Polymer.FixedGaps
import KPZ.Proofs.SHF.Polymer.CM1.Limit
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import KPZ.Proofs.SHF.KernelLimit.All
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positivity of the limit mass at reference limit points

Source: `paper-shf/sections/07-polymer.tex:17`: "the numerator of the polymer (e.polymer) has the
total mass `∬ p_b(x) p_b(y) Z^θ_{b,T-b}(dx,dy) = K^{θ,b}_{0,T}(0,0)`, which is positive and finite
almost surely by Lemma 2.3(c)", in the limit-point reading.

At a reference limit point `Z₀` (along strengths `v_k → 0`), for `b > 0` and strictly increasing
`t_0 < … < t_{m+1}`, every limit in probability `L` of `N^{*,ς}(1) = gapIntegral Z₀ b ς t 1` as
`ς → 0⁺` is almost surely positive (`KPZ.SHF.limitMassPos : PolymerConstruct.LimitMassPos`).

Proof (no (CM2)/(CM3), no law of `K^{Z₀,b}` needed):
* `X_{ς,k} = N^ς_{v_k}(1) → N^{*,ς}(1)` in law as `k → ∞` (Lemma 7.1, `fddTendsto_gapIntegral`), and
  `N^{*,ς}(1) → L` in probability as `ς → 0⁺`;
* `E[(X_{ς,k} - Y_k)²] ≤ A/(1 + log(2/ς))` uniformly in `k` (`lintegral_sq_gapIntegral_sub_pair_le`,
  Corollary 3.5 and Chapman–Kolmogorov), with the one-piece integrals
  `Y_k = ∬ p_b(x) p_b(y) 𝒵^{v_k}_{t_0,t_{m+1}}(x,y) dx dy`;
* so `Y_k → L` in law (Billingsley, Theorem 3.2, `tendstoInDistribution_of_approx`); also
  `Y_k → K = ∬ p_b(x) p_b(y) Z₀_{t_0,t_{m+1}}(dx,dy)` in law (Lemma 7.1 with one piece), so `L` and
  `K` have the same law;
* `K = K^{Z₀,b}_{t_0-b,t_{m+1}+b}(0,0)` is almost surely in `(0, ∞)` (Lemma 2.3(c),
  `kernelLimit_partFunctions`), pathwise.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerProof.MassPos

/-- The equation in units of `R_*` with `v ≤ 1` lies in the window `𝔉(1)` (as SHF-P61a's
`CM1.window_refCutoff`, private to its module). -/
theorem window_refCutoff {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : Window 1 (refCutoff v) v where
  d_pos := Real.exp_pos _
  v_pos := hv
  v_le := hv1
  log_le := by
    rw [one_div, Real.log_inv, refCutoff, Real.log_exp, neg_neg]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith

/-- The one-piece gap integral does not depend on the gap. -/
theorem gapIntegral_pair_eq {Ω : Type*} (Z : Flow Ω) (b ς ς' s u : ℝ) (ω : Ω) :
    gapIntegral Z b ς ![s, u] (fun _ => 1) ω = gapIntegral Z b ς' ![s, u] (fun _ => 1) ω := by
  rw [gapIntegral_pair, gapIntegral_pair]

theorem pair_eq_self (t : Fin 2 → ℝ) : ![t 0, t (Fin.last 1)] = t := by
  funext i
  fin_cases i <;> rfl

theorem strictMono_pair {s u : ℝ} (h : s < u) : StrictMono ![s, u] :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    rw [Fin.fin_one_eq_zero i]
    simpa using h

/-- **Positivity of the one-piece integral of a reference limit point** (Lemma 2.3(c)):
`∬ p_b(x) p_b(y) Z₀_{s,u}(dx,dy) = K^{Z₀,b}_{s-b,u+b}(0,0) ∈ (0, ∞)` almost surely. -/
theorem ae_gapIntegral_pair_pos {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) {b : ℝ} (hb : 0 < b)
    {s u : ℝ} (hsu : s < u) (ς : ℝ) :
    ∀ᵐ ω ∂P, 0 < gapIntegral Z₀ b ς ![s, u] (fun _ => 1) ω := by
  let q : SmoothingTriple := ⟨(b, s - b, u + b), hb, by linarith⟩
  filter_upwards [kernelLimit_partFunctions.1 η Ω P Z₀ hZ₀ q] with ω hω
  obtain ⟨hpos, hfin⟩ := hω.1 0 0
  have he : flowKernel Z₀ b (s - b) (u + b) 0 0 ω = ∫⁻ w, endWeight b w ∂(Z₀ s u ω) := by
    rw [flowKernel, ite_eq_left (by linarith)]
    simp only [sub_add_cancel, add_sub_cancel_right, sub_zero, zero_sub, heatKernel_neg]
    rfl
  change 0 < flowKernel Z₀ b (s - b) (u + b) 0 0 ω at hpos
  change flowKernel Z₀ b (s - b) (u + b) 0 0 ω < ⊤ at hfin
  rw [he] at hpos hfin
  rw [gapIntegral_pair, integral_heat_pair_eq hb]
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

/-- `A/(1 + log(2/ς)) → 0` as `ς → 0⁺`. -/
theorem tendsto_div_log (A : ℝ) :
    Tendsto (fun ς : ℝ => A / (1 + Real.log (2 / ς))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ς : ℝ => 2 / ς) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop two_pos
  have h2 : Tendsto (fun ς : ℝ => 1 + Real.log (2 / ς)) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h1)
  exact tendsto_const_nhds.div_atTop h2

/-- **The uniform approximation in probability** of Billingsley's Theorem 3.2: for `δ, ε > 0`,
eventually as `ς → 0⁺`, eventually in `k`, `P[|N^ς_{v_k}(1) - Y_k| ≥ δ] ≤ ε`, with the one-piece
integrals `Y_k` (Chebyshev and `lintegral_sq_gapIntegral_sub_pair_le`). -/
theorem eventually_measure_dist_le (η : Mollifier) {v : ℕ → ℝ} (hvpos : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {b : ℝ} (hb : 0 < b) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (ς₁ : ℝ)
    (hmX : ∀ (ς : ℝ) (k : ℕ), 0 < ς → (∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc) →
      AEMeasurable (gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t
        (fun _ => 1)) (N.P k))
    (hmY : ∀ k, AEMeasurable (gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς₁
      ![t 0, t (Fin.last (m + 1))] (fun _ => 1)) (N.P k))
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, N.P k {ω | δ ≤ dist
      (gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t (fun _ => 1) ω)
      (gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς₁
        ![t 0, t (Fin.last (m + 1))] (fun _ => 1) ω)} ≤ ENNReal.ofReal ε := by
  cases m with
  | zero =>
    refine Eventually.of_forall fun ς => Eventually.of_forall fun k => ?_
    have he : ∀ ω, gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t
        (fun _ => 1) ω = gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς₁
          ![t 0, t (Fin.last (0 + 1))] (fun _ => 1) ω := fun ω => by
      rw [gapIntegral_pair_eq _ b ς₁ ς, pair_eq_self]
    have hempty : {ω | δ ≤ dist
        (gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t (fun _ => 1) ω)
        (gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς₁
          ![t 0, t (Fin.last (0 + 1))] (fun _ => 1) ω)} = ∅ := by
      ext ω
      simp only [he, dist_self, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hδ
    rw [hempty, measure_empty]
    exact zero_le
  | succ m =>
    obtain ⟨C, -, hpre⟩ := lintegral_sq_gapIntegral_sub_pair_le η
    obtain ⟨Δ₀, hΔ, hgapΔ⟩ : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
        ∀ i : Fin (m + 1 + 1), Δ₀ ≤ t i.succ - t i.castSucc :=
      ⟨Finset.univ.inf' Finset.univ_nonempty fun i : Fin (m + 1 + 1) => t i.succ - t i.castSucc,
        (Finset.lt_inf'_iff _).2 fun i _ => sub_pos.2 (ht (Fin.castSucc_lt_succ (i := i))),
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    set A := (C * (((m + 2 : ℕ) : ℝ) - 1) * Real.exp (C * (t (Fin.last (m + 1 + 1)) - t 0))) ^ 2 *
      (∫ x, heatKernel b x ^ 2) * (∫ x, heatKernel b x ^ 2) with hA
    have hεδ : 0 < ε * δ ^ 2 := by positivity
    have hlim := (tendsto_order.1 (tendsto_div_log A)).2 (ε * δ ^ 2) hεδ
    have hsmall : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς ∈ Iic (min (2 * Δ₀ / 3) 2) :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by positivity))
    filter_upwards [hlim, PolymerConstruct.eventually_small_gap ht, hsmall] with ς hςA hς hςΔ
    rw [mem_Iic, le_min_iff] at hςΔ
    filter_upwards [hv0.eventually (gt_mem_nhds one_pos)] with k hk
    have hb' := hpre _ _ (window_refCutoff (hvpos k) hk.le) (N.Ω k) (N.P k) (N.ξ k) (N.white k)
      b hb m t Δ₀ hΔ hgapΔ ς hς.1 hςΔ.1 hςΔ.2
    simp only [gapIntegral_pair_eq _ b ς ς₁] at hb'
    set X := gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t (fun _ => 1)
    set Y := gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς₁
      ![t 0, t (Fin.last (m + 1 + 1))] (fun _ => 1)
    have hf : AEMeasurable (fun ω => ENNReal.ofReal ((X ω - Y ω) ^ 2)) (N.P k) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hmX ς k hς.1 hς.2).sub (hmY k)).pow_const 2)
    have hδ2 : 0 < δ ^ 2 := by positivity
    calc N.P k {ω | δ ≤ dist (X ω) (Y ω)}
        ≤ N.P k {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((X ω - Y ω) ^ 2)} := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (X ω - Y ω)]
          exact pow_le_pow_left₀ hδ.le hω 2
      _ ≤ (∫⁻ ω, ENNReal.ofReal ((X ω - Y ω) ^ 2) ∂N.P k) / ENNReal.ofReal (δ ^ 2) :=
          meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.2 hδ2).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A / (1 + Real.log (2 / ς))) / ENNReal.ofReal (δ ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (A / (1 + Real.log (2 / ς)) / δ ^ 2) :=
          (ENNReal.ofReal_div_of_pos hδ2).symm
      _ ≤ ENNReal.ofReal ε :=
          ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ2).2 hςA.le)

end KPZ.SHF.PolymerProof.MassPos

namespace KPZ.SHF

open PolymerProof PolymerProof.MassPos

/-- **The limit of `N^{*,ς}(1)` is positive** at reference limit points (`07-polymer.tex:17`):
`PolymerConstruct.LimitMassPos`. See the module docstring. -/
theorem limitMassPos : PolymerConstruct.LimitMassPos := by
  classical
  intro η Ω _ P _ Z₀ hZ₀ b hb m t ht L hL
  obtain ⟨hZ, v, hvpos, hv0, N, hconv⟩ := id hZ₀
  have h0l : t 0 < t (Fin.last (m + 1)) := ht Fin.last_pos
  set s := t 0 with hs
  set u := t (Fin.last (m + 1)) with hu
  set ς₁ := (u - s) / 2 with hς₁def
  have hς₁ : 0 < ς₁ ∧ ∀ i : Fin 1, ς₁ < ![s, u] i.succ - ![s, u] i.castSucc := by
    refine ⟨by rw [hς₁def]; linarith, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hς₁def]
    linarith
  -- Lemma 7.1 for one gap test, projected to one coordinate.
  have one : ∀ {m' : ℕ} {t' : Fin (m' + 2) → ℝ}, StrictMono t' → ∀ j : GapTest t',
      TendstoInDistribution
        (fun k ω => gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b j.1.1 t' j.2 ω)
        atTop (fun ω => gapIntegral Z₀ b j.1.1 t' j.2 ω) N.P P := fun ht' j =>
    ((fddTendsto_gapIntegral (d := fun k => refCutoff (v k)) (fun k => Real.exp_pos _)
      (fun k => (hvpos k).le) hconv hZ ht' hb) 1 fun _ => j).continuous_comp (continuous_apply 0)
  set K₀ : Ω → ℝ := gapIntegral Z₀ b ς₁ ![s, u] (fun _ => 1) with hK₀
  set Y : ∀ k, N.Ω k → ℝ := fun k =>
    gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς₁ ![s, u] (fun _ => 1) with hY
  have hYK : TendstoInDistribution Y atTop K₀ N.P P :=
    one (strictMono_pair h0l) (⟨ς₁, hς₁⟩, BoundedContinuousFunction.const _ 1)
  -- The approximations `X ς k` and their limits `X' ς`.
  let small : ℝ → Prop := fun ς => 0 < ς ∧ ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc
  let X : ℝ → ∀ k, N.Ω k → ℝ := fun ς k => if small ς then
    gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t (fun _ => 1) else Y k
  let X' : ℝ → Ω → ℝ := fun ς => if small ς then gapIntegral Z₀ b ς t (fun _ => 1) else K₀
  have hXs : ∀ ς, small ς → X ς = fun k =>
      gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t (fun _ => 1) :=
    fun ς h => funext fun k => ite_eq_left h
  have hX's : ∀ ς, small ς → X' ς = gapIntegral Z₀ b ς t (fun _ => 1) :=
    fun ς h => ite_eq_left h
  have hX : ∀ ς, TendstoInDistribution (X ς) atTop (X' ς) N.P P := by
    intro ς
    by_cases h : small ς
    · rw [hXs ς h, hX's ς h]
      exact one ht (⟨ς, h⟩, BoundedContinuousFunction.const _ 1)
    · have e1 : X ς = Y := funext fun k => ite_eq_right h
      have e2 : X' ς = K₀ := ite_eq_right h
      rw [e1, e2]
      exact hYK
  have hX'L : TendstoInDistribution X' (𝓝[>] 0) L (fun _ => P) P := by
    refine TendstoInMeasure.tendstoInDistribution ?_ fun ς => (hX ς).aemeasurable_limit
    refine hL.congr' ?_ EventuallyEq.rfl
    filter_upwards [PolymerConstruct.eventually_small_gap ht] with ς hς
    rw [hX's ς hς]
  have hmX : ∀ (ς : ℝ) (k : ℕ), 0 < ς → (∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc) →
      AEMeasurable (gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b ς t
        (fun _ => 1)) (N.P k) := fun ς k h1 h2 =>
    (one ht (⟨ς, h1, h2⟩, BoundedContinuousFunction.const _ 1)).forall_aemeasurable k
  have happrox : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      N.P k {ω | δ ≤ dist (X ς k ω) (Y k ω)} ≤ ENNReal.ofReal ε := by
    intro δ hδ ε hε
    filter_upwards [eventually_measure_dist_le η hvpos hv0 N hb ht ς₁ hmX
      hYK.forall_aemeasurable hδ hε, PolymerConstruct.eventually_small_gap ht] with ς h1 hς
    rw [hXs ς hς]
    exact h1
  have hYL : TendstoInDistribution Y atTop L N.P P :=
    tendstoInDistribution_of_approx X X' Y L hX hX'L happrox hYK.forall_aemeasurable
  have hlaw : P.map L = P.map K₀ := tendstoInDistribution_unique Y hYL hYK
  -- Transfer the positivity of `K₀`.
  have hK := ae_gapIntegral_pair_pos hZ₀ hb h0l ς₁
  rw [ae_iff] at hK ⊢
  have hset : ∀ f : Ω → ℝ, {ω | ¬ 0 < f ω} = f ⁻¹' Iic 0 := fun f => by
    ext ω
    simp
  rw [hset, ← Measure.map_apply_of_aemeasurable hYL.aemeasurable_limit measurableSet_Iic, hlaw,
    Measure.map_apply_of_aemeasurable hYK.aemeasurable_limit measurableSet_Iic, ← hset]
  exact hK

end KPZ.SHF
