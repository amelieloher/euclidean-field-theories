module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.SmoothApprox
import Phi44Eps.Proofs.S10.Data.Functional
import Phi44Eps.Proofs.S10.Data.Rotation
import Phi44Eps.Proofs.S10.Data.Tests

/-!
# Translations and orthogonal maps of the limit functional

Paper `paper/phi44eps.tex`, line 3540, the first sentence of the proof of Lemma 10.3.

* `Along.lipschitz`: on the functions that are bounded by `M` and vanish outside a ball, `W_R` is Lipschitz for the supremum norm, uniformly in large `R`; so `W_*` is.
* `Along.translate`: `W_R` is invariant under the translations by points of `R⁻¹ℤ³`, and such points approximate every vector.
* `Along.rotate`: for `q ∈ C²_c(ℝ³)` the function `t ↦ W_R(tq) - W_R(tq∘O)` vanishes at `t = 0`, and its derivative is at most `D dist_R`, which tends to zero by (e.fix.decay) for the same critical law taken twice.
  Functions in `C²_c(ℝ³)` approximate those in `C_c(ℝ³)`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedData

variable {ε : ℝ} {N : ℕ → ℝ}

/-- What the proof uses of the critical field with `g = 1`, along lengths `N_k → ∞`. -/
structure Along (ε : ℝ) (N : ℕ → ℝ) : Prop where
  param : IsFlowParam ε 1 (criticalMass ε 1)
  finite : ∀ R : ℝ, 0 < R → cutSusceptibility ε 1 (criticalMass ε 1) R < ⊤
  tendsto : Tendsto N atTop atTop
  lim : ∀ q : Space → ℝ, IsCc q → Tendsto (fun k => runningW ε 1 (criticalMass ε 1) (N k) q) atTop (𝓝 (fixedW ε q))
  bounded : ∃ X : ℝ, ∀ᶠ k in atTop, scaledChi ε 1 (criticalMass ε 1) (N k) ≤ X

private theorem le_all {x B : ℝ} (hB : 0 ≤ B) (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |x| ≤ B * δ) : x = 0 := by
  by_contra hx
  have hx0 : 0 < |x| := abs_pos.2 hx
  have h1 := h (min 1 (|x| / (2 * (B + 1)))) (by positivity) (min_le_left _ _)
  have h2 : B * min 1 (|x| / (2 * (B + 1))) ≤ (B + 1) * (|x| / (2 * (B + 1))) := mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by linarith)
  have h3 : (B + 1) * (|x| / (2 * (B + 1))) = |x| / 2 := by field_simp
  linarith

/-- The bound of `W_R` in the supremum norm, uniformly in large `R`. -/
private theorem Along.lipschitz (H : Along ε N) (a M : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ (f f' : Space → ℝ) (δ : ℝ), (∀ x, a < ‖x‖ → f x = 0) → (∀ x, a < ‖x‖ → f' x = 0) →
    (∀ x, |f x| ≤ M) → (∀ x, |f' x| ≤ M) → 0 < δ → δ ≤ 1 → (∀ x, |f x - f' x| ≤ δ) →
      |runningW ε 1 (criticalMass ε 1) (N k) f - runningW ε 1 (criticalMass ε 1) (N k) f'| ≤ B * δ := by
  obtain ⟨X, hX⟩ := H.bounded
  refine ⟨27 * max a 1 ^ 3 * (M + 1) ^ 2 * |X|, by positivity, ?_⟩
  filter_upwards [hX, H.tendsto.eventually_ge_atTop 1] with k hk hN f f' δ hf hf' hM hM' h0 h1 hd
  refine (abs_runningW_sub_le H.param hN (H.finite _ (one_pos.trans_le hN)) (supportedInCube hf) (supportedInCube hf') hM hM' h0 h1 hd).trans ?_
  have := hk.trans (le_abs_self X)
  gcongr

private theorem exists_bound {q : Space → ℝ} (hq : IsCc q) : ∃ M : ℝ, ∀ x, |q x| ≤ M := hq.1.bounded_above_of_compact_support hq.2

private theorem tendsto_floor_scaled (hN : Tendsto N atTop atTop) (x : ℝ) : Tendsto (fun k => (N k)⁻¹ * (⌊N k * x⌋ : ℝ)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun k => x - (N k)⁻¹) atTop (𝓝 x) := by simpa using hN.inv_tendsto_atTop.const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hN.eventually_gt_atTop 0] with k hk
    rw [le_inv_mul_iff₀ hk, mul_sub, mul_inv_cancel₀ hk.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hN.eventually_gt_atTop 0] with k hk
    rw [inv_mul_le_iff₀ hk]
    exact Int.floor_le _

/-- **Translations** (line 3540). -/
theorem Along.translate (H : Along ε N) {q : Space → ℝ} (hq : IsCc q) (v : Space) : fixedW ε (fun x => q (x - v)) = fixedW ε q := by
  obtain ⟨a, ha⟩ := exists_cube hq.2
  obtain ⟨M, hM⟩ := exists_bound hq
  obtain ⟨B, hB, hL⟩ := H.lipschitz (a + ‖v‖ + 1) M
  -- the points of `N⁻¹ℤ³` that approximate `v`
  let n (k : ℕ) : Site := fun i => ⌊N k * v i⌋
  have hv : Tendsto (fun k => scaledSite (N k) (n k)) atTop (𝓝 v) := by
    have h1 : Tendsto (fun k (i : Fin 3) => (N k)⁻¹ * (⌊N k * v i⌋ : ℝ)) atTop (𝓝 fun i => v i) := tendsto_pi_nhds.2 fun i => tendsto_floor_scaled H.tendsto (v i)
    refine (((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).tendsto _).comp h1).congr fun k => ?_
    ext i
    simp [scaledSite, siteToSpace, n]
  have hcc (w : Space) : IsCc fun x => q (x - w) := ⟨hq.1.comp (continuous_id.sub continuous_const), hq.2.comp_homeomorph (Homeomorph.subRight w)⟩
  have hzero {w : Space} (hw : ‖w‖ ≤ ‖v‖ + 1) (x : Space) (hx : a + ‖v‖ + 1 < ‖x‖) : q (x - w) = 0 := by
    refine ha _ ?_
    have := norm_sub_norm_le x w
    linarith
  refine sub_eq_zero.1 (le_all hB fun δ h0 h1 => ?_)
  refine le_of_tendsto ((H.lim _ (hcc v)).sub (H.lim q hq)).abs ?_
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1 (hq.2.uniformContinuous_of_continuous hq.1) δ h0
  filter_upwards [hL, H.tendsto.eventually_gt_atTop 0, Metric.tendsto_nhds.1 hv (min η 1) (by positivity)] with k hk hN hd
  have hd' := hd.trans_le (min_le_left _ _)
  have h2 : ‖scaledSite (N k) (n k)‖ ≤ ‖v‖ + 1 := by
    have h3 := hd.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h3
    linarith [norm_sub_norm_le (scaledSite (N k) (n k)) v]
  rw [← runningW_translate H.param hN q (n k)]
  refine hk _ _ δ (hzero (by linarith)) (hzero h2) (fun x => hM _) (fun x => hM _) h0 h1 fun x => ?_
  have h4 := hu (a := x - v) (b := x - scaledSite (N k) (n k)) (by
    rw [dist_eq_norm] at hd' ⊢
    rwa [sub_sub_sub_cancel_left])
  rw [Real.dist_eq] at h4
  exact h4.le

/-- `W_*` is Lipschitz for the supremum norm. -/
private theorem Along.exists_fixedW_lipschitz (H : Along ε N) (a M : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (f f' : Space → ℝ) (δ : ℝ), IsCc f → IsCc f' → (∀ x, a < ‖x‖ → f x = 0) →
    (∀ x, a < ‖x‖ → f' x = 0) → (∀ x, |f x| ≤ M) → (∀ x, |f' x| ≤ M) → 0 < δ → δ ≤ 1 → (∀ x, |f x - f' x| ≤ δ) → |fixedW ε f - fixedW ε f'| ≤ B * δ := by
  obtain ⟨B, hB, hL⟩ := H.lipschitz a M
  exact ⟨B, hB, fun f f' δ hf hf' h1 h2 h3 h4 h5 h6 h7 => le_of_tendsto ((H.lim f hf).sub (H.lim f' hf')).abs (hL.mono fun k hk => hk f f' δ h1 h2 h3 h4 h5 h6 h7)⟩

private theorem isCc_comp (O : Space ≃ₗᵢ[ℝ] Space) {q : Space → ℝ} (hq : IsCc q) : IsCc (q ∘ O) := ⟨hq.1.comp O.continuous, hq.2.comp_homeomorph O.toHomeomorph⟩

/-- **Orthogonal maps**, for functions in `C²_c(ℝ³)` (line 3540). -/
private theorem Along.rotate_smooth (H : Along ε N) (O : Space ≃ₗᵢ[ℝ] Space) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ k, 0 ≤ η k)
    (hd : ∀ᶠ k in atTop, lawDistance ε O 1 (criticalMass ε 1) (N k) 1 (criticalMass ε 1) (N k) ≤ ENNReal.ofReal (η k)) {q : Space → ℝ} (hq : IsC2c q) :
    fixedW ε (q ∘ O) = fixedW ε q := by
  obtain ⟨D, -, hD⟩ := exists_ray_bound hq.1 hq.2
  have hcc : IsCc q := ⟨hq.1.continuous, hq.2⟩
  have hcc' := isCc_comp O hcc
  obtain ⟨a, ha⟩ := exists_cube hcc.2
  obtain ⟨a', ha'⟩ := exists_cube hcc'.2
  have key : |fixedW ε q - fixedW ε (q ∘ O)| ≤ D * 0 := by
    refine le_of_tendsto_of_tendsto ((H.lim q hcc).sub (H.lim _ hcc')).abs (hη.const_mul D) ?_
    filter_upwards [hd, H.tendsto.eventually_ge_atTop 1] with k hk hN
    have hχ := H.finite _ (one_pos.trans_le hN)
    have hder (t : ℝ) := (hasDerivAt_runningW H.param hN hχ (supportedInCube ha) t).sub (hasDerivAt_runningW H.param hN hχ (supportedInCube ha') t)
    have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (hder t).hasDerivWithinAt) fun t ht =>
      hD ε 1 (criticalMass ε 1) (N k) (η k) O ⟨H.param.1, H.param.2.1.trans (by norm_num)⟩ H.param.2.2 hN hχ (hη0 k) hk t ⟨ht.1, ht.2.le⟩
    simpa only [Pi.sub_apply, one_smul, zero_smul, sub_self, sub_zero, Real.norm_eq_abs] using hb
  rw [mul_zero] at key
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 key)).symm

/-- **Orthogonal maps** (line 3540). -/
theorem Along.rotate (H : Along ε N) (O : Space ≃ₗᵢ[ℝ] Space) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ k, 0 ≤ η k)
    (hd : ∀ᶠ k in atTop, lawDistance ε O 1 (criticalMass ε 1) (N k) 1 (criticalMass ε 1) (N k) ≤ ENNReal.ofReal (η k)) {q : Space → ℝ} (hq : IsCc q) :
    fixedW ε (q ∘ O) = fixedW ε q := by
  obtain ⟨a, ha⟩ := exists_cube hq.2
  obtain ⟨M, hM⟩ := exists_bound hq
  obtain ⟨B, hB, hL⟩ := H.exists_fixedW_lipschitz a (M + 1)
  refine sub_eq_zero.1 (le_all (B := 2 * B) (by positivity) fun δ h0 h1 => ?_)
  obtain ⟨p, hp, hpq, hps⟩ := hq.1.exists_contDiff_approx 2 (ε := fun _ => δ) continuous_const fun _ => h0
  have hpa (x : Space) (hx : a < ‖x‖) : p x = 0 := by
    by_contra h
    exact hps h (ha x hx)
  have hpc : IsC2c p := ⟨hp, hq.2.mono hps⟩
  have hpcc : IsCc p := ⟨hp.continuous, hpc.2⟩
  have hdist (x : Space) : |q x - p x| ≤ δ := by
    have := (hpq x).le
    rwa [dist_comm, Real.dist_eq] at this
  have hpM (x : Space) : |p x| ≤ M + 1 := by
    have h2 := abs_sub_abs_le_abs_sub (p x) (q x)
    rw [abs_sub_comm] at h2
    linarith [hdist x, hM x]
  have hqM (x : Space) : |q x| ≤ M + 1 := (hM x).trans (by linarith)
  have hO {f : Space → ℝ} (hf : ∀ x, a < ‖x‖ → f x = 0) (x : Space) (hx : a < ‖x‖) : (f ∘ O) x = 0 := hf _ (by rwa [O.norm_map])
  have e1 := hL q p δ hq hpcc ha hpa hqM hpM h0 h1 hdist
  have e2 := hL (q ∘ O) (p ∘ O) δ (isCc_comp O hq) (isCc_comp O hpcc) (hO ha) (hO hpa) (fun x => hqM _) (fun x => hpM _) h0 h1 fun x => hdist _
  rw [H.rotate_smooth O hη hη0 hd hpc] at e2
  rw [abs_sub_comm] at e1
  calc |fixedW ε (q ∘ O) - fixedW ε q| ≤ |fixedW ε (q ∘ O) - fixedW ε p| + |fixedW ε p - fixedW ε q| := abs_sub_le _ _ _
    _ ≤ 2 * B * δ := by linarith

end Phi44Eps.Proofs.FixedData
