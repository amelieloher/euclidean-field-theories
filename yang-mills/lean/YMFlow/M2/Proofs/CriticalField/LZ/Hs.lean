module

public import YMFlow.M2.Proofs.CriticalField.LZ.Rem
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Torus.Torus06

/-!
# l.criticalfield, helper: functions of the coarse field along `s ↦ exp(sB)`, `B` of finite support

For `F` with coefficient bounds (`CoeffBound`, two anchors `x, x'`) at every point of the curve, the derivatives of
`s ↦ F(exp(sB))` are bounded by `|S|^n |C| B_m^n e^{-c|x - x'|}` (`curve_deriv_le`), hence the Taylor polynomial
of degree two approximates it to order three (`curve_rem`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ}

/-- A line of finite support in a function smooth along slices. -/
theorem contDiffAt_slice_line (G : Field ℤ (Lie N) → ℝ) (B₀ B : Field ℤ (Lie N)) (S : Finset (Link ℤ))
    (hB : ∀ f, f ∉ S → B f = 0) (n : ℕ) (hG : SmoothSlicesAt n G B₀) :
    ContDiffAt ℝ n (fun s : ℝ => G (B₀ + s • B)) 0 := by
  classical
  set K := S.card
  set l : Fin K → Link ℤ := fun i => (S.equivFin.symm i : Link ℤ)
  have hl : Function.Injective l := fun i j h => S.equivFin.symm.injective (Subtype.ext h)
  have hlS : ∀ i, l i ∈ S := fun i => (S.equivFin.symm i).2
  set X : Fin K → Field ℤ (Lie N) := fun i => atLink (l i) (B (l i))
  have hsumX : ∑ i, X i = B := by
    rw [Lib.Taylor.eq_sum_atLink S B hB]
    refine (Finset.sum_bij (fun i _ => l i) (fun i _ => hlS i) (fun i _ j _ h => hl h) ?_ ?_)
    · intro f hf
      exact ⟨S.equivFin ⟨f, hf⟩, Finset.mem_univ _, by simp [l]⟩
    · intro i _; rfl
  set φ := Lib.Taylor.sliceX_TaylorRules G B₀ X
  have hφ : ContDiffAt ℝ n φ 0 := hG K l (fun i => B (l i))
  set L : ℝ →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (fun _ => 1)
  have hline : (fun s : ℝ => G (B₀ + s • B)) = fun s => φ (L s) := by
    funext s
    simp only [φ, Lib.Taylor.sliceX_TaylorRules, L, ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [← Finset.smul_sum, hsumX]
  rw [hline]
  have hφ' : ContDiffAt ℝ n φ (L 0) := by rw [map_zero]; exact hφ
  exact hφ'.comp 0 L.contDiff.contDiffAt

/-- **The Taylor coefficients along a line**, bounded through the coefficient bounds. -/
theorem abs_line_coeff_le {G : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)} {S : Finset (Link ℤ)}
    (hB : ∀ f, f ∉ S → B f = 0) {Bm : ℝ} (_hBm0 : 0 ≤ Bm) (hBm : ∀ f, ‖B f‖ ≤ Bm) {x x' : Pt ℤ} {n : ℕ} {c C : ℝ}
    (hc : 0 ≤ c) (hG : CoeffBound G 0 ![x, x'] n c C) :
    |(n.factorial : ℝ) * taylorCoeff n (fun s => G (0 + s • B))| ≤
      (S.card : ℝ) ^ n * (|C| * Bm ^ n) * Real.exp (-(c * pdist x x')) := by
  classical
  rw [Lib.Taylor.taylorCoeff_line G 0 B S hB n hG.1, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero),
    one_mul]
  have hz : ∀ fs : Fin n → Link ℤ, fs ∉ Fintype.piFinset (fun _ : Fin n => S) →
      dirDeriv G 0 fs (fun i => B (fs i)) = 0 := by
    intro fs hfs
    rw [Fintype.mem_piFinset] at hfs
    push Not at hfs
    obtain ⟨k, hk⟩ := hfs
    exact Lib.Taylor.dirDeriv_zero_dir G 0 fs _ k (hB _ hk) (hG.1 n fs _)
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => S) fun fs hfs => hz fs hfs]
  have hterm : ∀ fs : Fin n → Link ℤ, |dirDeriv G 0 fs (fun i => B (fs i))| ≤
      |C| * Bm ^ n * Real.exp (-(c * pdist x x')) := by
    intro fs
    refine (hG.2 fs _).trans ?_
    have hd : (pdist x x' : ℝ) ≤ ptDiam (Fin.append ![x, x'] fun i => (fs i).1) := by
      have := Lib.Series.le_ptDiam (Fin.append ![x, x'] fun i => (fs i).1) (Fin.castAdd n 0) (Fin.castAdd n 1)
      simp only [Fin.append_left] at this
      exact_mod_cast this
    have he : Real.exp (-(c * ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) ≤ Real.exp (-(c * pdist x x')) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd hc))
    have hp : ∏ i, ‖B (fs i)‖ ≤ Bm ^ n := by
      calc ∏ i, ‖B (fs i)‖ ≤ ∏ _i : Fin n, Bm :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hBm _
        _ = Bm ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp0 : 0 ≤ ∏ i, ‖B (fs i)‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
    calc C * Real.exp (-(c * ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) * ∏ i, ‖B (fs i)‖
        ≤ |C| * Real.exp (-(c * ptDiam (Fin.append ![x, x'] fun i => (fs i).1))) * ∏ i, ‖B (fs i)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) hp0
      _ ≤ |C| * Real.exp (-(c * pdist x x')) * Bm ^ n := by gcongr
      _ = |C| * Bm ^ n * Real.exp (-(c * pdist x x')) := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun fs _ => hterm fs).trans (le_of_eq ?_)
  rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The curve `s ↦ F(exp(sB))`. -/
def fcur (F : Field ℤ (SU N) → ℝ) (B : Field ℤ (Lie N)) (s : ℝ) : ℝ := F (expMul (s • B) 1)

theorem fcur_shift (F : Field ℤ (SU N) → ℝ) (B : Field ℤ (Lie N)) (σ s : ℝ) :
    fcur F B (σ + s) = M2.coarseChart F (expMul (σ • B) 1) (0 + s • B) := by
  unfold fcur M2.coarseChart
  congr 1
  funext f
  simp only [expMul, zero_add, Pi.smul_apply, Pi.one_apply, mul_one]
  rw [Lib.Torus.expSU_add_smul]

theorem fcur_zero (F : Field ℤ (SU N) → ℝ) (B : Field ℤ (Lie N)) : fcur F B 0 = F 1 := by
  unfold fcur
  congr 1
  funext f
  simp [expMul, Lib.SUChart.expSU_zero']

/-- **The derivatives along the curve.** -/
theorem curve_deriv_le {F : Field ℤ (SU N) → ℝ} {B : Field ℤ (Lie N)} {S : Finset (Link ℤ)}
    (hB : ∀ f, f ∉ S → B f = 0) {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hBm : ∀ f, ‖B f‖ ≤ Bm) {x x' : Pt ℤ} {n : ℕ} {c C : ℝ}
    (hc : 0 ≤ c) {σ : ℝ} (hG : CoeffBound (M2.coarseChart F (expMul (σ • B) 1)) 0 ![x, x'] n c C) :
    ContDiffAt ℝ n (fcur F B) σ ∧
      |iteratedDeriv n (fcur F B) σ| ≤ (S.card : ℝ) ^ n * (|C| * Bm ^ n) * Real.exp (-(c * pdist x x')) := by
  have e : fcur F B = fun t => (fun s => M2.coarseChart F (expMul (σ • B) 1) (0 + s • B)) (t - σ) := by
    funext t
    show fcur F B t = M2.coarseChart F (expMul (σ • B) 1) (0 + (t - σ) • B)
    rw [← fcur_shift]; congr 1; ring
  have hc0 := contDiffAt_slice_line (M2.coarseChart F (expMul (σ • B) 1)) 0 B S hB n hG.1
  constructor
  · rw [e]
    have h1 : ContDiffAt ℝ n (fun s => M2.coarseChart F (expMul (σ • B) 1) (0 + s • B)) (σ - σ) := by
      rw [sub_self]; exact hc0
    exact ContDiffAt.comp (f := fun t : ℝ => t - σ) σ h1 (contDiffAt_id.sub contDiffAt_const)
  · have h2 : iteratedDeriv n (fcur F B) σ =
        iteratedDeriv n (fun s : ℝ => M2.coarseChart F (expMul (σ • B) 1) (0 + s • B)) 0 := by
      have := congrFun (iteratedDeriv_comp_const_add n (fcur F B) σ) 0
      simp only [add_zero] at this
      rw [← this, show (fun z => fcur F B (σ + z)) = (fun s : ℝ => M2.coarseChart F (expMul (σ • B) 1) (0 + s • B))
        from funext fun s => fcur_shift F B σ s]
    have h3 := abs_line_coeff_le hB hBm0 hBm hc hG
    rw [h2]
    unfold taylorCoeff at h3
    rwa [mul_div_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)] at h3

/-- **The Taylor polynomial of degree two along the curve**, with the bounds of its coefficients. -/
theorem curve_rem {F : Field ℤ (SU N) → ℝ} {B : Field ℤ (Lie N)} {S : Finset (Link ℤ)}
    (hB : ∀ f, f ∉ S → B f = 0) {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hBm : ∀ f, ‖B f‖ ≤ Bm) {x x' : Pt ℤ} {δ : ℝ}
    {c C : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hG : ∀ n, n ≤ 3 → ∀ σ : ℝ, |σ| < δ → CoeffBound (M2.coarseChart F (expMul (σ • B) 1)) 0 ![x, x'] n (c n) (C n))
    {s : ℝ} (hs : |s| < δ) :
    |fcur F B s - (taylorCoeff 0 (fcur F B) + taylorCoeff 1 (fcur F B) * s + taylorCoeff 2 (fcur F B) * s ^ 2)| ≤
      (S.card : ℝ) ^ 3 * (|C 3| * Bm ^ 3) * Real.exp (-(c 3 * pdist x x')) * |s| ^ 3 := by
  have hmem : ∀ σ ∈ Metric.ball (0 : ℝ) δ, |σ| < δ := fun σ hσ => by
    simpa [Metric.mem_ball, Real.dist_eq] using hσ
  refine rem3 (fun σ hσ => ((curve_deriv_le hB hBm0 hBm (hc 3) (hG 3 le_rfl σ (hmem σ hσ))).1).contDiffWithinAt)
    (fun σ hσ => (curve_deriv_le hB hBm0 hBm (hc 3) (hG 3 le_rfl σ (hmem σ hσ))).2) hs

/-- The Taylor coefficients along the curve, bounded. -/
theorem curve_coeff_le {F : Field ℤ (SU N) → ℝ} {B : Field ℤ (Lie N)} {S : Finset (Link ℤ)}
    (hB : ∀ f, f ∉ S → B f = 0) {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hBm : ∀ f, ‖B f‖ ≤ Bm) {x x' : Pt ℤ} {n : ℕ} {c C : ℝ}
    (hc : 0 ≤ c) (hG : CoeffBound (M2.coarseChart F 1) 0 ![x, x'] n c C) :
    |taylorCoeff n (fcur F B)| ≤ (S.card : ℝ) ^ n * (|C| * Bm ^ n) * Real.exp (-(c * pdist x x')) := by
  have e : fcur F B = fun s => M2.coarseChart F 1 (0 + s • B) := by
    funext s; unfold fcur M2.coarseChart; simp
  have h := abs_line_coeff_le hB hBm0 hBm hc hG
  rw [← e, abs_mul, abs_of_pos (by exact_mod_cast n.factorial_pos)] at h
  refine le_trans ?_ h
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast n.factorial_pos)

end YMFlow.M2.Proofs.CriticalField
