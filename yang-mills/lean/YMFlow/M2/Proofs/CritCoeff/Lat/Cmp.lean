module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Coeff
public import YMFlow.M2.Proofs.CritCoeff.Lat.PerRes
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.SUChart.SUChart07

/-!
# Comparison of the coefficients on a lattice and on a covering lattice

At `V = 1` the two coordinate curves differ, after the pull back, only at coarse links far from the anchor; with the
comparison of the functions at periodic fields and `interp`, the derivatives of every order differ little (`cmp_bound`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {R Rc R' Rc' : Type} [CommRing R] [CommRing Rc] [CommRing R'] [CommRing Rc']
  [DecidableEq Rc] [DecidableEq Rc'] {LZ : Lib.Critical.Lat R Rc} {LT : Lib.Critical.Lat R' Rc'}

omit [CommRing Rc] [DecidableEq Rc] in
theorem absSU_one_le {c₁ : ℝ} (h : Lib.Critical.SUFacts N c₁) (f : Link Rc) : absSU ((1 : Field Rc (SU N)) f) ≤ 0 := by
  have h1 := h.exp 0
  rw [Lib.SUChart.expSU_zero', norm_zero] at h1
  exact h1

/-- The two coordinate curves agree up to the pull back except at the other points of the fibres. -/
theorem beta_far {ρB δ l Y : ℝ} {Kb : ℕ → ℝ} (hρ : 0 ≤ ρB) (hl : 0 ≤ l) (hc : Chart N ρB δ Kb) {c₁ : ℝ}
    (h : Lib.Critical.SUFacts N c₁) (V : CovL LZ LT) (e₀ : Link R) {n : ℕ} (fs : Fin n → Link Rc) (Xs : Fin n → Lie N)
    (hX : ∑ i, ‖Xs i‖ ≤ 1) (hfar : ∀ f j, V.pc (fs j) = V.pc f → fs j ≠ f → Y ≤ LZ.d e₀ (LZ.rdQ f lk1)) {t : Fin n → ℝ}
    (ht : t ∈ Metric.ball (0 : Fin n → ℝ) δ) (f : Link Rc) :
    ‖(betaF 1 fs Xs t - pull ℝ V.pc (betaF 1 (fun i => V.pc (fs i)) Xs t)) f‖ ≤
      2 * ρB * Real.exp (-(l * Y)) * Real.exp (l * LZ.d e₀ (LZ.rdQ f lk1)) := by
  have h1 : ∀ f, absSU ((1 : Field Rc (SU N)) f) < δ := fun f => (absSU_one_le h f).trans_lt hc.pos
  have h1' : ∀ f, absSU ((1 : Field Rc' (SU N)) f) < δ := fun f => (absSU_one_le h f).trans_lt hc.pos
  obtain ⟨m1, v1⟩ := hc.mem 1 h1 fs Xs hX t ht
  obtain ⟨m2, v2⟩ := hc.mem 1 h1' (fun i => V.pc (fs i)) Xs hX t ht
  by_cases hf : ∀ j, V.pc (fs j) = V.pc f → fs j = f
  · have e1 : (betaF 1 fs Xs t - pull ℝ V.pc (betaF 1 (fun i => V.pc (fs i)) Xs t)) f = 0 := by
      rw [lp.coeFn_sub, Pi.sub_apply, pull_apply, v1, v2, sub_eq_zero]
      have e2 : (∑ i, t i • atLink (fs i) (Xs i)) f = (∑ i, t i • atLink (V.pc (fs i)) (Xs i)) (V.pc f) := by
        rw [Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, Pi.smul_apply]
        by_cases h2 : fs i = f
        · rw [h2, atLink, atLink, Pi.single_eq_same, Pi.single_eq_same]
        · rw [atLink, atLink, Pi.single_eq_of_ne fun h3 => h2 h3.symm, Pi.single_eq_of_ne fun h3 => h2 (hf i h3.symm)]
      unfold expMul
      rw [e2]; rfl
    rw [e1, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (Real.exp_pos _).le
  · push Not at hf
    obtain ⟨j, hj1, hj2⟩ := hf
    have h3 := hfar f j hj1 hj2
    have h4 : ‖(betaF 1 fs Xs t - pull ℝ V.pc (betaF 1 (fun i => V.pc (fs i)) Xs t)) f‖ ≤ 2 * ρB :=
      (Lib.Critical.norm_coord_le _ _).trans ((norm_sub_le _ _).trans (by linarith [norm_pull_le ℝ V.pc (betaF 1 (fun i => V.pc (fs i)) Xs t)]))
    refine h4.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (by linarith) (Real.one_le_exp ?_)
    nlinarith

/-- The constant of the comparison. -/
def cCm (M Kb : ℕ → ℝ) (C Cp ρB δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ n * ((1 + C * (2 * ρB) + Cp) * Lib.Poly.cL (cMc M Kb n) n δ)

theorem cCm_nonneg (M Kb : ℕ → ℝ) {C Cp ρB δ : ℝ} (hC : 0 ≤ C) (hCp : 0 ≤ Cp) (hρ : 0 ≤ ρB) (hδ : 0 < δ) (n : ℕ) :
    0 ≤ cCm M Kb C Cp ρB δ n :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (Lib.Poly.cL_nonneg _ n δ hδ))

/-- **Comparison of the coefficients.** -/
theorem cmp_bound {ρB C Cp l δ Y a r' c₁ : ℝ} {M Kb : ℕ → ℝ} {e₀ e₁ : Link R} {e₀' e₁' : Link R'}
    {FZ : lp (fun _ : Link Rc => Lie N) ∞ → ℝ} {FT : lp (fun _ : Link Rc' => Lie N) ∞ → ℝ} (h : Lib.Critical.SUFacts N c₁)
    (V : CovL LZ LT) (hZ : Ob LZ ρB M C l e₀ e₁ FZ) (hT : Ob LT ρB M C l e₀' e₁' FT) (hC : 0 ≤ C) (hCp : 0 ≤ Cp)
    (hl : 0 ≤ l) (hρ : 0 ≤ ρB) (hc : Chart N ρB δ Kb)
    (hper : ∀ B, ‖B‖ < ρB → |FZ (pull ℝ V.pc B) - FT B| ≤ Cp * Real.exp (-a))
    {𝓕Z : Field Rc (SU N) → ℝ} {𝓕T : Field Rc' (SU N) → ℝ} (hr0 : 0 < r')
    (hFZ : ∀ V, (∀ f, absSU (V f) ≤ r') → 𝓕Z V = FZ (Lib.Critical.logC V)) (hFT : ∀ V, (∀ f, absSU (V f) ≤ r') → 𝓕T V = FT (Lib.Critical.logC V))
    {n : ℕ} (fs : Fin n → Link Rc) (Ys : Fin n → Lie N) (hY : ∀ i, ‖Ys i‖ ≤ 1)
    (hfar : ∀ f j, V.pc (fs j) = V.pc f → fs j ≠ f → Y ≤ LZ.d e₀ (LZ.rdQ f lk1)) (ha0 : 0 ≤ a) (ha : a ≤ l * Y) :
    |dirDeriv (coarseChart 𝓕Z 1) 0 fs Ys - dirDeriv (coarseChart 𝓕T 1) 0 (fun i => V.pc (fs i)) Ys| ≤
      cCm M Kb C Cp ρB δ n * Real.exp (-(a / 2 ^ n)) := by
  have hX := sum_nrmX_le Ys
  set Xs := nrmX Ys
  have h1 : ∀ f, absSU ((1 : Field Rc (SU N)) f) < δ := fun f => (absSU_one_le h f).trans_lt hc.pos
  have h1' : ∀ f, absSU ((1 : Field Rc' (SU N)) f) < δ := fun f => (absSU_one_le h f).trans_lt hc.pos
  have b1 := hZ.bd_beta hc h1 fs Xs hX
  have b2 := hT.bd_beta hc h1' (fun i => V.pc (fs i)) Xs hX
  rw [dirDeriv_eq h hc hFZ (fun f => (absSU_one_le h f).trans_lt hr0) fs Ys b1,
    dirDeriv_eq h hc hFT (fun f => (absSU_one_le h f).trans_lt hr0) (fun i => V.pc (fs i)) Ys b2, ← mul_sub, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => by positivity), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  set gZ : (Fin n → ℝ) → ℝ := fun t => FZ (betaF 1 fs Xs t)
  set gT : (Fin n → ℝ) → ℝ := fun t => FT (betaF 1 (fun i => V.pc (fs i)) Xs t)
  have h0 : (0 : Fin n → ℝ) ∈ Metric.ball (0 : Fin n → ℝ) δ := Metric.mem_ball_self hc.pos
  have hsub : ∀ k, ∀ t ∈ Metric.ball (0 : Fin n → ℝ) δ, iteratedFDeriv ℝ k (fun t => gZ t - gT t) t =
      iteratedFDeriv ℝ k gZ t - iteratedFDeriv ℝ k gT t := fun k t ht =>
    iteratedFDeriv_sub_apply (b1.contDiffAt Metric.isOpen_ball ht k) (b2.contDiffAt Metric.isOpen_ball ht k)
  have hB1 : 1 ≤ 1 + C * (2 * ρB) + Cp := by have := mul_nonneg hC hρ; nlinarith
  have hI := Lib.Poly.interp_CritCoeff (M := cMc M Kb n) n (x₀ := (0 : Fin n → ℝ)) hc.pos ha0 (zero_le_one.trans hB1)
    (b1.smooth.sub b2.smooth) (fun t ht => ?_) fun k hk t ht => ?_
  · have h5 : |iteratedFDeriv ℝ n gZ 0 (fun i => Pi.single i 1) - iteratedFDeriv ℝ n gT 0 (fun i => Pi.single i 1)| ≤
        (1 + C * (2 * ρB) + Cp) * Lib.Poly.cL (cMc M Kb n) n δ * Real.exp (-(a / 2 ^ n)) := by
      rw [← sub_apply, ← hsub n 0 h0]
      exact ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        norm_single_prod)).trans hI
    have h6 : (n : ℝ) ^ n * ∏ i, ‖Ys i‖ ≤ (n : ℝ) ^ n := mul_le_of_le_one_right (by positivity)
      (Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => hY i)
    refine (mul_le_mul h6 h5 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    unfold cCm; ring
  · have m1 := (hc.mem 1 h1 fs Xs hX t ht).1
    have m2 := (hc.mem 1 h1' (fun i => V.pc (fs i)) Xs hX t ht).1
    have h7 := hZ.loc (2 * ρB * Real.exp (-(l * Y))) (mul_nonneg (by linarith) (Real.exp_pos _).le) _ _ m1
      ((norm_pull_le ℝ V.pc _).trans_lt m2) fun f => beta_far hρ hl hc h V e₀ fs Xs hX hfar ht f
    have h8 := hper _ m2
    have h9 : Real.exp (-(l * Y)) ≤ Real.exp (-a) := Real.exp_le_exp.2 (neg_le_neg ha)
    have h10 : C * (2 * ρB * Real.exp (-(l * Y))) ≤ C * (2 * ρB) * Real.exp (-a) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h9 (mul_nonneg hC (by linarith))
    have h11 := abs_sub_le (gZ t) (FZ (pull ℝ V.pc (betaF 1 (fun i => V.pc (fs i)) Xs t))) (gT t)
    refine h11.trans ((add_le_add (h7.trans h10) h8).trans ?_)
    nlinarith [Real.exp_pos (-a)]
  · rw [hsub k t ht]
    refine ((norm_sub_le _ _).trans (add_le_add (b1.bound k t ht) (b2.bound k t ht))).trans ?_
    have h12 := Lib.Resolvent.le_mS (Lib.Resolvent.cC M Kb) hk
    have h13 : Lib.Resolvent.cC M Kb k + Lib.Resolvent.cC M Kb k ≤ |cMc M Kb n| :=
      (by unfold cMc; linarith : Lib.Resolvent.cC M Kb k + Lib.Resolvent.cC M Kb k ≤ cMc M Kb n).trans (le_abs_self _)
    exact h13.trans (le_mul_of_one_le_left (abs_nonneg _) hB1)

end YMFlow.M2.Proofs.CritCoeff
